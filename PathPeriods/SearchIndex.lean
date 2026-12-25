module

public import PathPeriods.WordClassification
public import PathPeriods.ScanCounts

@[expose] public section
noncomputable section

namespace PathPeriods.SearchIndex
open Finset
open scoped Classical

/-- Changes of sign, numbered from the right starting at zero. -/
def jumps : Bool → List Bool → Finset ℕ
  | _, [] => ∅
  | b, c::s => if c=b then jumps c s else insert s.length (jumps c s)

/-- Number of maximal constant runs, including the starting sign. -/
def runs : Bool → List Bool → ℕ
  | _, [] => 1
  | b, c::s => runs c s + if c=b then 0 else 1

def decode : ℕ → Bool → Finset ℕ → List Bool
  | 0,_,_ => []
  | n+1,b,A =>
    let c := if n ∈ A then !b else b
    c :: decode n c (A.erase n)

theorem sub (b : Bool) (s : List Bool) : jumps b s ⊆ range s.length := by
  induction s generalizing b with
  | nil => simp [jumps]
  | cons c s ih =>
    intro i hi
    have e := ih c
    rw [jumps] at hi
    simp only [List.length_cons,mem_range]
    split at hi
    · exact Nat.lt_succ_of_lt (mem_range.mp (e hi))
    rcases mem_insert.mp hi with rfl|h
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (mem_range.mp (e h))

theorem edge (b : Bool) (s : List Bool) : s.length ∉ jumps b s :=
  fun h => lt_irrefl _ (mem_range.mp (sub b s h))

theorem run_count (b : Bool) (s : List Bool) : runs b s = (jumps b s).card+1 := by
  induction s generalizing b with
  | nil => simp [jumps,runs]
  | cons c s ih =>
    by_cases h : c=b <;> simp [jumps,runs,ih,h,edge]

theorem length_decode (n : ℕ) (b : Bool) (A : Finset ℕ) : (decode n b A).length = n := by
  induction n generalizing b A with
  | zero => rfl
  | succ n ih => simp [decode,ih]

theorem restore (b : Bool) (s : List Bool) :
    decode s.length b (jumps b s) = s := by
  induction s generalizing b with
  | nil => rfl
  | cons c s ih =>
    cases b <;> cases c <;> simp [decode,jumps,edge,erase_insert (edge _ _),
      ih]

theorem recover (n : ℕ) (b : Bool) (A : Finset ℕ) (h : A ⊆ range n) :
    jumps b (decode n b A) = A := by
  induction n generalizing b A with
  | zero =>
    have : A = ∅ := by simpa using h
    rw [this]
    rfl
  | succ n ih =>
    have h' : A.erase n ⊆ range n := by
      intro i hi
      have hu := mem_range.mp (h (mem_erase.mp hi).2)
      have := (mem_erase.mp hi).1
      exact mem_range.mpr (by omega)
    by_cases e : n ∈ A
    · simp [decode,e,jumps,length_decode,ih _ _ h']
    · rw [decode]
      simp only [ite_eq_right e,jumps,ite_true,ih _ _ h']
      exact erase_eq_of_notMem e

def choices (m : ℕ) : Finset (Finset ℕ) :=
  if m ≤ 16 then (range (m-1)).powerset
  else (range 3).biUnion fun j => powersetCard j (range (m-1))

def raw (m : ℕ) := (choices m).image (decode (m-1) false)
def skip (m : ℕ) := true :: List.replicate (m-2) false
def tails (m : ℕ) := (raw m).erase (skip m)
def band (m : ℕ) := (Icc (2*m+2) (14*m)) ×ˢ (tails m)
def domain := (range 34).biUnion fun i => band (i+3)

/-- All suffixes have an initial minus. Length m counts edges. -/
def eligible (a : ℕ) (v : List Bool) :=
  let m := v.length+1
  3 ≤ m ∧ m ≤ 36 ∧ 2*m+2 ≤ a ∧ a ≤ 14*m ∧
  (m ≤ 16 ∨ runs false v ≤ 3) ∧ Inversions.I (false::v) ≠ 1

theorem choice (m : ℕ) (A : Finset ℕ) :
    A ∈ choices m ↔ A ⊆ range (m-1) ∧ (m ≤ 16 ∨ A.card ≤ 2) := by
  unfold choices
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [mem_biUnion,mem_range,mem_powersetCard,h,false_or]
    constructor
    · rintro ⟨k,hk,u,v⟩
      exact ⟨u,by omega⟩
    · exact fun h => ⟨A.card,by omega,h.1,rfl⟩

theorem raw_iff (m : ℕ) (v : List Bool) :
    v ∈ raw m ↔ v.length = m-1 ∧ (m ≤ 16 ∨ runs false v ≤ 3) := by
  rw [raw,mem_image,run_count]
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨h,e⟩ := (choice ..).mp hA
    rw [length_decode,recover _ _ _ h]
    omega
  · rintro ⟨h,e⟩
    exact ⟨jumps false v,(choice ..).mpr ⟨h ▸ sub false v,by omega⟩,by
      rw [← h,restore]⟩

theorem special (m : ℕ) (hm : 3 ≤ m) : skip m ∈ raw m := by
  have h (k : ℕ) : runs false (List.replicate k false) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,runs,ih]
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  rw [raw_iff]
  constructor
  · simp [skip]
  · right
    rw [skip,show k+3-2=k+1 by omega,List.replicate_succ]
    simp [runs,h]

theorem tails_iff {m : ℕ} (hm : 3 ≤ m) (v : List Bool) :
    v ∈ tails m ↔ v.length+1 = m ∧ (m ≤ 16 ∨ runs false v ≤ 3) ∧
      Inversions.I (false::v) ≠ 1 := by
  rw [tails,mem_erase,raw_iff,ne_eq,ne_eq,WordClassification.shape]
  constructor
  · rintro ⟨hne,hl,h⟩
    refine ⟨by omega,h,?_⟩
    rintro ⟨k,rfl⟩
    simp only [List.length_cons,List.length_replicate] at hl
    exact hne (by rw [skip,show m-2=k by omega])
  · rintro ⟨hl,h,hne⟩
    exact ⟨fun he => hne ⟨m-2,he⟩,by omega,h⟩

theorem band_iff {m a : ℕ} (hm : 3 ≤ m) {v : List Bool} :
    (a,v) ∈ band m ↔ 2*m+2 ≤ a ∧ a ≤ 14*m ∧ v.length+1 = m ∧
      (m ≤ 16 ∨ runs false v ≤ 3) ∧ Inversions.I (false::v) ≠ 1 := by
  rw [band,mem_product,mem_Icc,tails_iff hm]
  exact and_assoc

theorem domain_iff (a : ℕ) (v : List Bool) : (a,v) ∈ domain ↔ eligible a v := by
  rw [domain,mem_biUnion,eligible]
  dsimp only
  constructor
  · rintro ⟨k,hk,h⟩
    rw [mem_range] at hk
    obtain ⟨hl,hu,he,hrest⟩ := (band_iff (by omega : 3 ≤ k+3)).mp h
    rw [he]
    exact ⟨by omega,by omega,hl,hu,hrest⟩
  · rintro ⟨hl,hu,ha,hb,hrest⟩
    refine ⟨v.length+1-3,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hl,band_iff hl]
    exact ⟨ha,hb,rfl,hrest⟩

theorem card_choices (m : ℕ) :
    (choices m).card = if m ≤ 16 then 2^(m-1) else 1+(m-1)+(m-1)*(m-2)/2 := by
  unfold choices
  split
  · rw [card_powerset,card_range]
  · rw [card_biUnion]
    · rw [sum_range_succ,sum_range_succ,sum_range_succ]
      simp [card_powersetCard,Nat.choose_two_right,show m-1-1=m-2 by omega]
    · intro i _ j _ hij
      apply disjoint_left.mpr
      intro A hi hj
      exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

theorem card_raw (m : ℕ) : (raw m).card = (choices m).card := by
  apply card_image_of_injOn
  intro A hA B hB h
  exact (recover _ false A ((choice ..).mp hA).1).symm.trans
    ((congrArg (jumps false) h).trans (recover _ false B ((choice ..).mp hB).1))

theorem card_band (m : ℕ) (hm : 3 ≤ m) :
    (band m).card =
      (if m ≤ 16 then 2^(m-1)-1 else (m-1)+(m-1)*(m-2)/2)*(12*m-1) := by
  rw [band,card_product,Nat.card_Icc,tails,card_erase_of_mem (special m hm),card_raw,card_choices,
    mul_comm]
  congr 1
  · split <;> omega
  · omega

theorem separate : (↑(range 34) : Set ℕ).PairwiseDisjoint (fun i => band (i+3)) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  rintro ⟨a,v⟩ hi hj
  have ei := ((band_iff (by omega : 3 ≤ i+3)).mp hi).2.2.1
  have ej := ((band_iff (by omega : 3 ≤ j+3)).mp hj).2.2.1
  omega

theorem count_formula (f : ℕ → Finset (ℕ × List Bool))
    (h : (↑(range 34) : Set ℕ).PairwiseDisjoint (fun i => f (i+3)))
    (hc : ∀ m, 3 ≤ m → (f m).card =
      (if m ≤ 16 then 2^(m-1)-1 else (m-1)+(m-1)*(m-2)/2)*(12*m-1)) :
    ((range 34).biUnion fun i => f (i+3)).card = 14184328 := by
  rw [card_biUnion h,show 34=14+20 by decide,sum_range_add]
  refine Eq.trans ?_ ScanCounts.scan_total
  apply congrArg₂ Nat.add
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [hc _ (by omega),ite_eq_left (by omega),show i+3-1=i+2 by omega]
  · refine sum_congr rfl fun i hi => ?_
    rw [hc _ (by omega),ite_eq_right (by omega),show 14+i+3=i+17 by omega,
      show i+17-1=i+16 by omega,show i+17-2=i+15 by omega]

theorem exhaustive : domain.card = 14184328 :=
  count_formula band separate card_band

end PathPeriods.SearchIndex
