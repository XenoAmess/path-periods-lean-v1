module

public import PathPeriods.SearchIndex
public import PathPeriods.SingleFull
public import PathPeriods.LongReversal
public import PathPeriods.SieveFallback

@[expose] public section
noncomputable section

namespace PathPeriods.SearchRegion
open Word WordFull SingleGaussian Polynomial Finset SearchIndex
open scoped Classical

def mono (m : ℕ) := List.replicate (m-1) true
def w (m : ℕ) := Word.weak (false::mono m)

variable {m a d : ℕ}

theorem length_w (hm : 3 ≤ m) : (w m).length = m := by
  simp only [w,Word.weak,List.length_map,List.length_cons,mono,List.length_replicate]
  omega

theorem cut_w (hm : 3 ≤ m) : cuts (w m) = range m := by
  have h (k : ℕ) : cuts (Word.weak (List.replicate k true)) = range (k+1) := by
    induction k with
    | zero => simp [cuts,Word.weak]
    | succ k ih =>
      rw [List.replicate_succ,show Word.weak (true :: List.replicate k true) =
        (true,false)::Word.weak (List.replicate k true) from rfl,cuts,ih]
      rw [range_add_one (n:=k+1)]
      simp [Word.weak]
  change cuts (Word.weak (List.replicate (m-1) true)) = range m
  rw [h,show m-1+1=m by omega]

theorem poly (a m : ℕ) (hm : 3 ≤ m) : P a (w m) = G (a+1) m - X^(a+1) := by
  have h (k j : ℕ) : P j (Word.weak (List.replicate k true)) = 1 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,show Word.weak (true :: List.replicate k true) =
        (true,false)::Word.weak (List.replicate k true) from rfl,P,ih]
      simp
  change P a ((false,false)::Word.weak (List.replicate (m-1) true)) = _
  rw [P,h,h,Word.weak,List.length_map,List.length_replicate,show m-1+1=m by omega]
  simp

theorem sizes (hm : 3 ≤ m) (ha : m ≤ a) (hd : 0 < d) (hu : d ≤ a+m+1) :
    Word.size (signs a (w m)) d ↔ d ≤ a ∨ d ≤ m ∨ a+2 ≤ d := by
  by_cases he : d ≤ a
  · exact iff_of_true (ScanProof.prefix_size _ hd he) (Or.inl he)
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := ScanProof.long_size (by rw [length_w hm]; exact ha)
      (by omega : a < d) h
    rw [cut_w hm,mem_range] at hj
    rw [length_w hm] at e
    omega
  · intro h
    have hi := (WordInitial.initial a (w m) d).mpr (Or.inr
      ⟨a+m+1-d,by rw [cut_w hm,mem_range]; omega,by rw [length_w hm]; omega⟩)
    rw [Inversions.intervals_mem] at hi
    refine ⟨0,d-1,by omega,?_,Or.inl rfl,?_,by omega⟩
    · unfold signs
      omega
    · unfold signs
      exact hi.2.2.2.imp_left (by omega)

theorem hit_iff (hm : 3 ≤ m) (hd : 0 < d) (hu : d ≤ a+m+1) :
    hit a (w m) d ↔ (d ≤ a ∨ d ≤ m ∨ a+2 ≤ d) ∧ ¬Single.Candidate a m d := by
  have e := SingleClear.pole_exists_iff a hm hd hu (fun h => SingleFull.large hm d h hu)
  rw [← poly a m hm] at e
  have el : a+m+1 = a+(w m).length+1 := by rw [length_w hm]
  have H (ζ : ℂ) (hζ : IsPrimitiveRoot ζ d) :
      rootMultiplicity ζ (P a (w m)) < rootMultiplicity ζ (Poles.Q ℂ (a+m+1)) ↔
      hit a (w m) d := by rw [el,pole_iff hd hζ]
  have z := Complex.isPrimitiveRoot_exp d hd.ne'
  constructor
  · intro h
    have g := e.mp ⟨_,z,(H _ z).mpr h⟩
    rw [Intervals.sizes (b:=1) (by decide)] at g
    exact ⟨by omega,g.2⟩
  · intro h
    obtain ⟨ζ,hz,hp⟩ := e.mpr ⟨by rw [Intervals.sizes (b:=1) (by decide)]; omega,
      h.2⟩
    exact (H _ hz).mp hp

theorem congr_fold {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ d, 0 < d → d ≤ n → (p d ↔ q d)) :
    One.foldLcm (fun d => decide (p d)) n = One.foldLcm (fun d => decide (q d)) n := by
  apply Nat.dvd_antisymm
  · exact One.fold_dvd_iff.mpr fun d hd hl he => One.fold_dvd_iff.mp (dvd_refl _) d hd hl
      (decide_eq_true ((h d hd hl).mp (of_decide_eq_true he)))
  · exact One.fold_dvd_iff.mpr fun d hd hl he => One.fold_dvd_iff.mp (dvd_refl _) d hd hl
      (decide_eq_true ((h d hd hl).mpr (of_decide_eq_true he)))

theorem same (hm : 3 ≤ m) (ha : m ≤ a) :
    Word.D (signs a (w m)) = Single.D a m ∧ T a (w m) = Single.T a m := by
  have hl : (signs a (w m)).length = a+m := by simp [signs,prepend,length_w hm]
  rw [Word.D,hl,Single.D,T,length_w hm,Single.T]
  exact ⟨congr_fold (fun _ => sizes hm ha),congr_fold (fun _ => hit_iff hm)⟩

def singles (m : ℕ) := Icc (2*m+2) (14*m) ×ˢ ({mono m} : Finset (List Bool))
def oneMinus := (range 34).biUnion fun i => singles (i+3)

attribute [local irreducible] oneMinus domain singles

theorem single_iff (a : ℕ) (v : List Bool) :
    (a,v) ∈ oneMinus ↔ ∃ m, 3 ≤ m ∧ m ≤ 36 ∧ 2*m+2 ≤ a ∧ a ≤ 14*m ∧ v = mono m := by
  simp only [oneMinus,mem_biUnion,mem_range,singles,mem_product,mem_singleton,mem_Icc]
  constructor
  · rintro ⟨i,hi,⟨hl,hu⟩,rfl⟩
    exact ⟨i+3,by omega,by omega,hl,hu,rfl⟩
  · rintro ⟨m,h,g,hl,hu,rfl⟩
    exact ⟨m-3,by omega,by rw [Nat.sub_add_cancel h]; exact ⟨⟨hl,hu⟩,rfl⟩⟩

theorem singles_subset (m : ℕ) (hm : 3 ≤ m) : singles m ⊆ band m := by
  rintro ⟨a,v⟩ h
  simp only [singles,mem_product,mem_Icc,mem_singleton] at h
  rcases h with ⟨⟨ha,hb⟩,rfl⟩
  rw [band_iff hm]
  refine ⟨ha,hb,by simp [mono];omega,Or.inr ?_,?_⟩
  · have e (k : ℕ) : runs true (List.replicate k true) = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,runs,ih]
    rw [mono,show m-1=m-2+1 by omega,List.replicate_succ]
    simp [runs,e]
  · rw [ne_eq,WordClassification.shape]
    rintro ⟨k,he⟩
    have h := congrArg (fun l : List Bool => l.count true) he
    have g (j : ℕ) : (List.replicate j false).count true = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ,ih]
    simp [mono,g] at h
    omega

theorem singles_in : oneMinus ⊆ domain := by
  intro p hp
  rw [oneMinus,mem_biUnion] at hp
  obtain ⟨i,hi,h⟩ := hp
  rw [domain,mem_biUnion]
  exact ⟨i,hi,singles_subset (i+3) (by omega) h⟩

theorem count_single : oneMinus.card = 7922 := by
  have h : (↑(range 34) : Set ℕ).PairwiseDisjoint (fun i => singles (i+3)) := by
    intro i hi j hj h
    exact Disjoint.mono (singles_subset _ (by omega)) (singles_subset _ (by omega))
      (separate hi hj h)
  rw [oneMinus,card_biUnion h]
  have e (i : ℕ) : (singles (i+3)).card = 12*(i+3)-1 := by
    simp only [singles,card_product,card_singleton,mul_one,Nat.card_Icc]
    omega
  simp only [e,← ScanCounts.sum_range]
  decide +kernel

def extras := ((SieveFallback.samples.map (fun p => (p.1,p.2.tail))).filter
  (fun p => p.2 != mono (p.2.length+1))).toFinset

def sampleOK (p : ℕ × List Bool) : Bool :=
  let m := p.2.length+1
  decide (3 ≤ m ∧ m ≤ 36 ∧ 2*m+2 ≤ p.1 ∧ p.1 ≤ 14*m ∧
    (m ≤ 16 ∨ runs false p.2 ≤ 3) ∧ Inversions.I (false::p.2) ≠ 1 ∧
    p.2 ≠ mono m ∧ (p.1,false::p.2) ∈ SieveFallback.samples)

theorem extra_ok : extras.card = 13 ∧ ∀ p ∈ extras, sampleOK p = true := by
  decide +kernel

attribute [local irreducible] extras

theorem extra_spec {a : ℕ} {v : List Bool} (h : (a,v) ∈ extras) :
    (a,v) ∈ domain ∧ (a,v) ∉ oneMinus ∧ T a (Word.weak (false::v)) =
    Word.D (signs a (Word.weak (false::v))) := by
  have e := extra_ok.2 _ h
  simp only [sampleOK,decide_eq_true_eq] at e
  obtain ⟨l,r,hl,hr,g,ne,hne,hs⟩ := e
  refine ⟨(domain_iff a v).mpr ⟨l,r,hl,hr,g,ne⟩,?_,SieveFallback.fallback _ _ hs⟩
  intro h'
  obtain ⟨m,hm,_,_,_,he⟩ := (single_iff a v).mp h'
  apply hne
  rw [he,show (mono m).length+1=m by simp only [mono,List.length_replicate];omega]

def remaining := domain \ (oneMinus ∪ extras)


attribute [local irreducible] remaining

theorem count_remaining : remaining.card = 14176393 := by
  have h : Disjoint oneMinus extras := by
    apply disjoint_left.mpr
    rintro ⟨a,v⟩ hs he
    exact (extra_spec (a:=a) (v:=v) he).2.1 hs
  have e : extras ⊆ domain := by
    rintro ⟨a,v⟩ he
    exact (extra_spec (a:=a) (v:=v) he).1
  have helper {A B C : Finset (ℕ × List Bool)} (u : B ⊆ A) (v : C ⊆ A)
      (q : Disjoint B C) (ca : A.card = 14184328) (cb : B.card = 7922) (cc : C.card = 13) :
      (A \ (B ∪ C)).card = 14176393 := by
    rw [card_sdiff_of_subset (union_subset u v),card_union_of_disjoint q,ca,cb,cc]
  rw [remaining]
  exact helper singles_in e h exhaustive count_single extra_ok.1

def loses (a : ℕ) (v : List Bool) :=
  T a (Word.weak (false::v)) < Word.D (signs a (Word.weak (false::v)))

def listed (a : ℕ) (v : List Bool) :=
  (a = 44 ∧ v = List.replicate 7 true) ∨ (a = 134 ∧ v = List.replicate 25 true)

theorem known {a : ℕ} {v : List Bool} (h : (a,v) ∈ oneMinus) :
    loses a v ↔ listed a v := by
  obtain ⟨m,hm,hu,ha,_,rfl⟩ := (single_iff a v).mp h
  obtain ⟨hd,ht⟩ := same hm (by omega : m ≤ a)
  change T a (w m) < Word.D (signs a (w m)) ↔ _
  rw [hd,ht,LongReversal.scan hm hu ha,listed]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro (⟨ha',he⟩|⟨ha',he⟩) <;>
      have hh := congrArg List.length he <;>
      simp only [mono,List.length_replicate] at hh <;> omega

theorem listed_in {a : ℕ} {v : List Bool} (h : listed a v) : (a,v) ∈ oneMinus := by
  rw [single_iff]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨8,by decide⟩
  · exact ⟨26,by decide⟩

/-- Count actual inputs and isolate exactly what remains to be checked.
No assumption on a computed table is used in this equivalence. -/
theorem verifyS_partition :
    domain.card = 14184328 ∧
    (∀ a v, (a,v) ∈ domain ↔ eligible a v) ∧
    oneMinus.card = 7922 ∧ extras.card = 13 ∧ remaining.card = 14176393 ∧
    (∀ a v, listed a v → eligible a v ∧ loses a v) ∧
    ((∀ a v, eligible a v → (loses a v ↔ listed a v)) ↔
      ∀ a v, (a,v) ∈ remaining → T a (Word.weak (false::v)) =
        Word.D (signs a (Word.weak (false::v)))) := by
  refine ⟨exhaustive,domain_iff,count_single,extra_ok.1,count_remaining,?_,?_⟩
  · intro a v h
    have e := listed_in (a:=a) (v:=v) h
    exact ⟨(domain_iff a v).mp (singles_in e),(known (a:=a) (v:=v) e).mpr h⟩
  constructor
  · intro h a v hv
    rw [remaining,mem_sdiff] at hv
    obtain ⟨hi,he⟩ := hv
    have hd := WordGeometry.D_pos (signs a (Word.weak (false::v)))
    have hn : ¬loses a v := fun hl => he (mem_union_left _
      (listed_in ((h a v ((domain_iff a v).mp hi)).mp hl)))
    exact le_antisymm (Nat.le_of_dvd hd (T_dvd_D ..)) (not_lt.mp hn)
  · intro h a v hv
    by_cases hs : (a,v) ∈ oneMinus
    · exact known (a:=a) (v:=v) hs
    have e : T a (Word.weak (false::v)) = Word.D (signs a (Word.weak (false::v))) := by
      by_cases he : (a,v) ∈ extras
      · exact (extra_spec (a:=a) (v:=v) he).2.2
      apply h a v
      rw [remaining,mem_sdiff]
      exact ⟨(domain_iff a v).mpr hv,fun hm =>
        (mem_union.mp hm).elim hs he⟩
    exact iff_of_false (by unfold loses; rw [e]; exact lt_irrefl _) (fun q => hs (listed_in (a:=a) (v:=v) q))

def oldSingles := ((SieveFallback.samples.map (fun p => (p.1,p.2.tail))).filter
  (fun p => p.2 == mono (p.2.length+1))).toFinset

theorem verifyS_overlap :
    oldSingles.card = 11 ∧ oldSingles ⊆ oneMinus ∧
    (SieveFallback.samples.map (fun p => (p.1,p.2.tail))).toFinset = oldSingles ∪ extras ∧
    Disjoint oneMinus extras := by
  have check : oldSingles.card = 11 ∧ ∀ p ∈ oldSingles,
      3 ≤ p.2.length+1 ∧ p.2.length+1 ≤ 36 ∧ 2*(p.2.length+1)+2 ≤ p.1 ∧
      p.1 ≤ 14*(p.2.length+1) ∧ p.2 = mono (p.2.length+1) := by decide +kernel
  refine ⟨check.1,?_,?_,?_⟩
  · rintro ⟨a,v⟩ he
    exact (single_iff a v).mpr ⟨v.length+1,check.2 _ he⟩
  · ext p
    simp only [oldSingles,extras,mem_union,List.mem_toFinset,List.mem_filter,
      beq_iff_eq,bne_iff_ne]
    tauto
  · apply disjoint_left.mpr
    rintro ⟨a,v⟩ hs he
    exact (extra_spec (a:=a) (v:=v) he).2.1 hs

theorem verifyS_known :
    ∀ a v, (a,v) ∈ oneMinus ∪ extras → eligible a v ∧ (loses a v ↔ listed a v) := by
  intro a v h
  rcases mem_union.mp h with hs|he
  · exact ⟨(domain_iff a v).mp (singles_in hs),known (a:=a) (v:=v) hs⟩
  obtain ⟨hi,hn,ht⟩ := extra_spec (a:=a) (v:=v) he
  exact ⟨(domain_iff a v).mp hi,iff_of_false
    (by unfold loses; rw [ht]; exact lt_irrefl _) (fun q => hn (listed_in (a:=a) (v:=v) q))⟩

end PathPeriods.SearchRegion
