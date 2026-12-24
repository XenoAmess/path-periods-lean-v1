module
public import PathPeriods.ExceptionalCount

@[expose] public section

/-!
The exact series for one negative edge. The word is +^a - +^(m-1),
where the left block has a+1 vertices and the right block has m ≥ 1.
-/

noncomputable section
namespace PathPeriods.SingleCount

open Polynomial
open PathPeriods.Count (Blocks violates middle_edge unshift succ_sum succ_sorted
  shifted mem_shifted chain chain_shift chain_mul_denom)
open ExceptionalCount (arm Family fits_left)
open scoped Classical

/-- Independent weak chains in reverse order within each block. -/
def pairSet (k m N : ℕ) : Finset Blocks := ((arm k).prod (arm m)).fibre N

theorem mem_pairSet {k m N : ℕ} {l r : List ℕ} :
    (l,r) ∈ pairSet k m N ↔
      (l.length = k ∧ l.Pairwise (· ≤ ·)) ∧
      (r.length = m ∧ r.Pairwise (· ≤ ·)) ∧ l.sum + r.sum = N := by
  rw [pairSet,Family.mem]
  exact and_assoc

theorem pairSet_coeff (k m N : ℕ) :
    PowerSeries.coeff N (chain k * chain m) = (pairSet k m N).card := by
  change PowerSeries.coeff N ((arm k).series * (arm m).series) = _
  rw [← Family.series_prod, Family.coeff]
  rfl

/-- A violation is a strict decrease across the cut. It is generated from
one weak chain by increasing the entire left block by one. -/
def splitAt (m : ℕ) (l : List ℕ) : Blocks := ((l.drop m).map Nat.succ,l.take m)

theorem splitAt_inj (m : ℕ) : Function.Injective (splitAt m) := by
  intro l r he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have h₃ : l.drop m = r.drop m := List.map_injective_iff.mpr Nat.succ_injective h₁
  calc
    l = l.take m ++ l.drop m := (List.take_append_drop _ _).symm
    _ = r.take m ++ r.drop m := by rw [h₂,h₃]
    _ = r := List.take_append_drop _ _

theorem splitAt_mem {k m N : ℕ} {l : List ℕ} (h : l ∈ shifted k (k+m) N) :
    splitAt m l ∈ (pairSet k m N).filter violates := by
  obtain ⟨hl,hs,hp⟩ := mem_shifted.mp h
  have hw := List.take_append_drop m l
  have ht : (l.take m).length = m := by rw [List.length_take]; omega
  have hd : (l.drop m).length = k := by rw [List.length_drop]; omega
  have hi : (l.take m).sum + (l.drop m).sum = l.sum := by rw [← List.sum_append, hw]
  obtain ⟨hr,hleft,hlt⟩ := List.pairwise_append.mp (hw.symm ▸ hp :
    (l.take m ++ l.drop m).Pairwise (· ≤ ·))
  rw [Finset.mem_filter, splitAt, mem_pairSet]
  refine ⟨⟨⟨by rw [List.length_map,hd],(succ_sorted _).mpr hleft⟩,⟨ht,hr⟩,?_⟩,?_⟩
  · rw [succ_sum,hd]
    omega
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_of_le (hlt y hy a ha)

theorem bad_card (k m N : ℕ) (hm : 0 < m) :
    ((pairSet k m N).filter violates).card = (shifted k (k+m) N).card := by
  symm
  apply Finset.card_bij (fun l _ => splitAt m l)
  · exact fun _ h => splitAt_mem h
  · exact fun _ _ _ _ h => splitAt_inj m h
  · rintro ⟨l,r⟩ h
    rw [Finset.mem_filter, mem_pairSet] at h
    obtain ⟨⟨⟨hl,hpl⟩,⟨hr,hpr⟩,hs⟩,hv⟩ := h
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < r.length by omega)
    obtain ⟨t,rfl⟩ := unshift (l := l) fun x hx =>
      lt_of_le_of_lt (Nat.zero_le z) (hv x hx z hz)
    rw [List.length_map] at hl
    rw [succ_sum,hl] at hs
    rw [succ_sorted] at hpl
    refine ⟨r ++ t, ?_, ?_⟩
    · rw [mem_shifted,List.length_append,List.sum_append,List.pairwise_append]
      refine ⟨by omega,by omega,hpr,hpl,?_⟩
      intro y hy x hx
      exact Nat.le_of_lt_succ (hv (x+1) (List.mem_map.mpr ⟨x,hx,rfl⟩) y hy)
    · rw [splitAt,← hr,List.take_left,List.drop_left]

def good (a m N : ℕ) := (pairSet (a+1) m N).filter (fun p => ¬violates p)

def path (a m : ℕ) : PowerSeries ℂ := PowerSeries.mk (fun N => (good a m N).card)

theorem difference (a m : ℕ) (hm : 0 < m) :
    path a m = chain (a+1) * chain m -
      chain (a+m+1) * (PowerSeries.X : PowerSeries ℂ) ^ (a+1) := by
  apply PowerSeries.ext
  intro N
  rw [path,PowerSeries.coeff_mk,map_sub,pairSet_coeff,chain_shift,eq_sub_iff_add_eq]
  have h := Finset.card_filter_add_card_filter_not (s := pairSet (a+1) m N) violates
  rw [bad_card _ _ _ hm, Nat.add_right_comm a 1 m] at h
  rw [add_comm,← Nat.cast_add]
  exact congrArg (fun x : ℕ => (x : ℂ)) h

theorem clear (k : ℕ) : chain k * (Poles.Q ℂ k : PowerSeries ℂ) = 1 := chain_mul_denom k

/-- An identity of formal series, requiring no separate construction of a
Gaussian polynomial. All positive block lengths are allowed. -/
theorem formula (a m : ℕ) (hm : 0 < m) :
    path a m * ((Poles.Q ℂ (a+1) * Poles.Q ℂ m * Poles.Q ℂ (a+m+1) : ℂ[X]) : PowerSeries ℂ) =
      ((Poles.Q ℂ (a+m+1) - X^(a+1) * Poles.Q ℂ (a+1) * Poles.Q ℂ m : ℂ[X]) :
        PowerSeries ℂ) := by
  rw [difference a m hm]
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_X]
  rw [sub_mul]
  apply congrArg₂ (· - ·)
  · trans (chain (a+1) * (Poles.Q ℂ (a+1) : PowerSeries ℂ)) *
      (chain m * (Poles.Q ℂ m : PowerSeries ℂ)) * (Poles.Q ℂ (a+m+1) : PowerSeries ℂ)
    · ac_rfl
    · rw [clear,clear,one_mul,one_mul]
  · trans (chain (a+m+1) * (Poles.Q ℂ (a+m+1) : PowerSeries ℂ)) *
      PowerSeries.X^(a+1) * (Poles.Q ℂ (a+1) : PowerSeries ℂ) * (Poles.Q ℂ m : PowerSeries ℂ)
    · ac_rfl
    · rw [clear,one_mul]

/-- Concatenate the two blocks in path order. -/
def read (p : Blocks) := p.1.reverse ++ p.2.reverse

theorem read_weight (l r : List ℕ) : (read (l,r)).sum = l.sum + r.sum := by
  simp [read]

theorem fits_right (y : ℕ) (t : List ℕ) :
    Fibres.Fits (List.replicate t.length true) (y :: t) ↔
      (y :: t).Pairwise (fun a b => b ≤ a) := by
  induction t generalizing y with
  | nil => simp [Fibres.Fits]
  | cons z t ih =>
    rw [List.length_cons,List.replicate_succ,Fibres.Fits]
    simp only [ite_true,ih]
    constructor
    · rintro ⟨hzz,h⟩
      rw [List.pairwise_cons,List.forall_mem_cons]
      exact ⟨⟨hzz,fun j hj => le_trans ((List.pairwise_cons.mp h).1 j hj) hzz⟩,h⟩
    · intro h
      rw [List.pairwise_cons,List.forall_mem_cons] at h
      exact ⟨h.1.1,h.2⟩

theorem fits_blocks {a m : ℕ} {l r : List ℕ} (hm : 0 < m)
    (hl : l.length = a+1) (hr : r.length = m) :
    Fibres.Fits (Fibres.word a 1 (m-1)) (read (l,r)) ↔
      l.Pairwise (· ≤ ·) ∧ r.Pairwise (· ≤ ·) ∧ ¬violates (l,r) := by
  obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
  have he : r.reverse.length = (m-1)+1 := by rw [List.length_reverse,hr]; omega
  obtain ⟨y,u,hu⟩ := List.exists_of_length_succ _ he
  have ht : t.length = a := Nat.succ.inj hl
  have hm' : u.length = m-1 := by rw [hu,List.length_cons] at he; exact Nat.succ.inj he
  have hn : r ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hy : y = r.getLast hn := by
    have h := List.head_reverse (List.reverse_ne_nil_iff.mpr hn)
    simpa only [hu,List.head_cons] using h
  have hs : (y :: u).Pairwise (fun a b => b ≤ a) ↔ r.Pairwise (· ≤ ·) := by
    rw [←hu,List.pairwise_reverse]
  simp only [read,List.reverse_cons,List.append_assoc,List.singleton_append,hu,
    Fibres.word,List.replicate_one,List.singleton_append,←ht,←hm',fits_left,Fibres.Fits,
    Bool.false_eq_true,ite_false,fits_right,hs]
  constructor
  · rintro ⟨hpl,hxy,hpr⟩
    refine ⟨hpl,hpr,(middle_edge hpl hpr (by simp) hn).mpr ?_⟩
    rw [←hy]
    exact hxy
  · rintro ⟨hpl,hpr,h⟩
    have hxy := (middle_edge hpl hpr (by simp) hn).mp h
    rw [←hy] at hxy
    exact ⟨hpl,hxy,hpr⟩

theorem mem_good {a m N : ℕ} {l r : List ℕ} (hm : 0 < m) :
    (l,r) ∈ good a m N ↔ l.length = a+1 ∧ r.length = m ∧
      Fibres.Fits (Fibres.word a 1 (m-1)) (read (l,r)) ∧ (read (l,r)).sum = N := by
  rw [good,Finset.mem_filter,mem_pairSet,read_weight]
  constructor
  · rintro ⟨⟨⟨hl,hpl⟩,⟨hr,hpr⟩,hs⟩,hv⟩
    exact ⟨hl,hr,(fits_blocks hm hl hr).mpr ⟨hpl,hpr,hv⟩,hs⟩
  · rintro ⟨hl,hr,hf,hs⟩
    obtain ⟨hpl,hpr,hv⟩ := (fits_blocks hm hl hr).mp hf
    exact ⟨⟨⟨hl,hpl⟩,⟨hr,hpr⟩,hs⟩,hv⟩

def labels (a m N : ℕ) : Finset (List ℕ) := (good a m N).image read

theorem mem_labels {a m N : ℕ} {l : List ℕ} (hm : 0 < m) :
    l ∈ labels a m N ↔ Fibres.Fits (Fibres.word a 1 (m-1)) l ∧ l.sum = N := by
  rw [labels,Finset.mem_image]
  constructor
  · rintro ⟨⟨p,q⟩,hp,rfl⟩
    exact ((mem_good hm).mp hp).2.2
  · rintro ⟨hf,hs⟩
    have hlen := Fibres.fits_length hf
    simp only [Fibres.word, List.length_append, List.length_replicate] at hlen
    let x := (l.take (a+1)).reverse
    let y := (l.drop (a+1)).reverse
    have hx : x.length = a+1 := by unfold x; rw [List.length_reverse,List.length_take]; omega
    have hy : y.length = m := by unfold y; rw [List.length_reverse,List.length_drop]; omega
    have he : read (x,y) = l := by simp [read,x,y]
    refine ⟨(x,y),(mem_good hm).mpr ⟨hx,hy,?_⟩,he⟩
    rw [he]
    exact ⟨hf,hs⟩

theorem coeff_labels (a m N : ℕ) :
    PowerSeries.coeff N (path a m) = (labels a m N).card := by
  rw [path,PowerSeries.coeff_mk,labels]
  have hi : Set.InjOn read (↑(good a m N)) := by
    rintro ⟨l,r⟩ hp ⟨x,y⟩ hq he
    have hl := (mem_pairSet.mp (Finset.mem_filter.mp hp).1).1.1
    have hx := (mem_pairSet.mp (Finset.mem_filter.mp hq).1).1.1
    obtain ⟨h₁,h₂⟩ := List.append_inj he (by simp [hl,hx])
    exact Prod.ext (List.reverse_inj.mp h₁) (List.reverse_inj.mp h₂)
  rw [Finset.card_image_of_injOn hi]

end PathPeriods.SingleCount
