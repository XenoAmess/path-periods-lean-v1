module

public import PathPeriods.BitMoment

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open Word WordPoly IntegerTest Polynomial Poles

theorem degreeQ (t : ℕ) : (Q ℂ t).natDegree ≤ t*t := by
  induction t with
  | zero => simp [Q]
  | succ t h =>
    rw [SingleGaussian.degree_Q_step]
    nlinarith

theorem padded (s : List Bool) :
    P 0 (weak s) = numerator (Finset.range (count s)) (coeffs s) id := by
  rw [integer]
  unfold numerator coeffs
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_range]
    have h := degree_bound 0 (weak s)
    have hd := degreeQ (0+(weak s).length)
    rw [← map_PZ,natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective)] at h
    have hi' := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    simp only [zero_add,weak,List.length_map] at hd h hi'
    unfold count n
    nlinarith
  · intro i _ hi
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hi)]

theorem test (s : List Bool) {d : ℕ} (hd : 0 < d) :
    WordFull.hit 0 (weak s) d ↔ ∃ k < n s / d,
      0 < energy (Finset.range (count s)) (coeffs s) id d k := by
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have hp := WordSeries.nonzero 0 (weak s)
  rw [padded] at hp
  rw [← WordFull.pole_iff hd hz,Q_mult hd hz,padded,WordTest.pole_test _ _ _ hd hz hp,
    Finset.card_range,show 0+(weak s).length+1 = n s by simp [weak,n],
    min_eq_left ((Nat.div_le_self _ _).trans (show n s ≤ count s by unfold count n; nlinarith))]

theorem foldEq {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (e : ∀ i, 0 < i → (p i ↔ q i)) (k : ℕ) :
    One.foldLcm (fun i => decide (p i)) k = One.foldLcm (fun i => decide (q i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [One.foldLcm,ih,e _ (Nat.succ_pos k)]

theorem Explicit.period {s : F.X → List Bool} (a : Explicit F s) :
    Fast F (fun x => WordFull.T 0 (weak (s x))) := by
  let good := fun x d => ∃ k < n (s x)/d,
    0 < energy (Finset.range (count (s x))) (coeffs (s x)) id d k
  have h : Fast F (fun x => One.foldLcm (fun d => decide (good x d)) (n (s x))) := by
    apply Fast.lcm (v:=good) a.fn a.bn
    let B := span F (fun x => n (s x))
    have l := idxPull F (fun x => n (s x))
    have b := a.up l
    have D := (Fast.idx a.bn).add (.lit _ 1)
    have bd := a.bn.idx.add (.lit _ 1)
    let r := fun z : B.X => n (s z.1)/(z.2.val+1)
    have hr : Small B r := b.bn.sub (fun _ => Nat.div_le_self ..)
    have L := idxPull B r
    apply Fast.any (F:=B) (v:=fun z k =>
      0 < energy (Finset.range (count (s z.1))) (coeffs (s z.1)) id (z.2.val+1) k)
      (b.fn.div D) hr
    exact (Fast.lit _ 0).cast.ltZ ((b.up L).eng (D.up L) (Fast.idx hr) (bd.up L) hr.idx)
  refine h.castEq fun x => ?_
  unfold WordFull.T
  rw [show 0+(weak (s x)).length+1 = n (s x) by simp [weak,n]]
  exact foldEq (fun _ hd => (test (s x) hd).symm) _

theorem expand (a : ℕ) (s : List Bool) :
    let l := WordFull.signs a (weak s)
    WordFull.T 0 (weak l) = WordFull.T a (weak s) := by
  have h : weak (WordFull.signs a (weak s)) = prepend a (weak s) := by
    simp [weak,WordFull.signs,prepend,Function.comp_def]
  dsimp only
  rw [h,WordFull.T,WordFull.T,show 0+(prepend a (weak s)).length+1 =
    a+(weak s).length+1 by simp [prepend]]
  apply foldEq
  intro d hd
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [← WordFull.pole_iff hd hz,← WordFull.pole_iff hd hz,← map_PZ,← map_PZ,
    TripleValue.leading,zero_add,show (prepend a (weak s)).length = a+(weak s).length by
      simp [prepend],zero_add]

theorem Explicit.prefix {s : F.X → List Bool} {a : F.X → ℕ} (b : Explicit F s)
    (f : Fast F a) (g : Small F a) : Explicit F (fun x => WordFull.signs (a x) (weak (s x))) := by
  have he (x : F.X) : WordFull.signs (a x) (weak (s x)) = List.replicate (a x) true ++ s x := by
    simp [WordFull.signs,prepend,weak,Function.comp_def]
  simp only [he]
  refine ⟨?_,?_,?_⟩
  · simpa only [List.length_append,List.length_replicate] using f.add b.len
  · simpa only [List.length_append,List.length_replicate] using g.add b.bound
  intro G u h j hj
  refine ((hj.lt (f.up h)).or (((f.up h).le hj).and (b.entry h (hj.sub (f.up h))))).castEq ?_
  intro z
  by_cases e : j z < a (u z)
  · simp [List.getElem?_append_left (by simpa using e :
      j z < (List.replicate (a (u z)) true).length),e]
  · simp [List.getElem?_append_right (by simpa using not_lt.mp e :
      (List.replicate (a (u z)) true).length ≤ j z),e,not_lt.mp e]

end PathPeriods.BitModel
