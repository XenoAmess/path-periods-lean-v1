module

public import PathPeriods.WordJoin
public import PathPeriods.WordGeometry

@[expose] public section
noncomputable section

namespace PathPeriods.WordShuffle

open Word WordLabelling MajorOrder MajorChain ChainAttach Polynomial SingleGaussian
open scoped Classical

theorem faces (w : W) :
    F 0 w = ∑ T ∈ (TiedWeight.strict (Reverse.edge (w.map Prod.fst))
        (WordVector.marks w)).powerset, PowerSeries.C ((-1:ℂ)^T.card) *
      IdealCount.F (TiedWeight.close (Reverse.edge (w.map Prod.fst)) T)
        TiedWeight.weak Finset.univ := by
  rw [WordVector.series,TiedWeight.series]

theorem clears (w : W) {T : Finset (Vertex w × Vertex w)}
    (hT : T ∈ (TiedWeight.strict (Reverse.edge (w.map Prod.fst))
      (WordVector.marks w)).powerset) {x : Vertex w → ℝ}
    (hx : Geometry.Vertex (TiedWeight.close (Reverse.edge (w.map Prod.fst)) T) x) :
    Geometry.Clears (D (w.map Prod.fst)) x :=
  (WordGeometry.clears _ _).mpr dvd_rfl _ (TiedSlice.vertex hT hx)

/-- One summand for each extension, including the singleton path. -/
theorem expansion (a : ℕ) (w : W) {ω : Vertex w → ℕ} (hi : Function.Injective ω)
    (h : Compatible w ω) :
    P a w = ∑ e ∈ extns (Reverse.edge (w.map Prod.fst)) (w.length+1),
      X ^ (maj ω e + a*tailCount ω e (e.symm 0)) * G a (e.symm 0).val := by
  have he := WordSeries.series a w
  rw [WordJoin.series h a,ShuffleSum.series (n:=w.length) (by simp [Vertex,Reverse.V])
    hi (fun i => by simp [Reverse.edge])] at he
  exact Polynomial.coe_injective ℂ he.symm

theorem terms (w : W) :
    (extns (Reverse.edge (w.map Prod.fst)) (w.length+1)).card = WordExtension.E w := by
  obtain ⟨f,h⟩ := exists_labels w
  have hi : Function.Injective (fun i => (f i).val) := fun _ _ he => f.injective (Fin.ext he)
  apply Nat.cast_injective (R:=ℂ)
  rw [← MajorIndex.value _ (fun i => (f i).val),← WordLabelling.numerator w hi h,
    WordRankCount.value]

theorem bounds {V : Type} {n : ℕ} (ω : V → ℕ) (e : Fin (n+1) ≃ V) (k : Fin (n+1)) :
    2 * maj ω e ≤ n*(n+1) ∧ tailCount ω e k + k.val ≤ n := by
  constructor
  · have hb := MajorChain.bound ω e
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm] at hb
    omega
  · rw [ChainAttach.tail]
    have hc : (Finset.univ.filter fun i : Fin n =>
        k.val ≤ i.val ∧ ω (e i.succ) < ω (e i.castSucc)).card ≤
        (Finset.Ico k.val n).card := by
      apply Finset.card_le_card_of_injOn (fun i => i.val)
      · intro i hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2.1,i.isLt⟩
      · exact fun _ _ _ _ h => Fin.ext h
    rw [Nat.card_Ico] at hc
    omega

end PathPeriods.WordShuffle
