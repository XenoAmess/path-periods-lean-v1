module

public import PathPeriods.WordExtension
public import PathPeriods.WordSpan

@[expose] public section
noncomputable section

namespace PathPeriods.WordRankCount

open Word WordRank WordExtension Polynomial

/-- The rank alphabet may be any finite set of the right size.
This keeps the count of the right block independent of its chosen ranks. -/
theorem evaluate (w : W) (a : ℕ) (S : Finset ℕ) (hs : S.card = a+w.length+1) :
    (P a w).eval 1 = ((ranks S (prepend a w)).card : ℂ) := by
  induction w generalizing a S with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hs
    rw [one a hs,Finset.card_singleton,P,eval_one,Nat.cast_one]
  | cons e v ih =>
    obtain ⟨s,b⟩ := e
    rw [List.length_cons] at hs
    have h := ih (a+1) S (by omega)
    cases s
    · rw [P,eval_sub,eval_mul,eval_mul,eval_X_pow,one_pow,one_mul,SingleGaussian.at_one,h]
      apply sub_eq_iff_eq_add.mpr
      rw [← Nat.cast_add,WordRankSplit.count b (by omega),Nat.cast_sum]
      have he (T : Finset ℕ) (ht : T ∈ S.powersetCard (v.length+1)) :
          ((ranks T v).card : ℂ) = (P 0 v).eval 1 := by
        have hc := (Finset.mem_powersetCard.mp ht).2
        simpa [prepend] using (ih 0 T (by omega)).symm
      rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]
      rw [show a+1+(v.length+1) = S.card by omega]
    · have he : ranks S (prepend a ((true,b)::v)) = ranks S (prepend (a+1) v) := by
        ext l
        rw [mem,mem,plus]
      rw [P,eval_mul,eval_X_pow,one_pow,one_mul,he,h]

theorem value (w : W) : (P 0 w).eval 1 = (E w : ℂ) := by
  rw [card]
  simpa [prepend] using evaluate w 0 (Finset.range (w.length+1)) (by simp)

theorem positive (w : W) : 0 < E w := by
  obtain ⟨c,hc,he⟩ := WordValuation.eval_one_pos 0 w
  rw [value] at he
  rwa [Nat.cast_injective (R:=ℂ) he]

theorem entry_sum (w : W) :
    (∑ j ∈ cuts w, (WordExpansion.nextEntry w j).eval 1) = (E w : ℂ) :=
  (WordLimit.entry_sum w).trans (value w)

theorem total (b : Bool) (w : W) :
    (∑ j ∈ cuts ((false,b)::w), (WordCut.A ((false,b)::w) j).eval 1) = (E w : ℂ) :=
  (WordAtOne.sum b w).trans (value w)

/-- The constant factor in the specialization is the extension count
of exactly the word obtained by removing the first minus. -/
theorem specialize (b : Bool) (w : W) :
    (WordSub.neg 0 ((false,b)::w)).map (evalRingHom (1:ℂ)) =
      C (E w : ℂ) * (1-X)^((cuts w).card-1) := by
  rw [WordAtOne.eval,value]

end PathPeriods.WordRankCount
