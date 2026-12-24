module

public import PathPeriods.WordBinomial

@[expose] public section
noncomputable section

namespace PathPeriods.WordDescentPoly

open Word WordRank WordDescent WordPermutation WordExtension WordBinomial Polynomial

/-- The binomial recursion of Diaz-Lopez, Harris, Insko, Omar and Sagan,
indexed by path words. Its permutation interpretation is proved below. -/
def d : W → ℂ[X]
  | [] => 1
  | (true,_)::w => d w
  | (false,_)::w => basis (w.length+1) * C (E w : ℂ) - d w

theorem eval_prefix (w : W) (a : ℕ) :
    (d w).eval ((a+w.length+1 : ℕ) : ℂ) = (P a w).eval 1 := by
  induction w generalizing a with
  | nil => simp [d,P]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    rw [List.length_cons,show a+(w.length+1)+1 = a+1+w.length+1 by omega]
    cases s
    · rw [d,eval_sub,eval_mul,eval_C,ih,WordBinomial.natural (by omega),
        P,eval_sub,eval_mul,eval_mul,eval_X_pow,one_pow,one_mul,SingleGaussian.at_one,
        WordRankCount.value,show a+1+(w.length+1) = a+1+w.length+1 by omega]
    · rw [d,ih,P,eval_mul,eval_X_pow,one_pow,one_mul]

theorem at_size (w : W) : (d w).eval ((w.length+1 : ℕ) : ℂ) = (E w : ℂ) := by
  simpa using (eval_prefix w 0).trans (WordRankCount.value w)

theorem large (w : W) {n : ℕ} (hn : w.length < n) :
    (d w).eval (n : ℂ) = ((perms n (positions w)).card : ℂ) := by
  obtain ⟨a,rfl⟩ : ∃ a, n = a+w.length+1 := ⟨n-(w.length+1),by omega⟩
  have he : E (prepend a w) = (ranks (Finset.range (a+w.length+1)) (prepend a w)).card := by
    rw [WordExtension.card]
    simp [prepend]
  rw [eval_prefix,WordRankCount.evaluate _ _ (Finset.range (a+w.length+1)) (by simp),
    ← he,WordPermutation.count,shift]
  simp [prepend]

/-- Even if the word begins with redundant plus signs, the domain only
requires n positive and strictly larger than every descent position. -/
theorem counts (w : W) {n : ℕ} (hn : 0 < n) (hs : ∀ i ∈ positions w, i < n) :
    (d w).eval (n : ℂ) = ((perms n (positions w)).card : ℂ) := by
  induction w with
  | nil => exact large _ hn
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases s
    · exact large _ (hs (w.length+1) (by simp [positions]))
    · exact ih hs

theorem unique (w : W) (p : ℂ[X])
    (hp : ∀ n : ℕ, 0 < n → (∀ i ∈ positions w, i < n) →
      p.eval (n : ℂ) = ((perms n (positions w)).card : ℂ)) : p = d w := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℂ := fun a => ((a+w.length+1 : ℕ) : ℂ)
  have hi : Function.Injective f := by
    intro x y h
    have := Nat.cast_injective (R:=ℂ) h
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨a,rfl⟩
  change p.eval ((a+w.length+1 : ℕ) : ℂ) = (d w).eval ((a+w.length+1 : ℕ) : ℂ)
  rw [large w (by omega)]
  exact hp _ (by omega) fun i hi => by have := (bounds hi).2; omega

theorem depends {u v : W} (h : positions u = positions v) : d u = d v := by
  apply unique
  intro n hn hs
  rw [← h] at hs ⊢
  exact counts _ hn hs

theorem recurrence (w : W) (b : Bool) :
    d ((false,b)::w) =
      basis (w.length+1) * C ((d w).eval ((w.length+1 : ℕ) : ℂ)) - d w := by
  rw [d,at_size]

/-- The previously used Pascal count is the cardinality of actual
linear extensions on the transitive closure of the path. -/
theorem pascal (s : List Bool) : WordPascal.E s = (extensions s).card := by
  have he := (WordPascal.at_one (weak s)).symm.trans (WordRankCount.value (weak s))
  have heq : (weak s).map Prod.fst = s := by simp [weak,List.map_map,Function.comp_def]
  unfold E at he
  rw [heq] at he
  exact Nat.cast_injective (R:=ℂ) he

theorem negative {s : ℕ} (hs : 0 < s) (w : W) :
    (StrictLimit.D WordPascal.E (WordLimit.g s) (w.map Prod.fst) : ℂ) =
      (-1:ℂ)^w.length * (d w).eval (-(s : ℂ)) := by
  induction w with
  | nil => simp [StrictLimit.D,d]
  | cons e w ih =>
    obtain ⟨t,b⟩ := e
    rw [List.map_cons,List.length_cons]
    cases t
    · rw [StrictLimit.D,Int.cast_add,Int.cast_natCast,Nat.cast_mul,List.length_map,pascal,
        ih,d,eval_sub,eval_mul,eval_C,WordBinomial.negative hs,E]
      have hm : (-1:ℂ)^w.length * (-1:ℂ)^w.length = 1 := by
        rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
      rw [pow_succ]
      linear_combination (WordLimit.g s (w.length+1) : ℂ) *
        ((extensions (w.map Prod.fst)).card : ℂ) * (-hm)
    · rw [StrictLimit.D,Int.cast_neg,ih,d,pow_succ]
      ring

theorem comparison {s : ℕ} (hs : 0 < s) (w : W) :
    (WordLimit.scale s w.length : ℂ) * WordLimit.L s w =
      (-1:ℂ)^w.length * (d w).eval (-(s : ℂ)) :=
  (WordLimit.scaled hs WordPascal.E WordPascal.at_one w).trans (negative hs w)

end PathPeriods.WordDescentPoly
