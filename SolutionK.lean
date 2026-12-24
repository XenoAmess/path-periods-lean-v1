module

public import PathPeriods.WordDescentPoly

@[expose] public section
noncomputable section

namespace PathPeriods.WordDescentPoly

open Word WordDescent WordPermutation WordExtension WordBinomial Polynomial

theorem verifyK_eval_prefix (w : W) (a : ℕ) :
    (d w).eval ((a+w.length+1 : ℕ) : ℂ) = (P a w).eval 1 :=
  eval_prefix w a

theorem verifyK_at_size (w : W) : (d w).eval ((w.length+1 : ℕ) : ℂ) = (E w : ℂ) :=
  at_size w

theorem verifyK_large (w : W) {n : ℕ} (hn : w.length < n) :
    (d w).eval (n : ℂ) = ((perms n (positions w)).card : ℂ) :=
  large w hn

theorem verifyK_counts (w : W) {n : ℕ} (hn : 0 < n) (hs : ∀ i ∈ positions w, i < n) :
    (d w).eval (n : ℂ) = ((perms n (positions w)).card : ℂ) :=
  counts w hn hs

theorem verifyK_unique (w : W) (p : ℂ[X])
    (hp : ∀ n : ℕ, 0 < n → (∀ i ∈ positions w, i < n) →
      p.eval (n : ℂ) = ((perms n (positions w)).card : ℂ)) : p = d w :=
  unique w p hp

theorem verifyK_depends {u v : W} (h : positions u = positions v) : d u = d v :=
  depends h

theorem verifyK_recurrence (w : W) (b : Bool) :
    d ((false,b)::w) =
      basis (w.length+1) * C ((d w).eval ((w.length+1 : ℕ) : ℂ)) - d w :=
  recurrence w b

theorem verifyK_pascal (s : List Bool) : WordPascal.E s = (extensions s).card :=
  pascal s

theorem verifyK_negative {s : ℕ} (hs : 0 < s) (w : W) :
    (StrictLimit.D WordPascal.E (WordLimit.g s) (w.map Prod.fst) : ℂ) =
      (-1:ℂ)^w.length * (d w).eval (-(s : ℂ)) :=
  negative hs w

end PathPeriods.WordDescentPoly
