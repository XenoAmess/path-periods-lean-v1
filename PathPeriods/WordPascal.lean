module

public import PathPeriods.WordValuation
public import PathPeriods.StrictLimit

@[expose] public section

namespace PathPeriods.WordPascal

open Polynomial Word StrictLimit

def binom (k a : ℕ) : ℤ := ((a+k).choose k : ℤ)

/-- At q=1 the recursion is independent of strictness. -/
def f : List Bool → ℕ → ℤ
  | [], _ => 1
  | true::v, a => f v (a+1)
  | false::v, a => binom (v.length+1) (a+1) * f v 0 - f v (a+1)

def E (v : List Bool) : ℕ := (f v 0).toNat

private theorem eval (w : W) (a : ℕ) :
    (P a w).eval 1 = (f (w.map Prod.fst) a : ℂ) := by
  induction w generalizing a with
  | nil => simp [P,f]
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    cases s <;> simp only [P, eval_mul, eval_X_pow, one_pow, one_mul, eval_sub,
      SingleGaussian.at_one, List.map_cons, f, List.length_map, binom, ih,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast]

private inductive Basis (m : ℕ) : (ℕ → ℤ) → Prop where
  | term {k : ℕ} (hk : k ≤ m) : Basis m (binom k)
  | add {g h : ℕ → ℤ} (hg : Basis m g) (hh : Basis m h) :
      Basis m (fun a => g a + h a)

private theorem binom_zero : binom 0 = fun _ => 1 := by
  funext a
  simp [binom]

private theorem at_zero (k : ℕ) : binom k 0 = 1 := by simp [binom]

private theorem pascal (k a : ℕ) :
    binom (k+1) (a+1) = binom k (a+1) + binom (k+1) a := by
  unfold binom
  rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.cast_add, show a+1+k = a+(k+1) by omega]

private theorem binom_one (k : ℕ) : binom k 1 = (k : ℤ) + 1 := by
  induction k with
  | zero => simp [binom]
  | succ k ih => rw [pascal k 0, at_zero, ih, Nat.cast_succ]

private theorem shift {k m : ℕ} (hk : k ≤ m) :
    Basis m (fun a => binom k (a+1)) := by
  induction k with
  | zero => simpa [binom_zero] using (Basis.term (m := m) (Nat.zero_le m))
  | succ k ih =>
    simp_rw [pascal k]
    exact .add (ih (by omega)) (.term hk)

private theorem difference {k l m : ℕ} (hk : k < l) (hl : l ≤ m) :
    Basis m (fun a => binom l (a+1) - binom k (a+1)) := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp_rw [pascal l, add_sub_right_comm]
    by_cases h : k = l
    · subst k
      simp only [sub_self, zero_add]
      exact .term hl
    · exact .add (ih (by omega) (by omega)) (.term hl)

private theorem extend {m : ℕ} {g : ℕ → ℤ} (h : Basis m g) :
    Basis (m+1) (fun a => g (a+1)) ∧
    Basis (m+1) (fun a => binom (m+1) (a+1) * g 0 - g (a+1)) := by
  induction h with
  | @term k hk =>
    simp only [at_zero, mul_one]
    exact ⟨shift (by omega), difference (by omega) le_rfl⟩
  | @add g f _ _ hg hf =>
    refine ⟨.add hg.1 hf.1, ?_⟩
    simp_rw [mul_add, add_sub_add_comm]
    exact .add hg.2 hf.2

private theorem basis (v : List Bool) : Basis v.length (f v) := by
  induction v with
  | nil =>
    have h : f [] = fun _ => 1 := by funext a; rfl
    simpa [h,binom_zero] using (Basis.term (m := 0) (Nat.zero_le 0))
  | cons e w ih =>
    cases e with
    | true => exact (extend ih).1
    | false => exact (extend ih).2

private theorem binom_mono {k l : ℕ} (hk : k ≤ l) (a : ℕ) :
    binom k a ≤ binom l a := by
  induction l, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    cases a with
    | zero => simp only [at_zero, le_refl]
    | succ a =>
      rw [pascal l a]
      exact le_trans ih (le_add_of_nonneg_right (by unfold binom; omega))

private theorem bound {m : ℕ} {g : ℕ → ℤ} (h : Basis m g) (a : ℕ) :
    g a ≤ binom m a * g 0 := by
  induction h with
  | @term k hk =>
    rw [at_zero, mul_one]
    exact binom_mono hk a
  | add _ _ h₁ h₂ =>
    rw [mul_add]
    exact add_le_add h₁ h₂

private theorem bounds {m : ℕ} {g : ℕ → ℤ} (h : Basis m g) :
    0 < g 0 ∧ g 0 ≤ g 1 ∧ g 1 + g 1 ≤ g 0 + g 2 := by
  induction h with
  | @term k hk =>
    rw [at_zero, binom_one]
    clear hk
    induction k with
    | zero => simp [binom]
    | succ k ih =>
      rw [pascal k 1, binom_one, show 1+1 = (2 : ℕ) by rfl]
      omega
  | add _ _ h₁ h₂ => dsimp only; omega

private theorem step_bound {m : ℕ} {g : ℕ → ℤ} (h : Basis m g) :
    g 2 ≤ ((m : ℤ)+1)*g 1 := by
  induction h with
  | @term k hk =>
    have h := bound (shift hk) 1
    rw [binom_one] at h
    exact h
  | add _ _ h₁ h₂ =>
    rw [mul_add]
    exact add_le_add h₁ h₂

private theorem cast_E (u : List Bool) : (E u : ℤ) = f u 0 :=
  Int.toNat_of_nonneg (bounds (basis u)).1.le

theorem at_one (w : W) : (P 0 w).eval 1 = (E (w.map Prod.fst) : ℂ) := by
  rw [eval, ← cast_E, Int.cast_natCast]

theorem pos (u : List Bool) : 0 < E u := by
  have hp := (bounds (basis u)).1
  have h := cast_E u
  omega

private theorem minus (u : List Bool) :
    f u 1 ≤ f (false::u) 1 - f (false::u) 0 := by
  have h := bound (basis u) 2
  rw [f, f, pascal u.length 1, add_mul, Nat.zero_add, show 1+1 = (2 : ℕ) by rfl]
  omega

private theorem grow (b : Bool) (u : List Bool) : E u ≤ E (b::u) := by
  have h := cast_E u
  have hg := cast_E (b::u)
  cases b with
  | true =>
    rw [f, Nat.zero_add] at hg
    have := (bounds (basis u)).2.1
    omega
  | false =>
    have hb := bound (basis u) 1
    rw [f, binom_one, Nat.cast_succ, add_mul, one_mul, Nat.zero_add] at hg
    rw [binom_one] at hb
    omega

theorem mixed (u : List Bool) : false ∈ u → true ∈ u → 2 ≤ E u := by
  induction u with
  | nil => simp
  | cons b v ih =>
    cases b with
    | true =>
      simp only [List.mem_cons, Bool.false_eq_true, false_or, true_or, forall_const]
      cases v with
      | nil => simp
      | cons s w =>
        cases s with
        | true =>
          intro h
          exact (ih h (by simp)).trans (grow _ _)
        | false =>
          intro _
          have hd := minus w
          have hp := (bounds (basis (false::w))).1
          have h := cast_E (true::false::w)
          have hh := bounds (basis w)
          rw [f, Nat.zero_add] at h
          omega
    | false =>
      simp only [List.mem_cons, Bool.true_eq_false, false_or, true_or, forall_const]
      cases v with
      | nil => simp
      | cons s w =>
        cases s with
        | false =>
          intro h
          exact (ih (by simp) h).trans (grow _ _)
        | true =>
          intro _
          have h := cast_E (false::true::w)
          rw [f, f, f, binom_one, List.length_cons, Nat.cast_succ, Nat.cast_succ,
            add_mul, one_mul, add_mul, one_mul, Nat.zero_add, show 1+1 = (2 : ℕ) by rfl] at h
          have hs := step_bound (basis w)
          have hp := bounds (basis w)
          omega

private theorem increment (u : List Bool) : (R E u : ℤ) + f u 0 ≤ f u 1 + 1 := by
  induction u with
  | nil => simp [R, f]
  | cons b v ih =>
    cases b with
    | true =>
      rw [R, f, f, Nat.zero_add, show 1+1 = (2 : ℕ) by rfl]
      have := bounds (basis v)
      omega
    | false =>
      rw [R, Nat.cast_add, cast_E]
      have := minus v
      omega

theorem insert_bound (u : List Bool) : R E u + E u - 1 ≤ E (true::u) := by
  have h := cast_E (true::u)
  rw [f, Nat.zero_add] at h
  have := increment u
  have := cast_E u
  omega

end PathPeriods.WordPascal
