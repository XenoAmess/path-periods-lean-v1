module

public import PathPeriods.WordPermutation
public import PathPeriods.WordPascal

@[expose] public section
noncomputable section

namespace PathPeriods.WordBinomial

open Polynomial

def fall : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => (X-C (k : ℂ)) * fall k

def basis (k : ℕ) := fall k * C ((k.factorial : ℂ)⁻¹)

theorem natural {n k : ℕ} (hk : k ≤ n) :
    (basis k).eval (n : ℂ) = (n.choose k : ℂ) := by
  have hh : (fall k).eval (n : ℂ) = (n.descFactorial k : ℂ) := by
    induction k with
    | zero => simp [fall]
    | succ k ih =>
      rw [fall,eval_mul,eval_sub,eval_X,eval_C,ih (by omega),
        Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  rw [basis,eval_mul,eval_C,hh,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    mul_comm (k.factorial : ℂ),mul_inv_cancel_right₀ hf]

theorem negative {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (basis k).eval (-(s : ℂ)) = (-1:ℂ)^k * (WordLimit.g s k : ℂ) := by
  have hh : (fall k).eval (-(s : ℂ)) = (-1:ℂ)^k * (s.ascFactorial k : ℂ) := by
    induction k with
    | zero => simp [fall]
    | succ k ih =>
      rw [fall,eval_mul,eval_sub,eval_X,eval_C,ih,Nat.ascFactorial_succ,
        Nat.cast_mul,Nat.cast_add,pow_succ]
      ring
  have he : s.ascFactorial k = k.factorial * WordLimit.g s k := by
    obtain ⟨a,rfl⟩ : ∃ a, s = a+1 := ⟨s-1,by omega⟩
    rw [Nat.ascFactorial_eq_factorial_mul_choose,WordLimit.g,show a+1+k-1 = a+k by omega]
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  rw [basis,eval_mul,eval_C,hh,he,Nat.cast_mul,mul_comm (k.factorial : ℂ),
    ← mul_assoc,mul_inv_cancel_right₀ hf]

end PathPeriods.WordBinomial
