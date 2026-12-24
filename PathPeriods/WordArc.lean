module

public import PathPeriods.SingleChord
public import PathPeriods.Word

@[expose] public section
noncomputable section

namespace PathPeriods.WordArc

open Real Polynomial SingleGaussian

def z (d : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / d)
def spin (d : ℕ) (i : ℝ) : ℂ := Complex.exp (((i * π / d : ℝ) : ℂ) * Complex.I)
def proj (d : ℕ) (c : ℝ) (w : ℂ) := (spin d (-c) * w).re
def center (m : ℕ) := (m : ℝ) * (m-1:ℝ)/2

variable {d : ℕ}

theorem unit (d : ℕ) : ‖z d‖ = 1 := by
  simp [z, Complex.norm_exp]

theorem norm_spin (d : ℕ) (c : ℝ) : ‖spin d c‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem proj_add (d : ℕ) (c : ℝ) (w v : ℂ) :
    proj d c (w+v) = proj d c w + proj d c v := by
  simp only [proj, mul_add, Complex.add_re]

theorem proj_zero (d : ℕ) (c : ℝ) : proj d c 0 = 0 := by simp [proj]

theorem le_norm (d : ℕ) (c : ℝ) (w : ℂ) : proj d c w ≤ ‖w‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_spin, one_mul]

theorem spin_add (d : ℕ) (i j : ℝ) : spin d (i+j) = spin d i * spin d j := by
  rw [spin, spin, spin, ← Complex.exp_add]
  congr 1
  rw [add_mul,add_div,Complex.ofReal_add,add_mul]

theorem power (d j : ℕ) : z d ^ j = spin d (2*j) := by
  rw [z, spin, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem arg_pos {d : ℕ} {i : ℝ} (h : 2*|i| < d) : 0 < (spin d i).re := by
  rw [spin, Complex.exp_ofReal_mul_I_re]
  have hd : (0:ℝ) < d := by linarith [abs_nonneg i]
  apply cos_pos_of_mem_Ioo
  constructor
  · rw [lt_div_iff₀ hd]
    nlinarith [mul_lt_mul_of_pos_right h pi_pos, mul_le_mul_of_nonneg_right (neg_le_abs i) pi_pos.le]
  · rw [div_lt_iff₀ hd]
    nlinarith [mul_lt_mul_of_pos_right h pi_pos, mul_le_mul_of_nonneg_right (le_abs_self i) pi_pos.le]

private theorem arg_bound {d : ℕ} {i : ℝ} (hd : 0 < d) (h : 4*|i| ≤ d) :
    2/3 ≤ (spin d i).re := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [spin, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs]
  have hu : |i*π/d| ≤ π/4 := by
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos pi_pos,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le]
  refine le_trans ?_ (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hu)
  rw [cos_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem main_term {m j d : ℕ} (hd : 3*m^2 < d) (hj : 2*j + m ≤ m*m) :
    2/3 ≤ proj d (center m) (z d ^ j) := by
  have hd' : 3*(m:ℝ)^2 < d := by exact_mod_cast hd
  have hj' : 2*(j:ℝ) + m ≤ (m:ℝ)*m := by exact_mod_cast hj
  rw [proj, power, ← spin_add]
  apply arg_bound (by omega)
  unfold center
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<4)]
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j),(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem extra_term {m j d : ℕ} (hm : 2 ≤ m) (hd : 3*m^2 < d)
    (hj : 2*j + 3*m ≤ m*m+2) {r i : ℝ}
    (hr : 0 ≤ r) (hl : - (2 * (m:ℝ)) ≤ i) (hu : i ≤ 4*(m:ℝ)-2) :
    0 ≤ proj d (center m) ((r:ℂ) * spin d i * z d ^ j) := by
  have hd' : 3*(m:ℝ)^2 < d := by exact_mod_cast hd
  have hj' : 2*(j:ℝ) + 3*m ≤ (m:ℝ)*m+2 := by exact_mod_cast hj
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold proj
  rw [power, mul_assoc (r:ℂ), mul_left_comm _ (r:ℂ), ← spin_add, ← spin_add,
    Complex.re_ofReal_mul]
  refine mul_nonneg hr (arg_pos ?_).le
  unfold center
  rw [← lt_div_iff₀' (by norm_num : (0:ℝ)<2), abs_lt]
  constructor <;> nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

theorem narrow (d L a k j : ℕ) (hd : 2*L < d) (hj : j+a*k ≤ L) :
    0 < proj d L (z d ^ j * (G a k).eval (z d)) := by
  have term (i : ℕ) (hi : i ≤ L) : 0 < proj d L (z d ^ i) := by
    rw [proj,power,← spin_add]
    have h1 : (2:ℝ)*L < d := by exact_mod_cast hd
    have h2 : (i:ℝ) ≤ L := by exact_mod_cast hi
    apply arg_pos
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ)<2), abs_lt]
    constructor <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  induction a,k using G.induct generalizing j with
  | case1 k => simpa [G] using term j (by omega)
  | case2 a => simpa [G] using term j (by omega)
  | case3 a k ih₁ ih₂ =>
    rw [pascal, eval_add, eval_mul, eval_X_pow, mul_add, ← mul_assoc, ← pow_add, proj_add]
    exact add_pos (ih₁ _ (by nlinarith)) (ih₂ _ (by nlinarith))

end PathPeriods.WordArc
