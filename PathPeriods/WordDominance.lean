module

public import PathPeriods.WordPhase
public import PathPeriods.WordMass

@[expose] public section
noncomputable section

namespace PathPeriods.WordDominance

open Word WordArc WordMass SingleGaussian Polynomial

/-- An extra leading term in the same half-plane can only help. -/
private theorem impossible {u v : W} {m d : ℕ} (hm : m = v.length+1)
    (hd : 3*m^2 < d) (hl : sizeW u ≤ sizeW v) (a : ℕ) (ha : a+2*u.length < d)
    {g y c : ℂ} (hg : g ≠ 0)
    (hb : 3 * ‖(G a u.length).eval (z d)‖ < 2 * ‖g‖)
    (hy : 0 ≤ proj d (center m) y) (hc : ‖c‖ = 1)
    (he : (P 0 v).eval (z d) + y = c * (P a u).eval (z d) / g) : False := by
  have h : 2/3 * sizeW u ≤ proj d (center m) ((P 0 v).eval (z d) + y) := by
    rw [proj_add]
    exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2/3)).trans
      ((WordMass.main v m d hm hd).trans (le_add_of_nonneg_right hy))
  rw [he] at h
  have h' := h.trans (le_norm _ _ _)
  rw [norm_div, norm_mul, hc, one_mul, le_div_iff₀ (norm_pos_iff.mpr hg)] at h'
  have h'' := h'.trans (upper u a d ha)
  linarith only [h'', mul_lt_mul_of_pos_left hb (positive u)]

private theorem top {m N d : ℕ} (hm : 2 ≤ m) (hd : 3*m^2 < d)
    (hl : d < N+3*m) (hu : N+2*m < d)
    (v : W) (hv : m = v.length+1) (b : Bool)
    (he : (G N m).eval (z d) * (P 0 v).eval (z d) =
      z d^(N*b.toNat) * (P N v).eval (z d)) : False := by
  have h6 : 6*m ≤ d := by nlinarith
  have hN : 2*m ≤ N := by omega
  have hg : (G N m).eval (z d) ≠ 0 := WordChord.nz (by omega)
  have hb : 3 * ‖(G (N+1) (m-2)).eval (z d)‖ < 2 * ‖(G N m).eval (z d)‖ :=
    WordChord.neg_bound hm hd hN hu
  cases v with
  | nil => simp only [List.length_nil] at hv; omega
  | cons e u =>
    obtain ⟨s,eps⟩ := e
    rw [List.length_cons] at hv
    rw [show m-2 = u.length by omega] at hb
    have hA : N+1+2*u.length < d := by omega
    cases s with
    | true =>
      conv_rhs at he => rw [P,eval_mul,eval_X_pow]
      apply impossible hv hd (grow_le (true,eps) u) (N+1) hA hg hb
        (y:=0) (by rw [proj_zero]) (c:=z d^(N*b.toNat)*z d^((N+1)*eps.toNat))
        (by simp only [norm_mul,norm_pow,unit,one_pow,one_mul])
      rw [add_zero, eq_div_iff hg, mul_comm, he, mul_assoc]
    | false =>
      obtain ⟨r,i,hr,hi,hi',hphase⟩ := WordPhase.phase hm hd hl hu hg b
      let y := (- (z d ^ (N*b.toNat)) * (G (N+1) (m-1)).eval (z d) /
        (G N m).eval (z d)) * (P 0 u).eval (z d)
      have hy : 0 ≤ proj d (center m) y := by
        change - (z d ^ (N*b.toNat)) * (G (N+1) (m-1)).eval (z d) /
          (G N m).eval (z d) = (r:ℂ)*spin d i at hphase
        unfold y
        rw [hphase]
        exact extra u m d hv hd hr hi hi'
      apply impossible hv hd (grow_le (false,eps) u) (N+1) hA hg hb hy
        (c:= -(z d^(N*b.toNat)*z d^((N+1)*(!eps).toNat)))
        (by simp only [norm_neg,norm_mul,norm_pow,unit,one_pow,one_mul])
      conv_rhs at he => rw [P, eval_sub,eval_mul,eval_mul,eval_X_pow]
      rw [eq_div_iff hg, add_mul, mul_comm _ ((G N m).eval _), he]
      unfold y
      rw [show m-1 = u.length+1 by omega, mul_right_comm (_ / _) _ ((G N m).eval _),
        div_mul_cancel₀ _ hg]
      ring

theorem nonzero (b : Bool) (v : W) (a d m : ℕ) (hm : 2 ≤ m)
    (hv : m = v.length+1) (hd : 3*m^2 < d) (hu : a+1+2*m < d) :
    (P a ((false,b)::v)).eval (z d) ≠ 0 := by
  by_cases h : a < m
  · exact short _ _ d (by rw [List.length_cons,← hv]; exact h)
      (by rw [List.length_cons,← hv];exact hd)
  intro he
  rw [P, eval_sub, eval_mul, eval_mul, eval_X_pow, sub_eq_zero, ← hv] at he
  by_cases hm' : a+1+3*m ≤ d
  · have hg : (G (a+1) m).eval (z d) ≠ 0 := WordChord.nz (by omega)
    have hb : 3 * ‖(G (a+1) (m-1)).eval (z d)‖ < 2 * ‖(G (a+1) m).eval (z d)‖ :=
      WordChord.bound hm hd (by omega) hm'
    rw [show m-1 = v.length by omega] at hb
    apply impossible hv hd (le_refl (sizeW v)) (a+1) (by omega) hg hb
      (y:=0) (by rw [proj_zero]) (c:=z d^((a+1)*(!b).toNat))
      (by rw [norm_pow,unit,one_pow])
    rw [add_zero, eq_div_iff hg, mul_comm, he]
  exact top hm hd (lt_of_not_ge hm') hu v hv (!b) he

end PathPeriods.WordDominance
