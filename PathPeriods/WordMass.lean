module

public import PathPeriods.WordArc
public import PathPeriods.WordAtoms
public import PathPeriods.WordChord

@[expose] public section
noncomputable section

namespace PathPeriods.WordMass

open Word WordAtoms WordArc SingleGaussian Polynomial

def sizeW (w : W) : ℝ := (terms w).length
def piece (a d : ℕ) (t : Term) := z d ^ (t.b + a*t.s) * (G a t.k).eval (z d)

theorem positive (w : W) : 0 < sizeW w := Nat.cast_pos.mpr (WordAtoms.pos w)

theorem grow_le (e : Bool × Bool) (w : W) : sizeW w ≤ sizeW (e::w) :=
  Nat.cast_le.mpr (WordAtoms.mono e w)

theorem total (w : W) (a d : ℕ) :
    (P a w).eval (z d) = ((terms w).map (piece a d)).sum := by
  rw [expansion]
  induction terms w with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, eval_add, ih, eval_mul, eval_X_pow, piece]

theorem upper (w : W) (a d : ℕ) (hd : a+2*w.length < d) :
    ‖(P a w).eval (z d)‖ ≤ sizeW w * ‖(G a w.length).eval (z d)‖ := by
  rw [total, sizeW]
  have term (t : Term) (h : t ∈ terms w) :
      ‖piece a d t‖ ≤ ‖(G a w.length).eval (z d)‖ := by
    rw [piece, norm_mul, norm_pow, unit, one_pow, one_mul]
    exact WordChord.mono (Nat.le_trans (Nat.le_add_left _ _) (bounds h).2) hd
  generalize terms w = ts at *
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm (_ * _)]
    exact le_trans (norm_add_le _ _) (add_le_add (term t (by simp))
      (ih fun u hu => term u (List.mem_cons_of_mem _ hu)))

theorem short (w : W) (a d : ℕ) (ha : a < w.length) (hd : 3*w.length^2 < d) :
    (P a w).eval (z d) ≠ 0 := by
  let L := w.length * (w.length+1) / 2 + a*w.length
  have hL : 2*L < d := by
    have := Nat.mul_le_mul_right w.length ha
    unfold L
    nlinarith [Nat.mul_div_le (w.length * (w.length+1)) 2]
  have term (t : Term) (h : t ∈ terms w) : 0 < proj d L (piece a d t) := by
    apply narrow d L _ _ _ hL
    rw [add_assoc, ← Nat.left_distrib]
    exact Nat.add_le_add ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (by rw [mul_comm]; exact (bounds h).1)) (Nat.mul_le_mul_left _ (bounds h).2)
  rw [total]
  have hp := WordAtoms.pos w
  generalize terms w = ts at *
  suffices 0 < proj d L (ts.map (piece a d)).sum by
    exact fun h => by rw [h,proj_zero] at this; exact lt_irrefl _ this
  induction ts with
  | nil => simp at hp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, proj_add]
    apply add_pos_of_pos_of_nonneg (term _ (by simp))
    by_cases ht : ts = []
    · simp [ht,proj_zero]
    exact (ih (fun u hu => term u (List.mem_cons_of_mem _ hu))
      (List.length_pos_iff.mpr ht)).le

theorem main (v : W) (m d : ℕ) (hm : m = v.length+1) (hd : 3*m^2 < d) :
    2/3 * sizeW v ≤ proj d (center m) ((P 0 v).eval (z d)) := by
  have term (t : Term) (h : t ∈ terms v) :
      2/3 ≤ proj d (center m) (piece 0 d t) := by
    simp only [piece, G_zero_left, eval_one, zero_mul, Nat.add_zero, mul_one]
    exact main_term hd (by nlinarith [(bounds h).1])
  rw [total, sizeW]
  generalize terms v = ts at *
  induction ts with
  | nil => simp [proj_zero]
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,proj_add,List.length_cons,Nat.cast_succ,
      mul_add,mul_one,add_comm (_ * _)]
    exact add_le_add (term t (by simp)) (ih fun u hu => term u (List.mem_cons_of_mem _ hu))

theorem extra (u : W) (m d : ℕ) (hm : m = u.length+2) (hd : 3*m^2 < d)
    {r i : ℝ} (hr : 0 ≤ r) (hl : - (2 * (m:ℝ)) ≤ i) (hu : i ≤ 4*(m:ℝ)-2) :
    0 ≤ proj d (center m) ((r:ℂ) * spin d i * (P 0 u).eval (z d)) := by
  have term (t : Term) (h : t ∈ terms u) :
      0 ≤ proj d (center m) ((r:ℂ) * spin d i * piece 0 d t) := by
    simp only [piece, G_zero_left, eval_one, zero_mul, Nat.add_zero, mul_one]
    exact extra_term (by omega) hd (by nlinarith [(bounds h).1]) hr hl hu
  rw [total]
  generalize terms u = ts at *
  induction ts with
  | nil => simp [proj_zero]
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,mul_add,proj_add]
    exact add_nonneg (term t (by simp)) (ih fun y hy => term y (List.mem_cons_of_mem _ hy))

end PathPeriods.WordMass
