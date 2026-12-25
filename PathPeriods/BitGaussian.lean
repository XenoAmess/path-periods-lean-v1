module

public import PathPeriods.BitGrid
public import PathPeriods.ThreeNumerator

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open Polynomial ThreeNumerator

theorem gaussian_size (u v j : ℕ) : ((GZ u v).coeff j).natAbs ≤ 2^(u+v) := by
  induction u generalizing v j with
  | zero => simp [GZ,coeff_one]; split <;> simp [Nat.one_le_two_pow]
  | succ u ih =>
    induction v generalizing j with
    | zero => simp [GZ,coeff_one]; split <;> simp [Nat.one_le_two_pow]
    | succ v hv =>
      rw [GZ,coeff_add,coeff_X_pow_mul']
      apply (Int.natAbs_add_le ..).trans
      rw [← Nat.add_assoc, pow_succ, mul_two]
      apply Nat.add_le_add
      · simpa only [Nat.succ_add, Nat.add_succ] using ih (v+1) j
      · split
        · exact hv _
        · simp

def gauss (t i j : ℕ) : ℤ :=
  if i ≤ t then (GZ i (t-i)).coeff j else 0

private theorem step {r w : F.X → ℕ} (z : Cell F r w) :
    let T : Table F := fun _ => gauss
    (if z.t < z.i then (0:ℤ)
    else if z.i = 0 ∨ z.i = z.t then (if z.j = 0 then 1 else 0)
    else prev T z (z.i-1) z.j + (if z.i ≤ z.j then prev T z z.i (z.j-z.i) else 0)) =
    gauss z.t z.i z.j := by
  rcases z with ⟨x,t,i,j,ht,hi,hj⟩
  simp only [gauss,prev]
  by_cases e : t < i
  · simp [e,not_le.mpr e]
  rw [ite_eq_right e, ite_eq_left (not_lt.mp e)]
  by_cases a : i = 0 ∨ i = t
  · rw [ite_eq_left a]
    rcases a with rfl|rfl
    · simp [GZ,coeff_one]
    · cases i <;> simp [GZ,coeff_one]
  rw [ite_eq_right a]
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  obtain ⟨v,he⟩ : ∃ v, t-(k+1) = v+1 := ⟨t-(k+1)-1,by omega⟩
  rw [he,GZ,coeff_add,coeff_X_pow_mul']
  simp only [ite_eq_left (show 0 < t ∧ k < w x ∧ j < w x by omega),
    ite_eq_left (show 0 < t ∧ k+1 < w x ∧ j-(k+1) < w x by omega),
    ite_eq_left (show k ≤ t-1 by omega), ite_eq_left (show k+1 ≤ t-1 by omega),
    show t-1-k = v+1 by omega,show t-1-(k+1) = v by omega,Nat.add_sub_cancel]

theorem Fast.gaussian {u v j : F.X → ℕ} (a : Fast F u) (b : Fast F v)
    (c : Fast F j) (au : Small F u) (bv : Small F v) (cj : Small F j) :
    Fast F (fun x => (GZ (u x) (v x)).coeff (j x)) := by
  let r := fun x => u x + v x + 1
  let w := fun x => u x + v x + j x + 1
  let T : Table F := fun _ => gauss
  have br : Small F r := (au.add bv).add (.lit _ 1)
  have bw : Small F w := ((au.add bv).add cj).add (.lit _ 1)
  have fit : Fits F r w T := by
    obtain ⟨p,hp,h⟩ := br.time w T
    refine ⟨_,hp,fun z => ?_⟩
    simp only [T,gauss]
    split
    · rename_i he
      apply (gaussian_size ..).trans
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_sub_of_le he]
      exact h _
    · simp
  have body : Fast (layer F r w T) (fun z => T z.x z.t z.i z.j) := by
    have t := Fast.time br w T
    have i := Fast.row bw r T
    have k := Fast.col bw r T
    have l := Fast.lit (layer F r w T)
    have zero := (l 0).cast
    have one := (l 1).cast
    exact ((t.lt i).ite zero (((i.eq (l 0)).or (i.eq t)).ite
      ((k.eq (l 0)).ite one zero) ((fit.back (i.sub (l 1)) k).addZ
      ((i.le k).ite (fit.back i (k.sub i)) zero)))).castEq (fun z => step z)
  refine (fit.grid ((a.add b).add (.lit _ 1)) (((a.add b).add c).add (.lit _ 1)) a c br bw
    (by unfold w; intros; omega) (by unfold w; intros; omega) (by unfold r; intros; omega)
    body).castEq ?_
  intro x
  simp [T,r,gauss]

end PathPeriods.BitModel
