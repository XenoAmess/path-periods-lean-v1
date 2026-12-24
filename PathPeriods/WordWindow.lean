module

public import PathPeriods.Word

@[expose] public section

namespace PathPeriods.WordWindow

theorem sine_indices (m d i u : ℕ) (hm : 2 ≤ m) (hd : 3*m^2 < d)
    (him : i ≤ m) (hu : 2*u ≤ d) :
    (3*m ≤ u → m+i ≤ u+1-i ∧ u+1-i ≤ d-(m+i)) ∧
    (m < u → m+i ≤ u+i-1 ∧ u+i-1 ≤ d-(m+i)) := by
  have : 6*m ≤ d := by nlinarith
  omega

theorem width (m a d s : ℕ) (hm : 2 ≤ m) (ha : 6*m^2 ≤ a)
    (hs : s ≤ m) (he : a+m+1+s = 2*d) :
    m*(m+1)+2*m*s < d := by
  have h1 : (4*m-1)*s+s = 4*m*s := by
    rw [← Nat.succ_mul, show (4*m-1).succ = 4*m by omega]
  have h2 : (4*m-1)*m+m = 4*m*m := by
    rw [← Nat.succ_mul, show (4*m-1).succ = 4*m by omega]
  nlinarith [Nat.mul_le_mul_left (4*m-1) hs]

def Safe (m n b : ℕ) : Prop :=
  3*m^2 < b ∧
    ((m < n%b ∧ n%b+m < b) ∨
     (n%b ≤ m ∧ 2*(m*(m+1)) < b) ∨
     (∃ s, 0 < s ∧ s ≤ m ∧ n+s = 2*b ∧ m*(m+1)+2*m*s < b))

theorem upper (a m d : ℕ) (hm : 2 ≤ m) (ha : 6*m^2 ≤ a)
    (hd : a < 2*d) (he : d ≤ a) : Safe m (a+m+1) d := by
  have h2 : 2*m ≤ m^2 := by nlinarith
  have h3 : 2*(m*(m+1)) < d := by nlinarith
  refine ⟨by omega, ?_⟩
  by_cases h : 2*d ≤ a+m+1
  · right
    left
    have hr : (a+m+1)%d = a+m+1-2*d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    omega
  · have hr : (a+m+1)%d = a+m+1-d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hs : 2*d ≤ a+m+1+m
    · right
      right
      refine ⟨2*d-(a+m+1), by omega, by omega, by omega, ?_⟩
      exact width m a d _ hm ha (by omega) (by omega)
    · left
      omega

theorem lower (a m d : ℕ) (hm : 2 ≤ m) (ha : 6*m^2 ≤ a)
    (hd : 2*d ≤ a) (hp : 0 < d) :
    ∃ b, d ∣ b ∧ b ≤ a ∧ 2*a < 3*b ∧
      3*m^2 < b ∧ m < (a+m+1)%b ∧ (a+m+1)%b + m < b := by
  let b := d * (a/d)
  have hk : 2 ≤ a/d := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hb : 2*d ≤ b := by
    simpa [b, Nat.mul_comm] using Nat.mul_le_mul_left d hk
  have hl := Nat.mod_lt a hp
  have h1 : a%d+b = a := Nat.mod_add_div a d
  have h2 : 2*m ≤ m^2 := by nlinarith
  refine ⟨b, dvd_mul_right _ _, by omega, by omega, by omega, ?_⟩
  rw [Nat.mod_eq_sub_mod (show b ≤ a+m+1 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem retain {a m d T : ℕ} (hm : 2 ≤ m) (ha : 6*m^2 ≤ a)
    (hd : d ≤ a) (hp : 0 < d)
    (far : ∀ b, b ≤ a → 3*m^2 < b → m < (a+m+1)%b → (a+m+1)%b+m < b → b ∣ T)
    (near : Safe m (a+m+1) d → d ∣ T) : d ∣ T := by
  by_cases h : a < 2*d
  · exact near (upper a m d hm ha h hd)
  obtain ⟨b,hb,hba,_,hb3,hl,hr⟩ := lower a m d hm ha (by omega) hp
  exact dvd_trans hb (far b hba hb3 hl hr)

end PathPeriods.WordWindow
