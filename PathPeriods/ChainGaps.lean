module

public import PathPeriods.WeightedBox

@[expose] public section
noncomputable section

namespace PathPeriods.ChainGaps

variable {n : ℕ}

def after (u : Fin n → ℕ) (z : ℕ) (i : Fin n) :=
  if h : i.val+1 < n then u ⟨i.val+1,h⟩ else z

def good (u : Fin n → ℕ) (z : ℕ) (b : Fin n → ℕ) :=
  ∀ i, after u z i + b i ≤ u i

def build (c : Fin n → ℕ) (z : ℕ) (b : Fin n → ℕ) (i : Fin n) :=
  z + ∑ j : Fin n, if i ≤ j then c j + b j else 0

def extract (u : Fin n → ℕ) (z : ℕ) (b : Fin n → ℕ) (i : Fin n) :=
  u i - (after u z i + b i)

theorem step (c b : Fin n → ℕ) (z : ℕ) (i : Fin n) :
    build c z b i = after (build c z b) z i + b i + c i := by
  have hh : after (build c z b) z i = z + ∑ j : Fin n, if i < j then c j + b j else 0 := by
    unfold after
    split
    · rfl
    · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega : ¬ i < j)),Nat.add_zero]
  have hd (j : Fin n) : (if i ≤ j then c j + b j else 0) =
      (if i < j then c j + b j else 0) + (if i=j then c j + b j else 0) := by
    split_ifs <;> omega
  rw [hh,build]
  simp_rw [hd]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  omega

theorem feasible (c b : Fin n → ℕ) (z : ℕ) : good (build c z b) z b :=
  fun i => by rw [step c b z i]; omega

theorem left (c b : Fin n → ℕ) (z : ℕ) : extract (build c z b) z b = c := by
  funext i
  rw [extract,step c b z i]
  omega

theorem right {u b : Fin n → ℕ} {z : ℕ} (h : good u z b) :
    build (extract u z b) z b = u := by
  cases n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m =>
    funext i
    induction i using Fin.reverseInduction with
    | last =>
      rw [step,extract]
      have ht := h (Fin.last m)
      simp [after] at ht ⊢
      omega
    | cast i ih =>
      rw [step,extract]
      have ht := h i.castSucc
      have he (x : Fin (m+1) → ℕ) : after x z i.castSucc = x i.succ := by
        rw [after,dite_eq_left (by simp)]
        rfl
      rw [he] at ht
      rw [he,he,ih]
      omega

theorem total (c b : Fin n → ℕ) (z : ℕ) :
    (∑ i, build c z b i) = n*z + ∑ j, (j.val+1)*(c j + b j) := by
  simp only [build,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  have hh : Finset.univ.filter (fun i => i ≤ j) = Finset.Iic j := by ext; simp
  rw [hh,Finset.sum_const,Fin.card_Iic,smul_eq_mul]

theorem left_chain (u : Fin n → ℕ) (z : ℕ) :
    good u z 0 ↔ Antitone u ∧ ∀ i, z ≤ u i := by
  cases n with
  | zero =>
    constructor
    · exact fun _ => ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · exact fun _ i => Fin.elim0 i
  | succ m =>
    have he (i : Fin m) : after u z i.castSucc = u i.succ := by
      rw [after,dite_eq_left (by simp)]; rfl
    have hl : after u z (Fin.last m) = z := by simp [after]
    constructor
    · intro h
      have ha : Antitone u := by
        apply Fin.antitone_iff_succ_le.mpr
        intro i
        simpa only [he,Pi.zero_apply,Nat.add_zero] using h i.castSucc
      have hz : z ≤ u (Fin.last m) := by simpa only [hl,Pi.zero_apply,Nat.add_zero] using h (Fin.last m)
      exact ⟨ha,fun i => hz.trans (ha (Fin.le_last i))⟩
    · rintro ⟨ha,hz⟩ i
      cases i using Fin.lastCases with
      | last => simpa only [hl,Pi.zero_apply,Nat.add_zero] using hz (Fin.last m)
      | cast i => simpa only [he,Pi.zero_apply,Nat.add_zero] using ha (Fin.castSucc_le_succ i)

end PathPeriods.ChainGaps
