module

public import PathPeriods.SearchRegion

@[expose] public section
noncomputable section

namespace PathPeriods.Packed
variable {α : Type}

def pack (w : ℕ) : List α → (α → ℕ) → ℕ
  | [],_ => 0
  | x::l,f => f x + 2^w * pack w l f

variable {w : ℕ} {l : List α} {f g : α → ℕ}

theorem congr (h : ∀ x ∈ l, f x = g x) : pack w l f = pack w l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [pack,pack,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem join (u v : List α) :
    pack w (u++v) f = pack w u f + (pack w v f <<< (w*u.length)) := by
  rw [Nat.shiftLeft_eq]
  induction u with
  | nil => simp [pack]
  | cons x u ih =>
    rw [List.cons_append,pack,pack,ih,List.length_cons,Nat.mul_succ,pow_add]
    ring

theorem mapping {β : Type} (h : α → β) (u : List α) (k : β → ℕ) :
    pack w (u.map h) k = pack w u (fun x => k (h x)) := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.map_cons,pack,pack,ih]

theorem scale (k : ℕ) : k * pack w l f = pack w l (fun x => k * f x) := by
  induction l with
  | nil => simp [pack]
  | cons x l ih => rw [pack,pack,← ih]; ring

theorem plus : pack w l f + pack w l g = pack w l (fun x => f x + g x) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [pack,pack,pack,← ih]; ring

theorem minus (h : ∀ x ∈ l, g x ≤ f x) :
    pack w l f - pack w l g = pack w l (fun x => f x - g x) := by
  have : pack w l (fun x => f x - g x) + pack w l g = pack w l f := by
    rw [plus]
    exact congr (fun x hx => Nat.sub_add_cancel (h x hx))
  omega

theorem bit (h : ∀ x ∈ l, f x < 2^w) {i : ℕ} (hi : i < l.length) (t : ℕ) (ht : t < w) :
    (pack w l f).testBit (w*i+t) = (f (l[i])).testBit t := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [pack]
    cases i with
    | zero =>
      simp only [mul_zero,zero_add,List.getElem_cons_zero]
      have he := Nat.testBit_mod_two_pow (f x+2^w*pack w l f) w t
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h x (by simp))] at he
      simpa [ht] using he.symm
    | succ i =>
      rw [Nat.mul_succ,add_comm (w*i),add_assoc,add_comm w,Nat.testBit_add,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (h x (by simp)),zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hi)

theorem band (hf : ∀ x ∈ l, f x < 2^w) (hg : ∀ x ∈ l, g x < 2^w) :
    pack w l f &&& pack w l g = pack w l (fun x => f x &&& g x) := by
  induction l with
  | nil => simp [pack]
  | cons x l ih =>
    have a := hf x (by simp)
    have b := hg x (by simp)
    have c := lt_of_le_of_lt (Nat.and_le_left (m:=g x)) a
    have he := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (fun y hy => hg y (List.mem_cons_of_mem _ hy))
    rw [pack,pack,pack,← he]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j < w
    · have low (x u : ℕ) (e : x < 2^w) : (x + 2^w*u).testBit j = x.testBit j := by
        have hh := Nat.testBit_mod_two_pow (x+2^w*u) w j
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e] at hh
        simpa [h] using hh.symm
      rw [Nat.testBit_and,low _ _ a,low _ _ b,low _ _ c,Nat.testBit_and]
    · obtain ⟨i,rfl⟩ : ∃ i, j=i+w := ⟨j-w,by omega⟩
      have high (x u : ℕ) (e : x < 2^w) : (x + 2^w*u).testBit (i+w) = u.testBit i := by
        rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt e,zero_add]
      rw [Nat.testBit_and,high _ _ a,high _ _ b,high _ _ c,Nat.testBit_and]

theorem low_mod {v d s : ℕ} (h : d ∣ v) :
    ((s/d+1)*v)%s ≤ v := by
  obtain ⟨u,rfl⟩ := h
  by_cases hd : d=0
  · simp [hd]
  have e := Nat.div_add_mod s d
  have hl := Nat.mod_lt s (Nat.pos_of_ne_zero hd)
  have hh : (s/d+1)*(d*u) = (d-s%d)*u + s*u := by
    have aux : (s/d+1)*d = d-s%d + s := by rw [add_mul,mul_comm (s/d),one_mul]; omega
    rw [← mul_assoc,aux,add_mul]
  rw [hh,Nat.add_mul_mod_self_left]
  exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

def width (b t : ℕ) := b+t+2

def alarm (l : List α) (b t m : ℕ) (f : α → ℕ) :=
  let r := width b t
  let v := (2^t/m+1)*pack r l f
  (v &&& pack r l (fun _ => 2^t-1)) + pack r l (fun _ => 2^t-2^b)

theorem no_carry {b t m : ℕ} (ht : b ≤ t) (hf : ∀ x ∈ l, f x < 2^b)
    {i : ℕ} (hi : i < l.length) (hd : m ∣ f l[i]) :
    (alarm l b t m f).testBit (width b t*i+t) = false := by
  have h : t < width b t := by unfold width; omega
  have hs := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have bound (x) (hx : x ∈ l) : (2^t/m+1)*f x < 2^(width b t) := by
    apply Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.succ_le_succ (Nat.div_le_self _ _)) (hf x hx).le)
    have he : 2^(width b t) = (2^t*4)*2^b := by
      rw [show width b t=t+2+b by unfold width;omega,pow_add,pow_add];ring
    rw [he]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    have := Nat.one_le_two_pow (n:=t)
    omega
  have hlim (x : α) (_ : x ∈ l) : 2^t-1 < 2^(width b t) := (Nat.sub_le _ _).trans_lt hs
  unfold alarm
  dsimp only
  rw [scale,band bound hlim,plus]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  rw [bit _ hi t h]
  · apply Nat.testBit_lt_two_pow
    have := low_mod (s:=2^t) hd
    have hl := hf _ (List.getElem_mem hi)
    omega
  · intro x _
    have h1 := Nat.mod_lt ((2^t/m+1)*f x) (show 0 < 2^t by positivity)
    have h2 : 2^(t+1) ≤ 2^(width b t) := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ,mul_two] at h2
    exact (Nat.add_lt_add_of_lt_of_le h1 (Nat.sub_le ..)).trans_le h2

end PathPeriods.Packed
