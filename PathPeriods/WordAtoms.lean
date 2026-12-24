module

public import PathPeriods.Word

@[expose] public section

noncomputable section

namespace PathPeriods.WordAtoms

open Word Polynomial SingleGaussian

/-- A summand stands for a monomial of exponent b + a s times G(a,k).
Multiplicity is represented by repetition in the list. -/
structure Term where
  b : ℕ
  s : ℕ
  k : ℕ

/-- Peel off n terms using the Pascal identity with factor X^j. -/
def row (b s k : ℕ) : ℕ → List Term
  | 0 => []
  | n+1 => ⟨b+s+(k+n+1),s,k+n+1⟩ :: row b s k n

/-- Peel off n terms using the Pascal identity with factor X^(a+1). -/
def rise (b s k : ℕ) : ℕ → List Term
  | 0 => []
  | n+1 => ⟨b+s,s,k+n+1⟩ :: rise b (s+1) k n

/-- Each old atom gives either k+1 or m-k new atoms. -/
def grow (m : ℕ) : Bool × Bool → Term → List Term
  | (true,c), t =>
    let h := t.s + c.toNat
    ⟨t.b+h,h,0⟩ :: row t.b h 0 t.k
  | (false,c), t =>
    let h := t.s + (!c).toNat
    rise t.b 0 (m-h) h ++ row t.b h t.k (m-h-t.k)

/-- A positive Gaussian expansion independent of the prefix length. -/
def terms : W → List Term
  | [] => [⟨0,0,0⟩]
  | e :: w => (terms w).flatMap (grow (w.length+1) e)

private def val (a : ℕ) (t : Term) : ℂ[X] := X^(t.b+a*t.s) * G a t.k

private def total (a : ℕ) (ts : List Term) : ℂ[X] := (ts.map (val a)).sum

private theorem total_cons (a : ℕ) (t : Term) (ts : List Term) :
    total a (t::ts) = val a t + total a ts := by
  simp [total]

private theorem total_append (a : ℕ) (ts us : List Term) :
    total a (ts ++ us) = total a ts + total a us := by
  simp [total]

private theorem other_pascal (a k : ℕ) :
    G (a+1) (k+1) = G (a+1) k + X^(k+1) * G a (k+1) := by
  rw [symmetry, pascal, symmetry k (a+1), symmetry (k+1) a]

private theorem row_sum (a b s k n : ℕ) :
    total a (row b s k n) + X^(b+(a+1)*s) * G (a+1) k =
      X^(b+(a+1)*s) * G (a+1) (k+n) := by
  induction n with
  | zero => simp [row, total]
  | succ n ih =>
    rw [row, total_cons, add_assoc, ih, Nat.add_succ k n, other_pascal, mul_add, add_comm]
    simp only [val]
    rw [← mul_assoc, ← pow_add, show b+s+(k+n+1)+a*s = b+(a+1)*s+(k+n+1) by ring]

private theorem rise_sum (a b s k n : ℕ) :
    total a (rise b s k n) + X^(b+(a+1)*(s+n)) * G (a+1) k =
      X^(b+(a+1)*s) * G (a+1) (k+n) := by
  induction n generalizing s with
  | zero => simp [rise, total]
  | succ n ih =>
    rw [rise, total_cons, add_assoc, show s+n.succ = s+1+n by omega, ih, Nat.add_succ k n,
      pascal, mul_add (X^(b+(a+1)*s) : ℂ[X])]
    simp only [val]
    rw [← mul_assoc, ← pow_add, show b+s+a*s = b+(a+1)*s by ring,
      show b+(a+1)*(s+1) = b+(a+1)*s+(a+1) by ring]

private theorem shift (a d : ℕ) (t : Term) :
    X^((a+1)*d) * val (a+1) t = X^(t.b+(a+1)*(t.s+d)) * G (a+1) t.k := by
  unfold val
  rw [← mul_assoc, ← pow_add, show (a+1)*d + (t.b+(a+1)*t.s) = t.b+(a+1)*(t.s+d) by ring]

private theorem plus (a m : ℕ) (c : Bool) (t : Term) :
    total a (grow m (true,c) t) = X^((a+1)*c.toNat) * val (a+1) t := by
  let h := t.s+c.toNat
  change total a (⟨t.b+h,h,0⟩ :: row t.b h 0 t.k) = _
  rw [total_cons, add_comm, shift]
  have hz : val a ⟨t.b+h,h,0⟩ = X^(t.b+(a+1)*h) * G (a+1) 0 := by
    simp only [val, G_zero_right, show t.b+h+a*h = t.b+(a+1)*h by ring]
  rw [hz, row_sum, Nat.zero_add]

private theorem minus (a m : ℕ) (c : Bool) (t : Term) (ht : t.s+t.k < m) :
    total a (grow m (false,c) t) =
      G (a+1) m * val 0 t - X^((a+1)*(!c).toNat) * val (a+1) t := by
  let h := t.s+(!c).toNat
  have hk : h+t.k ≤ m := by
    dsimp [h]
    cases c <;> simp <;> omega
  change total a (rise t.b 0 (m-h) h ++ row t.b h t.k (m-h-t.k)) = _
  rw [total_append, eq_sub_iff_add_eq, add_assoc, shift, row_sum,
    show t.k+(m-h-t.k) = m-h by omega]
  rw [show (t.b+(a+1)*(t.s+(!c).toNat)) = t.b+(a+1)*(0+h) by simp [h], rise_sum,
    show m-h+h = m by omega]
  simp [val, G_zero_left, mul_comm]

private theorem row_info (b s k n : ℕ) :
    (row b s k n).length = n ∧
      ∀ u ∈ row b s k n, u.b ≤ b+(s+k+n) ∧ u.s+u.k ≤ s+k+n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row, List.length_cons, ih.1]
    refine ⟨rfl, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · dsimp
      omega
    · have := ih.2 u hu
      omega

private theorem rise_info (b s k n : ℕ) :
    (rise b s k n).length = n ∧
      ∀ u ∈ rise b s k n, u.b ≤ b+(s+k+n) ∧ u.s+u.k ≤ s+k+n := by
  induction n generalizing s with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise, List.length_cons, (ih (s+1)).1]
    refine ⟨rfl, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · dsimp
      omega
    · have := (ih (s+1)).2 u hu
      omega

private theorem grow_info (m : ℕ) (e : Bool × Bool) (t : Term) (ht : t.s+t.k < m) :
    0 < (grow m e t).length ∧
      ∀ u ∈ grow m e t, u.b ≤ t.b+m ∧ u.s+u.k ≤ m := by
  obtain ⟨sign,c⟩ := e
  cases sign with
  | true =>
    let h := t.s+c.toNat
    have hk : h+t.k ≤ m := by
      dsimp [h]
      cases c <;> simp <;> omega
    change 0 < (⟨t.b+h,h,0⟩ :: row t.b h 0 t.k).length ∧
      ∀ u ∈ (⟨t.b+h,h,0⟩ :: row t.b h 0 t.k), _
    refine ⟨Nat.succ_pos _, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · dsimp
      omega
    · have := (row_info t.b h 0 t.k).2 u hu
      omega
  | false =>
    let h := t.s+(!c).toNat
    have hk : h+t.k ≤ m := by
      dsimp [h]
      cases c <;> simp <;> omega
    let us := rise t.b 0 (m-h) h ++ row t.b h t.k (m-h-t.k)
    change 0 < us.length ∧ ∀ u ∈ us, _
    constructor
    · rw [show us.length = h+(m-h-t.k) by
        unfold us
        rw [List.length_append, (row_info _ _ _ _).1, (rise_info _ _ _ _).1]]
      omega
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · have := (rise_info t.b 0 (m-h) h).2 u hu
        omega
      · have := (row_info t.b h t.k (m-h-t.k)).2 u hu
        omega

theorem bounds {w : W} {t : Term} (h : t ∈ terms w) :
    2*t.b ≤ w.length*(w.length+1) ∧ t.s+t.k ≤ w.length := by
  induction w generalizing t with
  | nil =>
    simp only [terms, List.mem_singleton] at h
    subst t
    simp
  | cons e w ih =>
    rw [terms] at h
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨hb, hk⟩ := ih hu
    obtain ⟨hb', hk'⟩ := (grow_info (w.length+1) e u (by omega)).2 t ht
    rw [List.length_cons]
    refine ⟨?_, hk'⟩
    rw [show (w.length+1)*(w.length+1+1) = w.length*(w.length+1)+2*(w.length+1) by ring]
    omega

private theorem longer (m : ℕ) (e : Bool × Bool) (ts : List Term)
    (h : ∀ t ∈ ts, t.s+t.k < m) :
    ts.length ≤ (ts.flatMap (grow m e)).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h₁ := (grow_info m e t (h t (by simp))).1
    have h₂ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem mono (e : Bool × Bool) (w : W) : (terms w).length ≤ (terms (e::w)).length := by
  rw [terms]
  exact longer _ _ _ (fun _ ht => Nat.lt_succ_of_le (bounds ht).2)

theorem pos (w : W) : 0 < (terms w).length := by
  induction w with
  | nil => simp [terms]
  | cons e w ih => exact lt_of_lt_of_le ih (mono e w)

private theorem plus_total (a m : ℕ) (c : Bool) (ts : List Term) :
    total a (ts.flatMap (grow m (true,c))) =
      X^((a+1)*c.toNat) * total (a+1) ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    rw [List.flatMap_cons, total_append, plus, ih, total_cons, mul_add]

private theorem minus_total (a m : ℕ) (c : Bool) (ts : List Term)
    (h : ∀ t ∈ ts, t.s+t.k < m) :
    total a (ts.flatMap (grow m (false,c))) =
      G (a+1) m * total 0 ts - X^((a+1)*(!c).toNat) * total (a+1) ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    rw [List.flatMap_cons, total_append, minus a m c t (h t (by simp)),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), total_cons, total_cons]
    ring

/-- Expanding the signed recursion yields only positive summands. -/
theorem expansion (a : ℕ) (w : W) :
    P a w = ((terms w).map (fun t => (X : ℂ[X])^(t.b + a*t.s) * G a t.k)).sum := by
  change P a w = total a (terms w)
  induction w generalizing a with
  | nil => simp [P, terms, total, val, G_zero_right]
  | cons e w ih =>
    obtain ⟨sign,c⟩ := e
    cases sign with
    | true => rw [P, terms, plus_total, ih]
    | false =>
      rw [P, terms, minus_total a _ c _ (fun _ ht => Nat.lt_succ_of_le (bounds ht).2),
        ih 0, ih (a+1)]

end PathPeriods.WordAtoms
