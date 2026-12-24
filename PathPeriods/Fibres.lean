module

public import Std

@[expose] public section

/-!
Three-run paths. A positive edge (true) points to the right in the poset,
so antitone labels weakly decrease across that edge. All lengths may be zero.
-/

namespace PathPeriods.Fibres

def Fits : List Bool → List Nat → Prop
  | [], [_] => True
  | s :: signs, x :: y :: ys =>
      (if s then y ≤ x else x ≤ y) ∧ Fits signs (y :: ys)
  | _, _ => False

def word (a b c : Nat) : List Bool :=
  List.replicate a true ++ (List.replicate b false ++ List.replicate c true)

theorem fits_length {ss : List Bool} {xs : List Nat} (h : Fits ss xs) :
    xs.length = ss.length + 1 := by
  induction ss generalizing xs with
  | nil =>
    match xs with
    | [] | _ :: _ :: _ => contradiction
    | [_] => rfl
  | cons s ss ih =>
    match xs with
    | [] | [_] => contradiction
    | x :: y :: ys =>
      have ht := ih (xs := y :: ys) h.2
      exact congrArg Nat.succ ht

/-- The last block is a partition of length c with zero parts permitted. -/
def Box (H c : Nat) (ys : List Nat) : Prop :=
  Fits (List.replicate c true) (H :: ys)

theorem box_length {H c : Nat} {ys : List Nat} (h : Box H c ys) :
    ys.length = c := by
  simpa using fits_length h

theorem box_succ {H c y : Nat} {ys : List Nat} :
    Box H (c+1) (y :: ys) ↔ y ≤ H ∧ Box y c ys := by
  simp [Box, List.replicate_succ, Fits]

/-- Start at t and add the middle increments, then append the last block. -/
def rise (t : Nat) : List Nat → List Nat → List Nat
  | [], ys => t :: ys
  | d :: ds, ys => t :: rise (t + d) ds ys

/-- Attach the descending initial block via the successive drops. -/
def row (t : Nat) : List Nat → List Nat → List Nat → List Nat
  | [], es, ys => rise t es ys
  | d :: ds, es, ys => (t + (d :: ds).sum) :: row t ds es ys

theorem rise_head (t : Nat) (es ys : List Nat) :
    ∃ zs, rise t es ys = t :: zs := by
  cases es <;> simp [rise]

theorem row_head (t : Nat) (ds es ys : List Nat) :
    ∃ zs, row t ds es ys = (t + ds.sum) :: zs := by
  cases ds with
  | nil => simpa [row] using rise_head t es ys
  | cons d ds => exact ⟨_, rfl⟩

theorem rise_fits {c t : Nat} {es ys : List Nat} (h : Box (t + es.sum) c ys) :
    Fits (List.replicate es.length false ++ List.replicate c true) (rise t es ys) := by
  induction es generalizing t with
  | nil => simpa [Box, rise] using h
  | cons e es ih =>
    have ht : Box (t + e + es.sum) c ys := by simpa [Nat.add_assoc] using h
    have hf := ih ht
    obtain ⟨zs, hz⟩ := rise_head (t + e) es ys
    rw [hz] at hf
    simp only [List.length_cons, List.replicate_succ, List.cons_append, rise, hz, Fits]
    exact ⟨Nat.le_add_right t e, hf⟩

theorem row_fits {c t : Nat} {ds es ys : List Nat} (h : Box (t + es.sum) c ys) :
    Fits (word ds.length es.length c) (row t ds es ys) := by
  induction ds with
  | nil => simpa [word, row] using rise_fits h
  | cons d ds ih =>
    obtain ⟨zs, hz⟩ := row_head t ds es ys
    rw [hz] at ih
    simp only [word, List.length_cons, List.replicate_succ, List.cons_append, row, hz, Fits]
    refine ⟨?_, ih⟩
    simp [List.sum_cons]
    <;> omega

theorem rise_exists {b c t : Nat} {xs : List Nat}
    (h : Fits (List.replicate b false ++ List.replicate c true) (t :: xs)) :
    ∃ es ys, es.length = b ∧ Box (t + es.sum) c ys ∧ rise t es ys = t :: xs := by
  induction b generalizing t xs with
  | zero => exact ⟨[], xs, rfl, by simpa [Box] using h, rfl⟩
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append] at h
    match xs with
    | [] => contradiction
    | y :: ys =>
      have hty : t ≤ y := h.1
      obtain ⟨es, zs, hl, hb, he⟩ := ih (t := y) (xs := ys) h.2
      refine ⟨(y-t) :: es, zs, by simp [hl], ?_, ?_⟩
      · simpa only [List.sum_cons, ← Nat.add_assoc, Nat.add_sub_of_le hty] using hb
      · rw [rise, Nat.add_sub_of_le hty, he]

theorem row_exists {a b c : Nat} {xs : List Nat} (h : Fits (word a b c) xs) :
    ∃ t ds es ys, ds.length = a ∧ es.length = b ∧
      Box (t + es.sum) c ys ∧ row t ds es ys = xs := by
  induction a generalizing xs with
  | zero =>
    match xs with
    | [] =>
      have hlen := fits_length h
      simp at hlen
    | t :: xs =>
      obtain ⟨es, ys, hl, hb, he⟩ := rise_exists (b := b) (c := c) (t := t) (xs := xs)
        (by simpa [word] using h)
      exact ⟨t, [], es, ys, rfl, hl, hb, he⟩
  | succ a ih =>
    rw [word, List.replicate_succ, List.cons_append] at h
    match xs with
    | [] | [_] => contradiction
    | x :: y :: ys =>
      have hyx : y ≤ x := h.1
      obtain ⟨t, ds, es, zs, hl, hr, hb, he⟩ := ih (xs := y :: ys) h.2
      obtain ⟨us, hu⟩ := row_head t ds es zs
      have hy := (List.cons.inj (hu.symm.trans he)).1
      refine ⟨t, (x-y) :: ds, es, zs, by simp [hl], hr, hb, ?_⟩
      rw [row, he, List.sum_cons]
      congr 1
      omega

theorem rise_injective {es fs ys zs : List Nat} {t u : Nat} (hlen : es.length = fs.length)
    (he : rise t es ys = rise u fs zs) :
    t = u ∧ es = fs ∧ ys = zs := by
  induction es generalizing fs t u with
  | nil =>
    cases fs with
    | nil => simpa [rise] using he
    | cons f fs => simp at hlen
  | cons e es ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      obtain ⟨htu, htail⟩ := List.cons.inj he
      obtain ⟨hnext, hrest, hyz⟩ := ih (fs := fs) (t := t + e) (u := u + f)
        (Nat.succ.inj hlen) htail
      have hef : e = f := by omega
      exact ⟨htu, by rw [hef, hrest], hyz⟩

theorem row_injective {ds ds' es es' ys ys' : List Nat} {t u : Nat}
    (hl : ds.length = ds'.length) (hr : es.length = es'.length)
    (he : row t ds es ys = row u ds' es' ys') :
    t = u ∧ ds = ds' ∧ es = es' ∧ ys = ys' := by
  induction ds generalizing ds' with
  | nil =>
    cases ds' with
    | nil =>
      obtain ⟨htu, hee, hyy⟩ := rise_injective (t := t) (u := u) (ys := ys) (zs := ys') hr he
      exact ⟨htu, rfl, hee, hyy⟩
    | cons d' ds' => simp at hl
  | cons d ds ih =>
    cases ds' with
    | nil => simp at hl
    | cons d' ds' =>
      obtain ⟨hfirst, htail⟩ := List.cons.inj he
      obtain ⟨htu, hdd, hee, hyy⟩ := ih (ds' := ds') (Nat.succ.inj hl) htail
      rw [List.sum_cons, List.sum_cons, htu, hdd] at hfirst
      have hd : d = d' := by omega
      exact ⟨htu, by rw [hd, hdd], hee, hyy⟩

/-- Increasing weights i, i+1, ... . -/
def inc (i : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => i*d + inc (i+1) ds

/-- Decreasing weights b, b-1, ..., 1 on a list of length b. -/
def dec : List Nat → Nat
  | [] => 0
  | e :: es => (es.length+1)*e + dec es

theorem inc_succ (i : Nat) (ds : List Nat) :
    inc (i+1) ds = inc i ds + ds.sum := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    rw [inc, inc, Nat.succ_mul, ih, List.sum_cons]
    omega

theorem rise_sum (t : Nat) (es ys : List Nat) :
    (rise t es ys).sum = (es.length + 1)*t + dec es + ys.sum := by
  induction es generalizing t with
  | nil => simp [rise, dec]
  | cons e es ih =>
    rw [rise, List.sum_cons, ih, dec, List.length_cons, Nat.mul_add,
        Nat.succ_mul (es.length + 1) t]
    omega

theorem row_sum (t : Nat) (ds es ys : List Nat) :
    (row t ds es ys).sum =
      inc 1 ds + (ds.length + es.length + 1)*t + dec es + ys.sum := by
  induction ds with
  | nil => simp [row, inc, rise_sum]
  | cons d ds ih =>
    rw [row, List.sum_cons, List.sum_cons, ih, inc, inc_succ 1 ds, Nat.one_mul, List.length_cons,
        Nat.succ_add, Nat.succ_mul (ds.length + es.length + 1) t]
    omega

/-- Parameters at fixed total N. No relation ties the two lists of increments. -/
structure Data where
  t : Nat
  left : List Nat
  mid : List Nat
  last : List Nat

def Data.weight (p : Data) : Nat :=
  inc 1 p.left + (p.left.length + p.mid.length + 1)*p.t + dec p.mid + p.last.sum

def Data.read (p : Data) : List Nat := row p.t p.left p.mid p.last

def Data.valid (p : Data) (a b c N : Nat) : Prop :=
  p.left.length = a ∧ p.mid.length = b ∧ Box (p.t + p.mid.sum) c p.last ∧ p.weight = N

def Labelling (a b c N : Nat) (xs : List Nat) : Prop :=
  Fits (word a b c) xs ∧ xs.sum = N

theorem data_sound {a b c N : Nat} {p : Data} (h : p.valid a b c N) :
    Labelling a b c N p.read := by
  obtain ⟨hl, hr, hb, hw⟩ := h
  exact ⟨hl ▸ hr ▸ row_fits hb, (row_sum p.t p.left p.mid p.last).trans hw⟩

theorem data_injective {a b c N : Nat} {p q : Data}
    (hp : p.valid a b c N) (hq : q.valid a b c N) (he : p.read = q.read) :
    p = q := by
  obtain ⟨ht, hd, hm, hy⟩ := row_injective (t := p.t) (u := q.t) (ys := p.last) (ys' := q.last)
    (hp.1.trans hq.1.symm) (hp.2.1.trans hq.2.1.symm) he
  cases p
  cases q
  simp_all only

/-- A weight-preserving bijection expressed by soundness and unique preimages. -/
theorem fibre_bijection (a b c N : Nat) :
    (∀ p : Data, p.valid a b c N → Labelling a b c N p.read) ∧
    (∀ xs, Labelling a b c N xs →
      ∃ p : Data, p.valid a b c N ∧ p.read = xs ∧
        ∀ q : Data, q.valid a b c N → q.read = xs → q = p) := by
  refine ⟨fun _ h => data_sound h, ?_⟩
  intro xs h
  obtain ⟨t, ds, es, ys, hl, hr, hb, he⟩ := row_exists h.1
  let p : Data := ⟨t, ds, es, ys⟩
  have hw := (row_sum t ds es ys).symm.trans ((congrArg List.sum he).trans h.2)
  have hp : p.valid a b c N := ⟨hl, hr, hb, hw⟩
  exact ⟨p, hp, he, fun _ hq heq => data_injective hq hp (heq.trans he.symm)⟩

end PathPeriods.Fibres
