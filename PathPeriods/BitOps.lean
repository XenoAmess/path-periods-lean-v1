module

public import PathPeriods.BitModel

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame} {A B C : Type} {f g : F.X → ℕ} {x y : F.X → ℤ}
  {p q : F.X → Prop}

theorem Small.lit (F : Frame) (k : ℕ) : Small F (fun _ => k) := ⟨_,.lit k,fun _ => le_rfl⟩
theorem Small.size (F : Frame) : Small F F.length := ⟨_,.size,fun _ => le_rfl⟩

theorem Small.sub (h : Small F f) {g} (e : ∀ z, g z ≤ f z) : Small F g := by
  obtain ⟨_,hp,hf⟩ := h
  exact ⟨_,hp,fun z => (e z).trans (hf z)⟩

theorem Small.add (a : Small F f) (b : Small F g) : Small F (fun i => f i+g i) := by
  obtain ⟨_,hp,hf⟩ := a
  obtain ⟨_,hq,hg⟩ := b
  exact ⟨_,hp.add hq,fun z => Nat.add_le_add (hf z) (hg z)⟩

theorem Small.mul (a : Small F f) (b : Small F g) : Small F (fun i => f i*g i) := by
  obtain ⟨_,hp,hf⟩ := a
  obtain ⟨_,hq,hg⟩ := b
  exact ⟨_,hp.mul hq,fun z => Nat.mul_le_mul (hf z) (hg z)⟩

theorem Small.width (a : Small F f) : Width F f := by
  obtain ⟨_,hp,hf⟩ := a
  exact ⟨_,hp,fun z => (hf z).trans Nat.lt_two_pow_self.le⟩

theorem Small.up {u : G.X → F.X} (a : Small F f) (h : Pull F G u) :
    Small G (fun i => f (u i)) := by
  obtain ⟨_,hp,hf⟩ := a
  exact ⟨_,hp,fun i => by rw [← h.size]; exact hf _⟩

theorem Fast.up {u : G.X → F.X} {v : F.X → A} (a : Fast F v) (h : Pull F G u) :
    Fast G (fun i => v (u i)) := by
  obtain ⟨_,hh⟩ := a
  exact ⟨_,.rename h hh⟩

theorem Fast.castEq {v w : F.X → A} (a : Fast F v) (h : ∀ i, v i = w i) :
    Fast F w := funext h ▸ a

theorem Fast.lit (F : Frame) (k : ℕ) : Fast F (fun _ => k) := ⟨_,.literal F k⟩
theorem Fast.reg (h : f ∈ F.scalars) (hw : Width F f) : Fast F f := by
  obtain ⟨_,hp,hf⟩ := hw
  exact ⟨_,.reg h hp hf⟩

theorem Fast.gate {op : A → B → C} {v : F.X → A} {w : F.X → B}
    (h : Gate op) (a : Fast F v) (b : Fast F w) : Fast F (fun i => op (v i) (w i)) := by
  obtain ⟨_,ha⟩ := a
  obtain ⟨_,hb⟩ := b
  exact ⟨_,.op h ha hb⟩

theorem Fast.casesOnTest {v : F.X → A} (h : Fast F p)
    (yes : Fast (restrict F p) (fun z => v z.val))
    (no : Fast (restrict F (fun i => ¬p i)) (fun z => v z.val)) : Fast F v := by
  obtain ⟨_,ht⟩ := h
  obtain ⟨_,hy⟩ := yes
  obtain ⟨_,hn⟩ := no
  exact ⟨_,.branch ht hy hn⟩

theorem subPull (F : Frame) (c : F.X → Prop) : Pull F (restrict F c) (fun z => z.val) :=
  ⟨fun _ => rfl,fun f hf => ⟨f,hf,rfl⟩,fun f hf => ⟨f,hf,rfl⟩⟩

theorem idxPull (F : Frame) (r : F.X → ℕ) : Pull F (span F r) (fun z => z.1) :=
  ⟨fun _ => rfl,fun f hf => Set.mem_insert_of_mem _ ⟨f,hf,rfl⟩,fun f hf => ⟨f,hf,rfl⟩⟩

theorem Small.idx (h : Small F f) : Small (span F f) (fun z => z.2.val) :=
  (h.up (idxPull F f)).sub fun z => z.2.isLt.le

theorem Fast.idx (h : Small F f) : Fast (span F f) (fun z => z.2.val) :=
  Fast.reg (Set.mem_insert _ _) h.idx.width

theorem Fast.add (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i + g i) :=
  Fast.gate .plus a b

theorem Fast.sub (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i - g i) :=
  Fast.gate .minus a b

theorem Fast.mul (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i * g i) :=
  Fast.gate .times a b

theorem Fast.div (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i / g i) :=
  Fast.gate .quot a b

theorem Fast.mod (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i % g i) :=
  Fast.gate .rem a b

theorem Fast.addZ (a : Fast F x) (b : Fast F y) : Fast F (fun i => x i + y i) :=
  Fast.gate .plusZ a b

theorem Fast.subZ (a : Fast F x) (b : Fast F y) : Fast F (fun i => x i - y i) :=
  Fast.gate .minusZ a b

theorem Fast.mulZ (a : Fast F x) (b : Fast F y) : Fast F (fun i => x i * y i) :=
  Fast.gate .timesZ a b

theorem Fast.lt (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i < g i) :=
  Fast.gate .lt a b

theorem Fast.eq (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i = g i) :=
  Fast.gate .eq a b

theorem Fast.ltZ (a : Fast F x) (b : Fast F y) : Fast F (fun i => x i < y i) :=
  Fast.gate .ltZ a b

theorem Fast.and (a : Fast F p) (b : Fast F q) : Fast F (fun i => p i ∧ q i) :=
  Fast.gate .conj a b

theorem Fast.or (a : Fast F p) (b : Fast F q) : Fast F (fun i => p i ∨ q i) :=
  Fast.gate .disj a b

theorem Fast.not (a : Fast F p) : Fast F (fun i => ¬p i) :=
  Fast.gate .neg a (Fast.lit F 0)

theorem Fast.cast (a : Fast F f) : Fast F (fun i => (f i:ℤ)) :=
  Fast.gate (op:=fun (a _ : ℕ) => (a:ℤ)) .cast a (Fast.lit F 0)

theorem Fast.nat (a : Fast F x) : Fast F (fun i => (x i).toNat) :=
  Fast.gate .nat a (Fast.lit F 0)

theorem Fast.log (a : Fast F f) : Fast F (fun i => Nat.log 2 (f i)) :=
  Fast.gate (op:=fun (a _ : ℕ) => Nat.log 2 a) .log a (Fast.lit F 0)

theorem Fast.le (a : Fast F f) (b : Fast F g) : Fast F (fun i => f i ≤ g i) :=
  ((b.lt a).not).castEq fun _ => propext not_lt

theorem Fast.ite {v w : F.X → A} [∀ z, Decidable (p z)] (h : Fast F p)
    (a : Fast F v) (b : Fast F w) : Fast F (fun i => if p i then v i else w i) :=
  h.casesOnTest ((a.up (subPull F p)).castEq fun i => (ite_eq_left i.property).symm)
    ((b.up (subPull F (fun i => ¬p i))).castEq fun i => (ite_eq_right i.property).symm)

theorem Fast.zpow (h : Fast F x) (b : Fast F f) (c : Small F f) :
    Fast F (fun i => (x i)^(f i)) := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := b
  obtain ⟨_,hp,hf⟩ := c
  exact ⟨_,.pow u v hp hf⟩

theorem Fast.pow (h : Fast F g) (b : Fast F f) (c : Small F f) :
    Fast F (fun i => (g i)^(f i)) :=
  (h.cast.zpow b c).nat.castEq fun i => by rw [← Int.natCast_pow,Int.toNat_natCast]

theorem Fast.reduce {o : ℕ → (ℕ → A) → B} {v : F.X → ℕ → A}
    (g : Reduce o) (a : Fast F f) (h : Small F f)
    (b : Fast (span F f) (fun z => v z.1 z.2.val)) : Fast F (fun i => o (f i) (v i)) := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,w⟩ := b
  obtain ⟨_,hp,hf⟩ := h
  exact ⟨_,.fold g u hp hf w⟩

theorem Fast.sum {v : F.X → ℕ → ℤ} (a : Fast F f) (h : Small F f)
    (b : Fast (span F f) (fun z => v z.1 z.2.val)) :
    Fast F (fun i => ∑ j ∈ Finset.range (f i), v i j) :=
  Fast.reduce (v:=v) .sum a h b

theorem Fast.any {v : F.X → ℕ → Prop} (a : Fast F f) (h : Small F f)
    (b : Fast (span F f) (fun z => v z.1 z.2.val)) :
    Fast F (fun i => ∃ j < f i, v i j) :=
  Fast.reduce (v:=v) .any a h b

end PathPeriods.BitModel
