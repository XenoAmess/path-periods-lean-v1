module

public import PathPeriods.BitOps

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open scoped ArithmeticFunction.Moebius
variable {r w i j : F.X → ℕ} {T : Table F}

theorem Pull.comp {H : Frame} {u : G.X → F.X} {v : H.X → G.X} (a : Pull F G u)
    (b : Pull G H v) : Pull F H (fun z => u (v z)) :=
  ⟨fun z => (a.size _).trans (b.size z), fun f hf => b.var _ (a.var f hf),
    fun f hf => b.arr _ (a.arr f hf)⟩

theorem Fast.mob (a : Fast F r) (h : Small F r) : Fast F (fun x => μ (r x)) := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,hp,hf⟩ := h
  exact ⟨_,.mob u hp hf⟩

theorem Fast.last {v : F.X → ℕ → Prop} [∀ x, DecidablePred (v x)]
    (a : Fast F r) (h : Small F r)
    (b : Fast (span F (fun z => r z+1)) (fun z => v z.1 z.2.val)) :
    Fast F (fun x => Nat.findGreatest (v x) (r x)) := by
  refine (Fast.reduce (v:=v) .last (a.add (.lit _ 1)) (h.add (.lit _ 1)) b).castEq ?_
  intro x
  simp
  congr 1

theorem Fast.lcm {v : F.X → ℕ → Prop} [∀ x, DecidablePred (v x)]
    (a : Fast F r) (h : Small F r)
    (b : Fast (span F r) (fun z => v z.1 (z.2.val+1))) :
    Fast F (fun x => One.foldLcm (fun d => decide (v x d)) (r x)) := by
  refine (Fast.reduce (v:=fun x d => v x (d+1)) .lcm a h b).castEq ?_
  intro x
  induction r x with
  | zero => rfl
  | succ n ih => simp only [One.foldLcm, Nat.add_sub_cancel, ih]

theorem Fast.read {f : F.X → ℕ → ℕ → ℤ} (h : f ∈ F.arrays)
    (b : Width F (fun z => (f z (i z) (j z)).natAbs)) (a : Fast F i) (c : Fast F j) :
    Fast F (fun z => f z (i z) (j z)) := by
  obtain ⟨_,hi⟩ := a
  obtain ⟨_,hj⟩ := c
  obtain ⟨_,hb,hf⟩ := b
  exact ⟨_,.read h hb hf hi hj⟩

def Fits (F : Frame) (r w : F.X → ℕ) (T : Table F) :=
  Width (layer F r w T) (fun z => (T z.x z.t z.i z.j).natAbs)

theorem layerPull (F : Frame) (r w : F.X → ℕ) (T : Table F) :
    Pull F (layer F r w T) (fun z => z.x) :=
  ⟨fun _ => rfl, fun f hf => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ ⟨f,hf,rfl⟩)),fun f hf => Set.mem_insert_of_mem _ ⟨f,hf,rfl⟩⟩

theorem Small.time (h : Small F r) (w : F.X → ℕ) (T : Table F) :
    Small (layer F r w T) (fun z => z.t) :=
  (h.up (layerPull F r w T)).sub fun z => z.ht.le

theorem Small.row (h : Small F w) (r : F.X → ℕ) (T : Table F) :
    Small (layer F r w T) (fun z => z.i) :=
  (h.up (layerPull F r w T)).sub fun z => z.hi.le

theorem Small.col (h : Small F w) (r : F.X → ℕ) (T : Table F) :
    Small (layer F r w T) (fun z => z.j) :=
  (h.up (layerPull F r w T)).sub fun z => z.hj.le

theorem Fast.time (h : Small F r) (w : F.X → ℕ) (T : Table F) :
    Fast (layer F r w T) (fun z => z.t) :=
  .reg (Set.mem_insert _ _) (h.time w T).width

theorem Fast.row (h : Small F w) (r : F.X → ℕ) (T : Table F) :
    Fast (layer F r w T) (fun z => z.i) :=
  .reg (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (h.row r T).width

theorem Fast.col (h : Small F w) (r : F.X → ℕ) (T : Table F) :
    Fast (layer F r w T) (fun z => z.j) :=
  .reg (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (h.col r T).width

theorem Fits.look {u : G.X → (layer F r w T).X} {a b : G.X → ℕ}
    (h : Fits F r w T) (l : Pull (layer F r w T) G u) (ha : Fast G a) (hb : Fast G b) :
    Fast G (fun z => prev T (u z) (a z) (b z)) := by
  refine Fast.read (l.arr _ (Set.mem_insert _ _)) ?_ ha hb
  obtain ⟨p,hp,hh⟩ := h
  refine ⟨_,hp,fun z => ?_⟩
  rw [← l.size z]
  simp only [prev]
  split
  · rename_i he
    exact hh ⟨(u z).x,(u z).t-1,_,_,Nat.lt_of_le_of_lt (Nat.sub_le ..) (u z).ht,he.2.1,he.2.2⟩
  · simp

theorem Fits.back (h : Fits F r w T) {a b : (layer F r w T).X → ℕ}
    (ha : Fast (layer F r w T) a) (hb : Fast (layer F r w T) b) :
    Fast (layer F r w T) (fun z => prev T z (a z) (b z)) :=
  h.look (u:=id) ⟨fun _ => rfl,fun _ e => e,fun _ e => e⟩ ha hb

theorem Fits.grid (h : Fits F r w T) (ar : Fast F r) (aw : Fast F w)
    (ai : Fast F i) (aj : Fast F j) (br : Small F r) (bw : Small F w)
    (hi : ∀ x, i x < w x) (hj : ∀ x, j x < w x) (hr : ∀ x, 0 < r x)
    (body : Fast (layer F r w T) (fun z => T z.x z.t z.i z.j)) :
    Fast F (fun x => T x (r x-1) (i x) (j x)) := by
  obtain ⟨_,ur⟩ := ar
  obtain ⟨_,uw⟩ := aw
  obtain ⟨_,ui⟩ := ai
  obtain ⟨_,uj⟩ := aj
  obtain ⟨_,hc,rc⟩ := br
  obtain ⟨_,he,we⟩ := bw
  obtain ⟨_,hg,bits⟩ := h
  obtain ⟨_,v⟩ := body
  exact ⟨_,.grid ur uw ui uj hc rc he we hg bits hi hj hr v⟩

end PathPeriods.BitModel
