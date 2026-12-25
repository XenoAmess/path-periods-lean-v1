module

public import PathPeriods.BitGrid
public import PathPeriods.BinaryPrefix

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open BinaryPrefix

def advancePair (d i : ℕ) (p : ℕ × ℕ) :=
  let c := (p.1+p.2)/2
  if c^i ≤ d then (c,p.2) else (p.1,c)

def pair (d i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,d+1)
  | t+1 => advancePair d i (pair d i t)

theorem pair_bound (d i t : ℕ) : (pair d i t).1 ≤ d+1 ∧ (pair d i t).2 ≤ d+1 := by
  induction t with
  | zero => simp [pair]
  | succ t ih =>
    rw [pair]
    simp only [advancePair]
    split <;> dsimp <;> omega

theorem iter (d i t k : ℕ) :
    bisect d i (t+k) 0 (d+1) = bisect d i k (pair d i t).1 (pair d i t).2 := by
  induction t generalizing k with
  | zero => simp [pair]
  | succ t ih =>
    rw [show t+1+k = t+(k+1) by omega, ih, bisect, pair]
    simp only [advancePair]
    split <;> rfl

def brackets (d i t a _ : ℕ) : ℤ :=
  if a = 0 then (pair d i t).1 else (pair d i t).2

theorem Width.logs {d : F.X → ℕ} (h : Width F d) : Small F (fun z => Nat.log 2 (d z)) := by
  obtain ⟨_,hp,hh⟩ := h
  exact ⟨_,hp,fun z => (Nat.log_mono_right (hh z)).trans (Nat.log_pow (by decide) _).le⟩

theorem Width.succ {d : F.X → ℕ} (h : Width F d) : Width F (fun z => d z+1) := by
  obtain ⟨_,hp,hh⟩ := h
  refine ⟨_,hp.add (.lit 1),fun z => ?_⟩
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (hh z) (by exact Nat.one_le_two_pow)

variable {d i : F.X → ℕ}

theorem Fast.root2 (a : Fast F d) (b : Fast F i) (h : Width F d) (g : Small F i) :
    Fast F (fun z => root (d z) (i z)) := by
  let r := fun z => Nat.log 2 (d z)+2
  let w : F.X → ℕ := fun _ => 2
  let T : Table F := fun x => brackets (d x) (i x)
  have br : Small F r := h.logs.add (.lit _ 2)
  have bw : Small F w := .lit _ 2
  have fit : Fits F r w T := by
    obtain ⟨_,hp,hh⟩ := h.succ
    refine ⟨_,hp,fun z => le_trans ?_ (hh z.x)⟩
    simp only [T,brackets]
    split <;> rw [Int.natAbs_natCast]
    · exact (pair_bound ..).1
    · exact (pair_bound ..).2
  have body : Fast (layer F r w T) (fun z => T z.x z.t z.i z.j) := by
    have l := Fast.lit (layer F r w T)
    have time := Fast.time br w T
    have row := Fast.row bw r T
    have lo := (fit.back (l 0) (l 0)).nat
    have hi := (fit.back (l 1) (l 0)).nat
    have mid := (lo.add hi).div (l 2)
    have u := layerPull F r w T
    have test := (mid.pow (b.up u) (g.up u)).le (a.up u)
    refine (((time.eq (l 0)).ite ((row.eq (l 0)).ite (l 0) ((a.up u).add (l 1)))
      ((row.eq (l 0)).ite (test.ite mid lo) (test.ite hi mid))).cast).castEq ?_
    rintro ⟨x,t,y,j,ht,hy,hj⟩
    cases t with
    | zero =>
      by_cases e : y = 0 <;> simp [T,brackets,e,pair]
    | succ t =>
      simp only [T,brackets,prev,w,Nat.zero_lt_succ,Nat.succ_ne_zero,ite_false,
        Nat.reduceLT,and_self,ite_true,one_ne_zero,Nat.add_sub_cancel,Int.toNat_natCast]
      rw [pair]
      simp only [advancePair]
      split_ifs <;> rfl
  refine (fit.grid (a.log.add (.lit _ 2)) (.lit _ 2) (.lit _ 0) (.lit _ 0) br bw
    (fun _ => by decide) (fun _ => by decide) (by unfold r; intros; omega) body).castEq
    (w:=fun z => (root (d z) (i z):ℤ)) ?_ |>.nat |>.castEq (fun _ => Int.toNat_natCast _)
  intro z
  have e := iter (d z) (i z) (Nat.log 2 (d z)+1) 0
  simp [T,brackets,r,root]
  exact e.symm

theorem Fast.base2 (a : Fast F d) (h : Width F d) :
    Fast F (fun z => base (d z)) := by
  let r := fun z => Nat.log 2 (d z)
  have e : Fast F (fun z => exponent (d z)) := by
    apply Fast.last (v:=fun z i => 0 < i ∧ 1 < root (d z) i ∧ (root (d z) i)^i = d z) a.log h.logs
    have u := idxPull F (fun z => r z+1)
    have g := h.logs.add (.lit _ 1)
    have j := Fast.idx g
    have hw : Width (span F (fun z => r z+1)) (fun z => d z.1) := by
      obtain ⟨_,hp,hh⟩ := h
      exact ⟨_,hp,fun z => hh z.1⟩
    have rt := (a.up u).root2 j hw g.idx
    exact ((Fast.lit _ 0).lt j).and (((Fast.lit _ 1).lt rt).and ((rt.pow j g.idx).eq (a.up u)))
  exact a.root2 e h (h.logs.sub (fun z => Nat.findGreatest_le _))

end PathPeriods.BitModel
