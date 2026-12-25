module

public import PathPeriods.BitWord
public import PathPeriods.WordFull

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open Word WordPoly IntegerTest Polynomial
open scoped ArithmeticFunction.Moebius

variable {s : F.X → List Bool} {d k r t : F.X → ℕ}

theorem Fast.ram (hd : Fast F d) (hr : Fast F r) (ht : Fast F t) (bd : Small F d) :
    Fast F (fun x => Ramanujan.value (d x) (r x) (t x)) := by
  let v := fun x f => if (d x) % f = 0 ∧ ¬d x = 0 ∧ r x % f = t x % f then
    (f:ℤ)*μ (d x/f) else 0
  have h : Fast F (fun x => ∑ f ∈ Finset.range (d x+1), v x f) := by
    apply Fast.sum (v:=v) (hd.add (.lit _ 1)) (bd.add (.lit _ 1))
    have l := idxPull F (fun x => d x+1)
    have f := Fast.idx (bd.add (.lit _ 1))
    have D := hd.up l
    exact (((D.mod f).eq (.lit _ 0)).and ((D.eq (.lit _ 0)).not.and
      (((hr.up l).mod f).eq ((ht.up l).mod f)))).ite
      (f.cast.mulZ ((D.div f).mob ((bd.up l).sub (fun _ => Nat.div_le_self ..))))
      (Fast.lit _ 0).cast
  refine h.castEq fun x => ?_
  unfold v Ramanujan.value
  rw [← Finset.sum_filter]
  have he : (Finset.range (d x+1)).filter
      (fun f => d x % f = 0 ∧ ¬d x = 0 ∧ r x % f = t x % f) =
      (d x).divisors.filter (fun f => r x ≡ t x [MOD f]) := by
    apply Finset.ext
    intro f
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_range,Nat.mem_divisors,
      Nat.dvd_iff_mod_eq_zero]
    constructor
    · exact fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩
    · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1.2)
        (Nat.dvd_iff_mod_eq_zero.mpr h.1.1)),h.1.1,h.1.2,h.2⟩
  rw [he]

def n (s : List Bool) := s.length+1
def count (s : List Bool) := n s*n s+1
def coeffs (s : List Bool) := (PZ 0 (weak s)).coeff

theorem Explicit.fn (a : Explicit F s) : Fast F (fun x => n (s x)) := a.len.add (.lit _ 1)
theorem Explicit.bn (a : Explicit F s) : Small F (fun x => n (s x)) := a.bound.add (.lit _ 1)
theorem Explicit.fc (a : Explicit F s) : Fast F (fun x => count (s x)) :=
  (a.fn.mul a.fn).add (.lit _ 1)
theorem Explicit.bc (a : Explicit F s) : Small F (fun x => count (s x)) :=
  (a.bn.mul a.bn).add (.lit _ 1)

theorem Explicit.mom (a : Explicit F s) (hd : Fast F d) (hk : Fast F k) (hr : Fast F r)
    (bk : Small F k) :
    Fast F (fun x => moment (Finset.range (count (s x))) (coeffs (s x)) id (d x) (k x) (r x)) := by
  simp only [moment,Finset.sum_filter,id_eq]
  apply Fast.sum (v:=fun x i => if i % d x = r x then coeffs (s x) i * (i:ℤ)^k x else 0)
    a.fc a.bc
  have l := idxPull F (fun x => count (s x))
  have i := Fast.idx a.bc
  exact ((i.mod (hd.up l)).eq (hr.up l)).ite (((a.up l).coeff i a.bc.idx).mulZ
    (i.cast.zpow (hk.up l) (bk.up l))) (Fast.lit _ 0).cast

theorem Explicit.eng (a : Explicit F s) (hd : Fast F d) (hk : Fast F k)
    (bd : Small F d) (bk : Small F k) :
    Fast F (fun x => energy (Finset.range (count (s x))) (coeffs (s x)) id (d x) (k x)) := by
  let v := fun x r t => moment (Finset.range (count (s x))) (coeffs (s x)) id (d x) (k x) r *
    moment (Finset.range (count (s x))) (coeffs (s x)) id (d x) (k x) t *
    Ramanujan.value (d x) r t
  apply Fast.sum (v:=fun x r => ∑ t ∈ Finset.range (d x), v x r t) hd bd
  have l := idxPull F d
  have m := idxPull (span F d) (fun x => d x.1)
  apply Fast.sum (F:=span F d) (v:=fun x t => v x.1 x.2.val t) (hd.up l) (bd.up l)
  have q := l.comp m
  have i := (Fast.idx bd).up m
  have j := Fast.idx (bd.up l)
  have p := a.up q
  exact ((p.mom (hd.up q) (hk.up q) i (bk.up q)).mulZ (p.mom (hd.up q) (hk.up q) j (bk.up q))).mulZ ((hd.up q).ram i j (bd.up q))

theorem Explicit.den (a : Explicit F s) : Fast F (fun x => D (s x)) := by
  let part := fun x d l r => l ≤ r ∧ r ≤ (s x).length ∧
    (l = 0 ∨ (s x)[l-1]? = some false) ∧ (r = (s x).length ∨ (s x)[r]? = some true) ∧
    r+1-l = (d:ℕ)
  let good := fun x d => ∃ l < n (s x), ∃ r < n (s x), part x d l r
  have h : Fast F (fun x => One.foldLcm (fun d => decide (good x d)) (n (s x))) := by
    apply Fast.lcm (v:=good) a.fn a.bn
    have u := idxPull F (fun x => n (s x))
    have b := a.up u
    apply Fast.any (F:=span F (fun x => n (s x))) (v:=fun z l =>
      ∃ r < n (s z.1), part z.1 (z.2.val+1) l r) b.fn b.bn
    let B := span F (fun x => n (s x))
    have v := idxPull B (fun x => n (s x.1))
    have c := b.up v
    let C := span B (fun x => n (s x.1))
    apply Fast.any (F:=C) (v:=fun z r => part z.1.1 (z.1.2.val+1) z.2.val r) c.fn c.bn
    have w := idxPull C (fun x => n (s x.1.1))
    have e := c.up w
    have i := ((Fast.idx a.bn).up v).up w
    have l := (Fast.idx b.bn).up w
    have j := Fast.idx c.bn
    exact (l.le j).and ((j.le e.len).and (((l.eq (.lit _ 0)).or (e.neg (l.sub (.lit _ 1)))).and
      (((j.eq e.len).or (e.get j)).and (((j.add (.lit _ 1)).sub l).eq (i.add (.lit _ 1))))))
  refine h.castEq fun x => ?_
  unfold D
  have e (d : ℕ) : good x d = size (s x) d := by
    apply propext
    constructor
    · rintro ⟨l,_,r,_,h⟩
      exact ⟨l,r,h⟩
    · rintro ⟨l,r,h⟩
      exact ⟨l,Nat.lt_succ_of_le (h.1.trans h.2.1),r,Nat.lt_succ_of_le h.2.1,h⟩
  simp only [e,n]

end PathPeriods.BitModel
