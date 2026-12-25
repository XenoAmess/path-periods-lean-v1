module

public import PathPeriods.BitGaussian
public import PathPeriods.TripleValue

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open Polynomial Word WordPoly ThreeNumerator

structure Explicit (F : Frame) (s : F.X → List Bool) : Prop where
  len : Fast F (fun z => (s z).length)
  bound : Small F (fun z => (s z).length)
  entry : ∀ {G : Frame} {u : G.X → F.X}, Pull F G u → ∀ {j : G.X → ℕ},
    Fast G j → Fast G (fun z => (s (u z))[j z]? = some true)

theorem Explicit.up {s : F.X → List Bool} {u : G.X → F.X} (a : Explicit F s)
    (h : Pull F G u) : Explicit G (fun z => s (u z)) :=
  ⟨a.len.up h,a.bound.up h,fun l _ hj => a.entry (h.comp l) hj⟩

theorem Explicit.get {s : F.X → List Bool} {j : F.X → ℕ} (a : Explicit F s)
    (h : Fast F j) : Fast F (fun z => (s z)[j z]? = some true) :=
  a.entry (u:=id) ⟨fun _ => rfl,fun _ e => e,fun _ e => e⟩ h

theorem Explicit.neg {s : F.X → List Bool} {j : F.X → ℕ} (a : Explicit F s)
    (h : Fast F j) : Fast F (fun z => (s z)[j z]? = some false) := by
  refine ((h.lt a.len).and (a.get h).not).castEq fun z => ?_
  by_cases e : j z < (s z).length
  · simp [e]
  · simp [e]

theorem psize (a j : ℕ) (w : W) :
    ((PZ a w).coeff j).natAbs ≤ 2^((a+w.length+1)*(a+w.length+1)) := by
  let n := a+w.length+1
  apply le_trans (b:=n.factorial)
  · obtain ⟨ι,s,f,hs,he⟩ := TripleValue.as_sum (prepend a w)
    simp only [prepend,List.length_append,List.length_replicate] at hs
    rw [TripleValue.leading,zero_add] at he
    rw [he,finsetSum_coeff]
    have hl : 0 ≤ ∑ i ∈ s, ((X:ℤ[X]) ^ f i).coeff j :=
      Finset.sum_nonneg (fun _ _ => by rw [coeff_X_pow]; split <;> simp)
    have hu : (∑ i ∈ s, ((X:ℤ[X]) ^ f i).coeff j) ≤ (s.card:ℤ) := by
      simpa using Finset.sum_le_sum (s:=s) (f:=fun i => ((X:ℤ[X]) ^ f i).coeff j)
        (g:=fun _ => (1:ℤ)) (fun _ _ => by rw [coeff_X_pow]; split <;> simp)
    unfold n
    omega
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

def coeffTable (s : List Bool) (t i j : ℕ) := (PZ i (weak (s.drop (s.length-t)))).coeff j

private theorem step {s : List Bool} {t i j : ℕ} (ht : t ≤ s.length) :
    (if t = 0 then (if j = 0 then (1:ℤ) else 0)
    else if s[s.length-t]? = some true then coeffTable s (t-1) (i+1) j
    else (∑ k ∈ Finset.range (j+1), (GZ (i+1) t).coeff k * coeffTable s (t-1) 0 (j-k)) -
      (if i+1 ≤ j then coeffTable s (t-1) (i+1) (j-(i+1)) else 0)) =
    coeffTable s t i j := by
  by_cases e : t = 0
  · simp [e,coeffTable,weak,PZ,coeff_one]
  have h : s.length-t < s.length := by omega
  have hl : (s.drop (s.length-(t-1))).length+1 = t := by rw [List.length_drop]; omega
  rw [ite_eq_right e,List.getElem?_eq_getElem h]
  unfold coeffTable
  conv_rhs => rw [List.drop_eq_getElem_cons h, show s.length-t+1 = s.length-(t-1) by omega]
  cases s[s.length-t] <;> simp only [weak,List.map_cons,PZ,Bool.toNat_false,
    Bool.not_false,Bool.toNat_true,mul_one,mul_zero,pow_zero,one_mul,
    List.length_map,hl,coeff_sub,coeff_X_pow_mul',Option.some.injEq,reduceCtorEq,ite_false,ite_true]
  rw [coeff_mul]
  congr 1
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => (GZ (i+1) t).coeff u * (PZ 0 (weak (s.drop (s.length-(t-1))))).coeff v) j).symm

def pathT (s : List Bool) (t i j : ℕ) :=
  if i+t ≤ s.length then coeffTable s t i j else 0

private theorem advance {r w : F.X → ℕ} {s : F.X → List Bool} (z : Cell F r w)
    (hw : (s z.x).length < w z.x) :
    let T : Table F := fun x => pathT (s x)
    (if z.i+z.t ≤ (s z.x).length then
      (if z.t = 0 then (if z.j = 0 then (1:ℤ) else 0)
      else if (s z.x)[(s z.x).length-z.t]? = some true then prev T z (z.i+1) z.j
      else (∑ k ∈ Finset.range (z.j+1), (GZ (z.i+1) z.t).coeff k * prev T z 0 (z.j-k)) -
        (if z.i+1 ≤ z.j then prev T z (z.i+1) (z.j-(z.i+1)) else 0)) else 0) =
    pathT (s z.x) z.t z.i z.j := by
  rcases z with ⟨x,t,i,j,ht,hi,hj⟩
  dsimp only at hw ⊢
  rw [pathT]
  split
  · rw [← step (show t ≤ (s x).length by omega)]
    by_cases e : t = 0
    · simp [e]
    have aux (a b : ℕ) (ha : a ≤ i+1) (hb : b ≤ j) :
        prev (fun y => pathT (s y)) (⟨x,t,i,j,ht,hi,hj⟩ : Cell F r w) a b =
        coeffTable (s x) (t-1) a b := by
      simp only [prev,pathT]
      rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    simp only [aux (i+1) j le_rfl le_rfl,
      aux (i+1) (j-(i+1)) le_rfl (Nat.sub_le ..),fun k => aux 0 (j-k) (Nat.zero_le _) (Nat.sub_le ..)]
  · rfl

theorem Explicit.coeff {s : F.X → List Bool} {k : F.X → ℕ} (a : Explicit F s)
    (c : Fast F k) (bc : Small F k) :
    Fast F (fun x => (PZ 0 (weak (s x))).coeff (k x)) := by
  let r := fun x => (s x).length + 1
  let w := fun x => (s x).length + k x + 1
  let T : Table F := fun x => pathT (s x)
  have br : Small F r := a.bound.add (.lit _ 1)
  have bw : Small F w := (a.bound.add bc).add (.lit _ 1)
  have fit : Fits F r w T := by
    obtain ⟨p,hp,h⟩ := (br.mul br).up (layerPull F r w T)
    refine ⟨_,hp,fun z => ?_⟩
    simp only [T,pathT,coeffTable]
    split
    · rename_i he
      apply (psize ..).trans
      apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ (h z)
      have e : z.i + (weak (List.drop ((s z.x).length - z.t) (s z.x))).length + 1 ≤ r z.x := by
        simp only [weak,List.length_map,List.length_drop,r]
        omega
      exact Nat.mul_le_mul e e
    · simp
  have body : Fast (layer F r w T) (fun z => T z.x z.t z.i z.j) := by
    have t := Fast.time br w T
    have i := Fast.row bw r T
    have j := Fast.col bw r T
    have l := Fast.lit (layer F r w T)
    have E := a.up (layerPull F r w T)
    have A := (bw.col r T).add (.lit _ 1)
    have L := idxPull (layer F r w T) (fun z => z.j+1)
    have conv := Fast.sum (F:=layer F r w T) (v:=fun z h => (GZ (z.i+1) z.t).coeff h * prev T z 0 (z.j-h))
      (j.add (l 1)) A ((Fast.gaussian ((i.add (l 1)).up L) (t.up L) (Fast.idx A)
        (((bw.row r T).add (.lit _ 1)).up L) ((br.time w T).up L) A.idx).mulZ
          (fit.look L (.lit _ 0) ((j.up L).sub (Fast.idx A))))
    have zero := (l 0).cast
    have one := (l 1).cast
    exact (((i.add t).le E.len).ite ((t.eq (l 0)).ite ((j.eq (l 0)).ite one zero)
      ((E.get (E.len.sub t)).ite (fit.back (i.add (l 1)) j)
        (conv.subZ (((i.add (l 1)).le j).ite (fit.back (i.add (l 1)) (j.sub (i.add (l 1))))
          zero)))) zero).castEq (fun z => advance (s:=s) z (by unfold w; omega))
  refine (fit.grid (a.len.add (.lit _ 1)) ((a.len.add c).add (.lit _ 1)) (.lit _ 0) c br bw
    (by unfold w; intros; omega) (by unfold w; intros; omega) (by unfold r; intros; omega)
    body).castEq ?_
  intro x
  simp [T,r,pathT,coeffTable]

end PathPeriods.BitModel
