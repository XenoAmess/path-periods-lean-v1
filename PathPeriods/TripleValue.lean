module

public import PathPeriods.WordLabelling
public import PathPeriods.PathDivision

@[expose] public section
noncomputable section

namespace PathPeriods.TripleValue
open Polynomial Word WordPoly SingleGaussian Poles Fibres WordLabelling
open scoped Classical

def poly (a b c : ℕ) := PZ 0 (weak (word a b c))

theorem as_sum (w : W) :
    ∃ (ι : Type) (s : Finset ι) (f : ι → ℕ),
      s.card ≤ (w.length+1).factorial ∧ PZ 0 w = ∑ i ∈ s, X ^ f i := by
  obtain ⟨l,hl⟩ := exists_labels w
  let ω := fun i => (l i).val
  let s := MajorOrder.extns (Reverse.edge (w.map Prod.fst)) (w.length+1)
  refine ⟨_,s,MajorChain.maj ω,?_,?_⟩
  · have he := Fintype.card_equiv l.symm
    rw [Fintype.card_fin] at he
    exact (Finset.card_le_univ s).trans he.le
  apply Polynomial.map_injective (Int.castRingHom ℂ) (by exact Int.cast_injective)
  rw [map_PZ,WordLabelling.numerator w (ω:=ω) (fun _ _ h => l.injective (Fin.ext h)) hl]
  simp [MajorIndex.enumerator,s,ω,Polynomial.map_sum]

theorem coeff_bound (a b c i : ℕ) :
    ((poly a b c).coeff i).natAbs ≤ (a+b+c+1).factorial := by
  obtain ⟨ι,s,f,hs,he⟩ := as_sum (weak (word a b c))
  simp only [weak,word,List.length_map,List.length_append,List.length_replicate,← add_assoc] at hs
  rw [poly,he,finsetSum_coeff]
  have hl : 0 ≤ ∑ j ∈ s, ((X:ℤ[X]) ^ f j).coeff i :=
    Finset.sum_nonneg (fun _ _ => by rw [coeff_X_pow]; split <;> simp)
  have hu : (∑ j ∈ s, ((X:ℤ[X]) ^ f j).coeff i) ≤ (s.card:ℤ) := by
    simpa using Finset.sum_le_sum (s:=s) (f:=fun j => ((X:ℤ[X]) ^ f j).coeff i)
      (g:=fun _ => (1:ℤ)) (fun _ _ => by rw [coeff_X_pow]; split <;> simp)
  omega

theorem eval_nonneg (a b c x : ℕ) : 0 ≤ (poly a b c).eval (x:ℤ) := by
  obtain ⟨ι,s,f,_,he⟩ := as_sum (weak (word a b c))
  rw [poly,he,eval_finsetSum]
  exact Finset.sum_nonneg (fun _ _ => by rw [eval_pow,eval_X]; positivity)

theorem leading (a j : ℕ) (w : W) : PZ j (prepend a w) = PZ (j+a) w := by
  induction a generalizing j with
  | zero => simp [prepend]
  | succ a ih =>
    rw [show prepend (a+1) w = (true,false)::prepend a w by
      simp [prepend,List.replicate_succ],PZ,ih]
    simp [show j+1+a = j+(a+1) by omega]

theorem tail (a b c : ℕ) :
    poly a b c = PZ a (weak (List.replicate b false ++ List.replicate c true)) := by
  unfold poly
  rw [show weak (word a b c) = prepend a (weak (List.replicate b false ++ List.replicate c true))
      by simp [word,weak,prepend],leading,zero_add]

theorem start (a c : ℕ) : poly a 0 c = 1 := by
  rw [tail, show weak (List.replicate 0 false ++ List.replicate c true) = prepend c []
    by simp [weak,prepend],leading,PZ]

theorem step (a b c : ℕ) :
    poly a (b+1) c = ThreeNumerator.GZ (a+1) (b+c+1) * poly 0 b c -
      X^(a+1) * poly (a+1) b c := by
  rw [tail,tail,tail,List.replicate_succ]
  simp [weak,PZ]

def fac (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (x^(n+1)-1)*fac x n

def g (x i j : Nat) := fac x (i+j) / (fac x i * fac x j)

def num (x c : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | b+1,a => g x (a+1) (b+c+1)*num x c b 0 - x^(a+1)*num x c b (a+1)

theorem fac_pos {x : ℕ} (hx : 1 < x) (n : ℕ) : 0 < fac x n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ hx (Nat.succ_ne_zero _))) ih

theorem fac_eq {x : ℕ} (hx : 1 < x) (n : ℕ) :
    (Q ℂ n).eval (x:ℂ) = (-1)^n * (fac x n : ℂ) := by
  induction n with
  | zero => simp [Q,fac]
  | succ n ih =>
    have hu : 1 < x^(n+1) := one_lt_pow₀ hx (Nat.succ_ne_zero _)
    rw [Q_step,eval_mul,ih]
    unfold Poles.factor
    rw [eval_sub,Polynomial.eval_one,eval_pow,eval_X,fac,Nat.cast_mul,
      Nat.cast_sub hu.le,Nat.cast_pow,Nat.cast_one,pow_succ (-1:ℂ)]
    ring

theorem gaussian {x : ℕ} (hx : 1 < x) (i j : ℕ) :
    (ThreeNumerator.GZ i j).eval (x:ℤ) = (g x i j : ℤ) := by
  let a := (ThreeNumerator.GZ i j).eval (x:ℤ)
  have h : (a:ℂ) = (G i j).eval (x:ℂ) := by
    rw [← ThreeNumerator.map_GZ,eval_map]
    simp [a]
  have e := congrArg (Polynomial.eval (x:ℂ)) (product i j)
  rw [eval_mul,eval_mul,← h,fac_eq hx,fac_eq hx,fac_eq hx,pow_add] at e
  have hm : a * ((fac x i * fac x j : ℕ) : ℤ) = (fac x (i+j):ℤ) := by
    apply Int.cast_injective (α:=ℂ)
    push_cast
    apply mul_left_cancel₀ (show (-1:ℂ)^i * (-1:ℂ)^j ≠ 0 by simp)
    rw [← e]
    ring
  have hpos := Nat.mul_pos (fac_pos hx i) (fac_pos hx j)
  have ha : 0 ≤ a := by
    apply nonneg_of_mul_nonneg_left _ (show (0:ℤ) < ↑(fac x i * fac x j) by exact_mod_cast hpos)
    rw [hm]
    positivity
  have he : a.toNat * (fac x i * fac x j) = fac x (i+j) := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.toNat_of_nonneg ha,hm]
  unfold g
  rw [← Nat.eq_div_of_mul_eq_left hpos.ne' he,Int.toNat_of_nonneg ha]

theorem value {x : ℕ} (hx : 1 < x) (a b c : ℕ) :
    (poly a b c).eval (x:ℤ) = (num x c b a : ℤ) := by
  induction b generalizing a with
  | zero => simp [start,num]
  | succ b ih =>
    have eq : (poly a (b+1) c).eval (x:ℤ) =
        ((g x (a+1) (b+c+1) * num x c b 0:ℕ):ℤ) -
        ((x^(a+1) * num x c b (a+1):ℕ):ℤ) := by
      rw [step,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,gaussian hx,ih,ih]
      push_cast
      rfl
    have hn := eval_nonneg a (b+1) c x
    rw [eq] at hn
    rw [eq,num,Int.natCast_sub (by omega)]

end PathPeriods.TripleValue
