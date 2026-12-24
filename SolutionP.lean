module

public import PathPeriods.WordFull
public import PathPeriods.CyclotomicDivision
public import PathPeriods.ThreeFull
public import PathPeriods.WordLabelling
public import PathPeriods.WordValuation
public import PathPeriods.WordCyclo
public import PathPeriods.ScanCounts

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

namespace PathPeriods.TripleScreen
open Polynomial TripleValue Fibres Word
open WordFull (T T_pos)

theorem length (a b c : ℕ) : 0 + (weak (word a b c)).length + 1 = a+b+c+1 := by
  simp [weak,word,add_assoc]

theorem same (a b c : ℕ) : T 0 (weak (word a b c)) = ThreeFull.T a b c := by
  have h := (WordFull.weak (word a b c)).2.1
  apply Nat.dvd_antisymm
  · exact ((h _).mp ((ThreeFull.period_iff a b c _).mpr
      ⟨ThreeFull.T_pos a b c,dvd_refl _⟩)).2
  · exact ((ThreeFull.period_iff a b c _).mp ((h _).mpr ⟨T_pos _ _,dvd_refl _⟩)).2

theorem multiple {d : ℕ} {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (k : ℕ) (f : ℤ[X]) (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hm : k ≤ rootMultiplicity z (f.map (Int.castRingHom ℂ))) :
    cyclotomic d ℤ ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hr := (rootMultiplicity_pos hf).mp (lt_of_lt_of_le (Nat.succ_pos k) hm)
    have hdv : cyclotomic d ℤ ∣ f := by
      rw [cyclotomic_eq_minpoly hz hd]
      apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd)
      rw [aeval_def, eval₂_eq_eval_map]
      exact hr
    obtain ⟨g,rfl⟩ := hdv
    rw [Polynomial.map_mul,map_cyclotomic_int] at hm hf
    rw [rootMultiplicity_mul hf,CyclotomicDivision.once hd hz] at hm
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih g (right_ne_zero_of_mul hf) (by omega))

theorem test_dvd (a b c d : ℕ) (hd : 0 < d)
    (hne : ¬ ((cyclotomic d ℤ).eval 5)^((a+b+c+1)/d) ∣ (num 5 c b a:ℤ)) :
    d ∣ ThreeFull.T a b c := by
  rw [← same]
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  apply WordValuation.hit_dvd hd
  rw [← WordFull.pole_iff hd hz,Poles.Q_mult hd hz,length]
  by_contra! hc
  have h := multiple hd hz ((a+b+c+1)/d) (poly a b c)
    (by rw [poly,WordPoly.map_PZ];exact WordSeries.nonzero _ _)
    (by rw [poly,WordPoly.map_PZ]; exact hc)
  obtain ⟨g,hg⟩ := h
  apply hne
  rw [← value (show 1 < 5 by decide),hg,eval_mul,eval_pow,show ((5:ℕ):ℤ)=5 by rfl]
  exact dvd_mul_right _ _

def phi (x p e : ℕ) := (x^(p^e)-1) / (x^(p^(e-1))-1)

theorem phi_eval (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) :
    ((phi 5 p e : ℕ):ℤ) = (cyclotomic (p^e) ℤ).eval 5 := by
  cases e with
  | zero => omega
  | succ k =>
    have : Fact p.Prime := ⟨hp⟩
    have h := congrArg (Polynomial.eval (5:ℤ)) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k)
    simp only [eval_mul,eval_sub,eval_pow,eval_X,Polynomial.eval_one] at h
    have hu (j : ℕ) : 1 < 5^(p^j) := one_lt_pow₀ (by decide) (pow_ne_zero _ hp.ne_zero)
    rw [phi, Nat.succ_sub_one,Int.natCast_ediv, Int.natCast_sub (hu _).le,
      Int.natCast_sub (hu _).le]
    push_cast
    rw [← h,Int.mul_ediv_cancel]
    have := hu k
    exact (sub_pos.mpr (show (1:ℤ) < 5^(p^k) by exact_mod_cast this)).ne'

def powers : List (ℕ × ℕ) :=
  [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1),(13,1),(2,4),(17,1),(19,1)]

def test (n v p e : ℕ) : ℕ :=
  let d := p^e
  if d ≤ n ∧ v % ((phi 5 p e)^(n/d)) ≠ 0 then d else 1

def L (n v : ℕ) := powers.foldl (fun k t => Nat.lcm k (test n v t.1 t.2)) 1

theorem bound (a b c : ℕ) : L (a+b+c+1) (num 5 c b a) ∣ ThreeFull.T a b c := by
  let n := a+b+c+1
  let v := num 5 c b a
  have h₁ (t : ℕ × ℕ) (ht : t ∈ powers) : test n v t.1 t.2 ∣ ThreeFull.T a b c := by
    obtain ⟨p,e⟩ := t
    have h : p.Prime ∧ 0 < e := by
      simp only [powers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
      rcases ht with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
    simp only [test]
    split
    · rename_i hh
      apply test_dvd a b c _ (pow_pos h.1.pos e)
      rw [← phi_eval p e h.1 h.2, ← Int.natCast_pow,Int.natCast_dvd_natCast]
      exact fun hd => hh.2 (Nat.mod_eq_zero_of_dvd hd)
    · exact one_dvd _
  suffices ∀ (l : List (ℕ × ℕ)) (k : ℕ), l ⊆ powers → k ∣ ThreeFull.T a b c →
      l.foldl (fun i t => Nat.lcm i (test n v t.1 t.2)) k ∣ ThreeFull.T a b c from
    this powers 1 (by simp) (one_dvd _)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons t l ih =>
    intro k hl hk
    exact ih _ (fun _ he => hl (List.mem_cons_of_mem _ he))
      (Nat.lcm_dvd hk (h₁ _ (hl (List.mem_cons_self ..))))

end PathPeriods.TripleScreen

namespace PathPeriods.TripleDigits
open Polynomial TripleValue

def base : ℕ := 2^128

/-- Signed coefficients of absolute value below B are detected by one
evaluation at B when comparing a difference with zero. -/
theorem unique {B : ℕ} (hB : 0 < B) (f : ℤ[X]) (hf : ∀ i, (f.coeff i).natAbs < B)
    (he : f.eval (B:ℤ) = 0) : f = 0 := by
  have first (g : ℤ[X]) (hg : (g.coeff 0).natAbs < B) (hv : g.eval (B:ℤ) = 0) :
      g.coeff 0 = 0 ∧ g.divX.eval (B:ℤ) = 0 := by
    have e := congrArg (Polynomial.eval (B:ℤ)) (divX_mul_X_add g)
    rw [eval_add,eval_mul,eval_X,eval_C,hv] at e
    have h : (B:ℤ) ∣ g.coeff 0 := ⟨-g.divX.eval (B:ℤ),by linear_combination e⟩
    have hz : g.coeff 0 = 0 := by
      by_contra hn
      exact hg.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
        (by simpa using Int.natAbs_dvd_natAbs.mpr h))
    rw [hz,add_zero] at e
    exact ⟨hz,(mul_eq_zero.mp e).resolve_right (by positivity)⟩
  ext i
  rw [coeff_zero]
  induction i generalizing f with
  | zero => exact (first f (hf 0) he).1
  | succ i ih =>
    rw [← coeff_divX]
    exact ih f.divX (fun j => by rw [coeff_divX]; exact hf _)
      (first f (hf 0) he).2

def encode : List ℤ → ℤ[X]
  | [] => 0
  | i::l => C i + X * encode l

def read : List ℤ → ℤ
  | [] => 0
  | i::l => i + (base:ℤ) * read l

def block (r : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | p+1 => block r p + X^(r*p)

def scale (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => scale r p + base^(r*p)

theorem eval_encode (l : List ℤ) : (encode l).eval (base:ℤ) = read l := by
  induction l <;> simp [encode,read, *]

theorem eval_block (r p : ℕ) : (block r p).eval (base:ℤ) = (scale r p:ℤ) := by
  induction p <;> simp [block,scale, *]

def small (l : List ℤ) := l.all (fun t => decide (t.natAbs ≤ 2^96))

theorem bounds (l : List ℤ) (h : small l) (j : ℕ) :
    ((encode l).coeff j).natAbs ≤ 2^96 := by
  induction l generalizing j with
  | nil => simp [encode]
  | cons i l ih =>
    simp [small] at h
    cases j with
    | zero => simpa [encode] using h.1
    | succ j =>
      rw [encode,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul]
      exact ih (by simpa [small] using h.2) j

theorem bounded (g : ℤ[X]) (M : ℕ) (hg : ∀ j, (g.coeff j).natAbs ≤ M) (r p j : ℕ) :
    ((block r p * g).coeff j).natAbs ≤ p*M := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [block,add_mul,coeff_add,Nat.succ_mul]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add ih
    by_cases e : r*p ≤ j
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [Nat.add_comm,coeff_X_pow_mul]
      exact hg _
    · rw [coeff_X_pow_mul',ite_eq_right e]
      simp

def divisor (n p k : ℕ) : ℤ[X] :=
  block (p^k) p * (if 2*p^(k+1) ≤ n then block (2*p^k) p else 1)

def factor (n p k : ℕ) : ℕ :=
  scale (p^k) p * (if 2*p^(k+1) ≤ n then scale (2*p^k) p else 1)

theorem certify {a b c p k : ℕ} {l : List ℤ}
    (hn : a+b+c+1 ≤ 22) (hp : p ≤ 22) (hl : small l)
    (he : (num base c b a:ℤ) = (factor (a+b+c+1) p k : ℤ) * read l) :
    divisor (a+b+c+1) p k ∣ poly a b c := by
  let n := a+b+c+1
  let g := if 2*p^(k+1) ≤ n then block (2*p^k) p else (1:ℤ[X])
  have hg (i : ℕ) : ((g*encode l).coeff i).natAbs ≤ 22*2^96 := by
    unfold g
    split
    · exact (bounded _ _ (bounds l hl) _ _ _).trans (Nat.mul_le_mul_right _ hp)
    · rw [one_mul]
      exact (bounds l hl i).trans (by decide)
  refine ⟨encode l,sub_eq_zero.mp (unique (B:=base) (by decide) _ ?_ ?_)⟩
  · intro i
    rw [coeff_sub,divisor,mul_assoc]
    apply (Int.natAbs_sub_le ..).trans_lt
    exact lt_of_le_of_lt (Nat.add_le_add
      ((coeff_bound a b c i).trans (Nat.factorial_le hn))
      ((bounded _ _ hg (p^k) p i).trans (Nat.mul_le_mul_right _ hp))) (by decide)
  · rw [eval_sub,value (show 1 < base by decide),he,eval_mul,eval_encode]
    simp only [factor,divisor,eval_mul,eval_block,Nat.cast_mul]
    split <;> simp [eval_block]

end PathPeriods.TripleDigits

namespace PathPeriods.TripleLoss
open Polynomial TripleValue TripleDigits TripleScreen Word Fibres
open scoped Classical

theorem root (p k t : ℕ) (hp : p.Prime) {z : ℂ}
    (hz : IsPrimitiveRoot (z^t) (p^(k+1))) :
    (block (t*p^k) p |>.map (Int.castRingHom ℂ)).IsRoot z := by
  have he (r m : ℕ) : block r m = ∑ i ∈ Finset.range m, (X^r : ℤ[X])^i := by
    induction m with
    | zero => simp [block]
    | succ i hi => rw [block,Finset.sum_range_succ,hi,pow_mul]
  have hc := hz.isRoot_cyclotomic (pow_pos hp.pos _)
  rw [cyclotomic_prime_pow_eq_geom_sum hp,IsRoot.def] at hc
  rw [he,IsRoot.def]
  simpa [Polynomial.map_sum,eval_finsetSum,pow_mul] using hc

/-- If q divides d, the only possibilities are q and 2q. The second factor
supplies a second zero at primitive q-th roots and a first at order 2q. -/
theorem vanish {p k d n : ℕ} (hp : p.Prime) (hd : 0 < d) (hle : d ≤ n)
    (hm : p^(k+1) ∣ d) (hn : n < 3*p^(k+1)) (hc : n < 2*p^(k+1) ∨ Nat.Coprime 2 (p^(k+1)))
    {z : ℂ} (hz : IsPrimitiveRoot z d) (f : ℤ[X])
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hv : divisor n p k ∣ f) :
    n/d ≤ rootMultiplicity z (f.map (Int.castRingHom ℂ)) := by
  let q := p^(k+1)
  have hq : 0 < q := pow_pos hp.pos _
  change q ∣ d at hm
  change n < 3*q at hn
  change n < 2*q ∨ Nat.Coprime 2 q at hc
  have ht : d = q ∨ d = 2*q := by
    obtain ⟨u,rfl⟩ := hm
    have hu : u < 3 := (Nat.mul_lt_mul_left hq).mp (by rw [Nat.mul_comm q 3]; omega)
    interval_cases u <;> simp_all [Nat.mul_comm q 2]
  obtain ⟨g,rfl⟩ := hv
  rw [Polynomial.map_mul,divisor,Polynomial.map_mul] at hf ⊢
  rw [rootMultiplicity_mul hf,rootMultiplicity_mul (left_ne_zero_of_mul hf)]
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hf)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hf)
  have hu : n/d < 3 := (Nat.div_lt_iff_lt_mul hd).mpr
    (lt_of_lt_of_le hn (Nat.mul_le_mul_left 3 (Nat.le_of_dvd hd hm)))
  rcases ht with rfl|rfl
  · have he : 0 < rootMultiplicity z ((block (p^k) p).map (Int.castRingHom ℂ)) := by
      apply (rootMultiplicity_pos h1).mpr
      simpa using root p k 1 hp (z:=z) (by simpa using hz)
    rcases hc with hs|hs
    · have hl : n/q < 2 := (Nat.div_lt_iff_lt_mul hd).mpr hs
      omega
    by_cases hs' : 2*q ≤ n
    · rw [ite_eq_left hs'] at h2 ⊢
      have he' := (rootMultiplicity_pos h2).mpr (root p k 2 hp (hz.pow_of_coprime 2 hs))
      omega
    · have hl : n/q < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
      omega
  · rw [ite_eq_left hle] at h2 ⊢
    have hz' : IsPrimitiveRoot (z^2) q := by
      simpa using hz.pow_of_dvd (show 2 ≠ (0:ℕ) by decide) (dvd_mul_right 2 q)
    have he' := (rootMultiplicity_pos h2).mpr (root p k 2 hp hz')
    have hl : n/(2*q) < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega

theorem collapse {a b c p k : ℕ} (hb : 1 ≤ b) (hp : p.Prime)
    (hm : p^(k+1) ∣ ThreeFull.D a b c)
    (hn : a+b+c+1 < 3*p^(k+1)) (hc : a+b+c+1 < 2*p^(k+1) ∨ Nat.Coprime 2 (p^(k+1)))
    (hv : divisor (a+b+c+1) p k ∣ poly a b c) :
    ThreeFull.T a b c < ThreeFull.D a b c := by
  apply lt_of_le_of_ne (Nat.le_of_dvd (ThreeFull.D_pos a b c) (ThreeFull.T_dvd_D hb))
  intro he
  rw [← he,← same,WordFull.T] at hm
  obtain ⟨d,hd,hle,hh,hdv⟩ := One.power_fold ⟨hp.one_lt,hp.eq_one_or_self_of_dvd⟩
    (Nat.succ_pos k) hm
  rw [TripleScreen.length] at hle
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  have hh' := (WordFull.pole_iff hd hz).mpr (of_decide_eq_true hh)
  rw [Poles.Q_mult hd hz,TripleScreen.length] at hh'
  have hv' := vanish hp hd hle hdv hn hc hz (poly a b c) (by
    rw [poly,WordPoly.map_PZ]; exact WordSeries.nonzero _ _) hv
  rw [poly,WordPoly.map_PZ] at hv'
  exact hh'.not_ge hv'

end PathPeriods.TripleLoss

namespace PathPeriods.TripleCensus
open TripleValue TripleDigits TripleScreen ThreeFull ScanCounts

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

/-- Exponents here are one less than the prime-power exponents.
Every entry is checked. An absent or false certificate cannot lower the total. -/
def witness (a b c : ℕ) : ℕ × ℕ × List ℤ :=
  if (a == 1 && b == 2 && c == 2) then
    (2,1,[1,1,1,2,3,2,1,1,1])
  else
  if (a == 4 && b == 1 && c == 1) then
    (2,1,[1,1,1,1,2,1,1,1,1])
  else
  if (a == 5 && b == 1 && c == 1) then
    (3,0,[1,0,0,1,0,0,1])
  else
  if (a == 2 && b == 4 && c == 1) then
    (3,0,[1,0,1,2,1,1,2,1,1,1])
  else
  if (a == 6 && b == 1 && c == 1) then
    (5,0,[1,0,1,0,1,1,1,0,1,0,1])
  else
  if (a == 1 && b == 1 && c == 6) then
    (5,0,[1,0,0,1,1,1,1,0,1,0,1])
  else
  if (a == 1 && b == 6 && c == 1) then
    (5,0,[1,0,1,1,1,2,1,1,1,1,1])
  else
  if (a == 1 && b == 4 && c == 4) then
    (2,2,[1,1,2,4,6,9,12,14,17,19,22,24,25,24,22,19,17,14,12,9,6,4,2,1,1])
  else
  if (a == 3 && b == 2 && c == 6) then
    (2,2,[1,1,3,5,7,11,16,21,29,36,44,52,60,67,75,80,85,86,86,83,79,73,67,59,51,42,34,26,20,14,10,7,4,2,1])
  else
  if (a == 2 && b == 3 && c == 6) then
    (3,1,[1,1,3,4,8,10,16,20,28,33,41,47,56,62,69,72,76,75,75,70,68,62,57,48,41,33,26,20,14,11,7,5,2,1])
  else
  if (a == 3 && b == 4 && c == 4) then
    (2,2,[1,1,3,6,10,17,26,36,52,68,89,113,138,164,191,214,238,256,272,281,285,281,272,256,238,214,191,164,138,113,89,68,52,36,26,17,10,6,3,1,1])
  else
  if (a == 2 && b == 6 && c == 3) then
    (3,1,[1,1,3,4,9,12,19,23,32,39,50,58,69,76,85,88,93,92,94,89,86,77,70,59,50,40,32,25,18,13,8,5,2,1])
  else
  if (a == 10 && b == 1 && c == 1) then
    (7,0,[1,0,1,0,1,0,1,1,1,1,1,0,1,0,1,0,1])
  else
  if (a == 3 && b == 1 && c == 8) then
    (7,0,[1,0,1,1,1,2,3,3,4,4,5,4,7,5,7,6,7,5,6,5,5,4,4,3,3,1,2,1,1,0,1])
  else
  if (a == 3 && b == 8 && c == 1) then
    (7,0,[1,0,2,2,3,4,6,7,9,11,12,14,16,16,18,18,18,17,17,15,14,13,10,9,7,5,4,3,2,1,1])
  else
  if (a == 12 && b == 1 && c == 1) then
    (2,2,[1,1,2,2,2,2,2,2,3,3,4,4,4,3,3,2,2,2,2,2,2,1,1])
  else
  if (a == 4 && b == 1 && c == 9) then
    (2,2,[1,1,2,3,4,5,8,10,14,18,22,26,31,35,41,46,52,57,62,65,69,70,72,72,72,71,69,65,62,56,52,46,41,36,31,26,22,17,14,10,8,6,4,3,2,1,1])
  else
  if (a == 8 && b == 3 && c == 3) then
    (2,2,[1,1,3,6,10,16,25,35,52,70,95,124,160,199,247,297,355,413,478,540,607,667,727,778,827,861,892,907,915,907,892,861,827,778,727,667,607,540,478,413,355,297,247,199,160,124,95,70,52,35,25,16,10,6,3,1,1])
  else
  if (a == 5 && b == 3 && c == 6) then
    (3,1,[1,1,3,5,10,15,24,35,52,72,99,131,174,221,280,343,420,499,591,682,785,883,988,1083,1181,1263,1342,1402,1455,1485,1505,1500,1486,1447,1399,1329,1256,1165,1074,971,873,769,673,575,489,406,335,268,214,165,127,93,68,47,33,21,14,8,5,2,1])
  else
  if (a == 4 && b == 9 && c == 1) then
    (2,2,[1,1,3,5,8,12,18,24,34,44,57,71,88,104,124,142,162,180,199,213,228,237,245,248,249,244,238,226,213,196,179,159,141,121,103,85,69,54,42,31,23,16,11,7,4,2,1])
  else
  if (a == 14 && b == 1 && c == 1) then
    (3,1,[1,1,2,1,2,1,2,1,2,2,3,3,3,3,3,2,2,1,2,1,2,1,2,1,1])
  else
  if (a == 5 && b == 1 && c == 10) then
    (3,1,[1,1,2,2,4,5,7,9,13,17,22,26,33,38,47,53,64,71,84,91,104,111,123,129,140,145,154,157,163,163,167,163,163,156,154,145,141,129,123,111,104,91,83,71,64,54,47,38,33,26,22,16,13,9,8,5,4,2,2,1,1])
  else
  if (a == 9 && b == 2 && c == 5) then
    (3,1,[1,1,3,4,8,11,18,24,35,47,64,83,109,137,173,211,258,307,367,426,496,565,642,716,797,872,951,1022,1093,1153,1212,1255,1295,1318,1336,1336,1331,1308,1280,1237,1188,1127,1064,991,918,839,762,683,609,534,465,399,340,285,237,193,156,124,97,74,56,41,30,21,14,9,6,4,2,1])
  else
  if (a == 9 && b == 5 && c == 2) then
    (3,1,[1,1,3,5,10,15,24,34,51,71,99,131,175,224,287,357,442,535,644,759,890,1026,1174,1323,1482,1635,1792,1939,2083,2211,2330,2426,2508,2565,2602,2612,2602,2564,2507,2426,2328,2210,2081,1937,1788,1633,1476,1320,1168,1022,883,755,636,530,435,352,280,220,169,128,94,68,47,33,21,14,8,5,2,1])
  else
  if (a == 5 && b == 10 && c == 1) then
    (3,1,[1,1,3,4,8,11,17,23,33,44,59,75,96,119,147,176,210,245,285,324,367,407,450,488,527,560,591,615,635,648,655,654,647,633,614,588,558,523,486,445,404,361,320,279,241,205,172,142,115,92,72,55,41,30,22,15,10,6,4,2,1])
  else
  if (a == 1 && b == 8 && c == 8) then
    (2,3,[1,1,2,4,7,11,17,25,36,51,71,95,127,166,215,273,343,422,516,621,741,873,1020,1178,1351,1533,1724,1921,2123,2322,2522,2713,2897,3067,3226,3363,3484,3579,3650,3692,3709,3692,3650,3579,3484,3363,3226,3067,2897,2713,2522,2322,2123,1921,1724,1533,1351,1178,1020,873,741,621,516,422,343,273,215,166,127,95,71,51,36,25,17,11,7,4,2,1,1])
  else
  if (a == 12 && b == 3 && c == 3) then
    (7,0,[1,0,1,3,3,3,6,8,10,13,17,20,26,30,38,44,51,59,69,76,86,96,105,114,126,131,141,149,157,159,166,169,171,171,171,169,166,159,157,149,141,131,126,114,105,96,86,76,69,59,51,44,38,30,26,20,17,13,10,8,6,3,3,3,1,0,1])
  else
  if (a == 5 && b == 10 && c == 3) then
    (7,0,[1,0,1,3,4,5,8,13,18,24,34,44,59,75,97,121,150,184,223,266,316,371,431,495,568,639,717,798,882,962,1046,1128,1206,1279,1349,1412,1467,1511,1550,1575,1591,1594,1590,1570,1542,1504,1455,1398,1335,1264,1188,1108,1027,942,859,776,697,618,544,476,411,351,298,250,207,169,137,109,86,66,51,38,27,20,14,9,6,4,2,1,1])
  else
  if (a == 3 && b == 4 && c == 12) then
    (2,3,[1,1,3,6,11,18,30,45,68,99,140,193,264,351,462,598,765,962,1203,1480,1806,2178,2605,3080,3618,4206,4853,5552,6307,7103,7950,8826,9735,10659,11599,12528,13454,14345,15205,16010,16760,17427,18020,18511,18907,19190,19367,19418,19364,19184,18898,18498,18003,17404,16731,15977,15164,14297,13398,12465,11528,10584,9652,8737,7857,7006,6205,5449,4747,4098,3511,2976,2501,2080,1712,1392,1122,890,698,539,410,305,224,160,111,75,49,30,18,10,5,2,1])
  else
  if (a == 3 && b == 8 && c == 8) then
    (2,3,[1,1,3,6,11,19,33,52,82,125,185,267,383,533,735,996,1332,1753,2288,2941,3745,4716,5882,7260,8892,10783,12975,15482,18334,21535,25126,29087,33450,38198,43340,48840,54712,60888,67364,74075,80986,88009,95120,102200,109211,116049,122655,128913,134796,140171,145010,149218,152762,155550,157599,158821,159239,158821,157599,155550,152762,149218,145010,140171,134796,128913,122655,116049,109211,102200,95120,88009,80986,74075,67364,60888,54712,48840,43340,38198,33450,29087,25126,21535,18334,15482,12975,10783,8892,7260,5882,4716,3745,2941,2288,1753,1332,996,735,533,383,267,185,125,82,52,33,19,11,6,3,1,1])
  else
  if (a == 3 && b == 12 && c == 4) then
    (2,3,[1,1,3,6,11,19,32,49,75,111,160,224,311,418,557,729,942,1197,1508,1871,2299,2794,3362,4002,4727,5526,6410,7370,8410,9513,10690,11913,13187,14488,15812,17130,18444,19717,20947,22105,23184,24152,25015,25735,26320,26745,27017,27112,27053,26815,26422,25867,25173,24332,23382,22315,21165,19937,18663,17341,16013,14674,13356,12062,10818,9618,8491,7429,6448,5543,4727,3986,3333,2754,2253,1818,1453,1141,886,675,507,371,268,187,128,84,54,32,19,10,5,2,1])
  else
  if (a == 18 && b == 1 && c == 1) then
    (11,0,[1,0,1,0,1,0,1,0,1,0,1,1,1,1,1,1,1,1,1,0,1,0,1,0,1,0,1,0,1])
  else
  if (a == 7 && b == 1 && c == 12) then
    (11,0,[1,0,1,1,2,2,4,4,6,8,11,13,18,20,27,31,40,45,57,63,79,87,105,116,137,149,173,188,214,230,258,276,305,322,352,369,398,412,440,452,477,484,507,510,527,525,538,531,538,525,527,510,506,485,477,452,440,412,398,369,352,322,305,275,259,230,214,188,173,149,137,116,105,87,78,64,57,45,40,31,27,20,18,13,11,7,7,4,4,2,2,1,1,0,1])
  else
  if (a == 7 && b == 12 && c == 1) then
    (11,0,[1,0,2,2,4,5,9,11,17,22,31,40,54,67,88,109,137,167,206,245,297,349,413,479,558,636,730,823,928,1033,1150,1263,1388,1507,1633,1754,1878,1992,2109,2213,2314,2402,2485,2549,2609,2648,2679,2691,2693,2674,2648,2602,2547,2476,2397,2304,2206,2097,1984,1865,1744,1619,1497,1373,1253,1135,1023,914,813,716,628,545,471,402,342,287,240,198,162,131,105,83,65,50,38,28,21,15,11,7,5,3,2,1,1])
  else
  if (a == 5 && b == 8 && c == 8) then
    (2,3,[1,1,3,6,12,21,37,61,100,157,242,362,537,776,1110,1557,2160,2950,3991,5326,7041,9203,11924,15296,19465,24545,30719,38135,47010,57515,69907,84375,101210,120617,142902,168273,197045,229408,265668,305982,350614,399664,453347,511671,574774,642557,715048,792028,873412,958825,1048056,1140589,1236070,1333843,1433436,1534049,1635107,1735714,1835209,1932628,2027280,2118159,2204590,2285598,2360551,2428544,2489058,2541300,2584899,2619227,2644083,2659036,2664097,2659036,2644083,2619227,2584899,2541300,2489058,2428544,2360551,2285598,2204590,2118159,2027280,1932628,1835209,1735714,1635107,1534049,1433436,1333843,1236070,1140589,1048056,958825,873412,792028,715048,642557,574774,511671,453347,399664,350614,305982,265668,229408,197045,168273,142902,120617,101210,84375,69907,57515,47010,38135,30719,24545,19465,15296,11924,9203,7041,5326,3991,2950,2160,1557,1110,776,537,362,242,157,100,61,37,21,12,6,3,1,1])
  else (0,0,[])

def valid (a b c p k : ℕ) (l : List ℤ) : Bool :=
  let n := a+b+c+1
  let q := p^(k+1)
  decide (n ≤ 22 ∧ p ≤ 22 ∧ 1 ≤ b ∧ p.Prime ∧ q ∣ D a b c ∧ n < 3*q ∧
    (n < 2*q ∨ Nat.Coprime 2 q) ∧ small l = true ∧
    (num base c b a:ℤ) = (TripleDigits.factor n p k : ℤ) * read l)

/-- Failure to verify is charged more than the size of the entire census. -/
def score (a b c : ℕ) : ℕ :=
  if L (a+b+c+1) (num 5 c b a) = D a b c then 0 else
    let w := witness a b c
    if valid a b c w.1 w.2.1 w.2.2 then 1 else 1331

def total (f : ℕ → ℕ → ℕ → ℕ) :=
  addUp (fun i => addUp (fun j => addUp (fun k =>
    f (i+1-j-k) (j+1) (k+1)) (i+1-j)) (i+1)) 19

theorem checked : total score = 35 := by decide +kernel

theorem correct (a b c : ℕ) (hs : score a b c < 1331) :
    score a b c = if T a b c < D a b c then 1 else 0 := by
  unfold score at hs ⊢
  split
  · rename_i he
    have h := bound a b c
    rw [he] at h
    rw [ite_eq_right (not_lt.mpr (Nat.le_of_dvd (T_pos a b c) h))]
  · rename_i nh
    dsimp only
    split
    · rename_i hv
      simp only [valid,decide_eq_true_eq] at hv
      obtain ⟨hn,hp,hb,hprime,hm,hu,hc,hl,he⟩ := hv
      have hc' := TripleLoss.collapse hb hprime hm hu hc (certify hn hp hl he)
      rw [ite_eq_left hc']
    · rename_i hv
      simp [hv,nh] at hs

theorem as_sum (f : ℕ → ℕ → ℕ → ℕ) :
    total f = ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range (i+1), ∑ k ∈ Finset.range (i+1-j),
      f (i+1-j-k) (j+1) (k+1) := by simp only [total,sum_range]

theorem size : total (fun _ _ _ => 1) = 1330 := by decide +kernel

/-- n=i+4, b=j+1, c=k+1, a=n−1−b−c. -/
theorem coordinates (a b c : ℕ) :
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a+b+c+1 ≤ 22) ↔
    ∃! t : ℕ × ℕ × ℕ, t.1 < 19 ∧ t.2.1 < t.1+1 ∧ t.2.2 < t.1+1-t.2.1 ∧
      (a,b,c) = (t.1+1-t.2.1-t.2.2,t.2.1+1,t.2.2+1) := by
  constructor
  · rintro ⟨ha,hb,hc,hn⟩
    refine ⟨(a+b+c-3,b-1,c-1),?_,?_⟩
    · simp only [Prod.mk.injEq]; omega
    · rintro ⟨i,j,k⟩
      simp only [Prod.mk.injEq]; omega
  · rintro ⟨⟨i,j,k⟩,h,_⟩
    simp only [Prod.mk.injEq] at h
    omega

theorem count :
    (∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range (i+1), ∑ k ∈ Finset.range (i+1-j),
      if T (i+1-j-k) (j+1) (k+1) < D (i+1-j-k) (j+1) (k+1) then 1 else 0) = 35 := by
  have h := checked
  rw [as_sum] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => (correct _ _ _ ?_).symm
  refine lt_of_le_of_lt ?_ (show 35 < 1331 by decide)
  rw [← h]
  exact le_trans (Finset.single_le_sum (f:=fun t => score (i+1-j-t) (j+1) (t+1))
    (fun _ _ => Nat.zero_le _) hk) (le_trans (Finset.single_le_sum
    (f:=fun u => ∑ t ∈ Finset.range (i+1-u), score (i+1-u-t) (u+1) (t+1))
    (fun _ _ => Nat.zero_le _) hj) (Finset.single_le_sum
      (f:=fun v => ∑ u ∈ Finset.range (v+1), ∑ t ∈ Finset.range (v+1-u),
        score (v+1-u-t) (u+1) (t+1)) (fun _ _ => Nat.zero_le _) hi))

theorem suffix (b c : ℕ) :
    let w := Word.weak (List.replicate b false ++ List.replicate c true)
    w.length = b+c ∧ Word.cuts w = Finset.range (c+1) := by
  refine ⟨by simp [Word.weak],?_⟩
  induction b with
  | succ b ih => simpa [List.replicate_succ,Word.weak,Word.cuts] using ih
  | zero =>
    induction c with
    | zero => simp [Word.weak,Word.cuts]
    | succ c ih =>
      simpa [List.replicate_succ,Word.weak,Word.cuts,Finset.range_add_one] using
        congrArg (insert (c+1)) ih

theorem reverse (a b c : ℕ) :
    Reverse.flip (Reverse.dual (Fibres.word a b c)) = Fibres.word c b a := by
  simp [Fibres.word,Reverse.flip,Reverse.dual]

end PathPeriods.TripleCensus
