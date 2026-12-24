module

public import PathPeriods.Single
public import PathPeriods.WordFull
public import PathPeriods.TripleScreen
public import PathPeriods.ScanProof

@[expose] public section
noncomputable section

namespace PathPeriods.LongReversal
open Single

variable {a m d p j : ℕ}

theorem exact_multiple (h : d ∣ m) (hl : 0 < m) (hu : m < 2*d) : m = d := by
  obtain ⟨k,hk⟩ := h
  have hd : 0 < d := by omega
  have hk' : k < 2 := (Nat.mul_lt_mul_left hd).mp (by rw [← hk,Nat.mul_comm]; exact hu)
  have hk1 : k = 1 := by
    by_contra hne
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  simpa [hk1] using hk

theorem cutoff (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) (hp : p.Prime)
    (h : Candidate a m (p^j)) : a = 5*m+4 := by
  have hs := h.2.1
  have hd : m+1 < p^j := by omega
  have hr := ((candidate_large hm hd).mp h).2
  have he := even_of_large_prime hm hp hd hr
  have h3 := prime_base hm hp hd hr
  have hv := (hr.dvd_iff (Nat.dvd_mul_left (p^j) 2)).mpr (Nat.dvd_mul_left _ _)
  rcases prime_alternatives hm hp hv with hv|hv
  · have := exact_multiple hv (by omega) (by omega)
    omega
  · have hh := exact_multiple hv (by omega) (by omega)
    have ho : Odd (p^j) := (show Odd p by rw [h3]; decide).pow
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at he
    omega

theorem all_lengths (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) :
    T a m < D a m ↔ a = 5*m+4 ∧ ∃ k : ℕ, 2 ≤ k ∧ m = 3^k-1 := by
  constructor
  · intro h
    have hn := mt (equal_iff (a:=a) hm).mpr h.ne'
    obtain ⟨p,j,hp,_,hc⟩ := not_not.mp hn
    obtain rfl := cutoff hm ha hp hc
    obtain ⟨_,k,hk,he,_⟩ := (sharp_iff hm hp).mp hc
    exact ⟨rfl,k,hk,he⟩
  · rintro ⟨rfl,k,hk,rfl⟩
    rw [sharp_lcm k hk]
    have := T_pos (5*(3^k-1)+4) (3^k-1)
    omega

theorem ratio (hm : 3 ≤ m) (ha : 2*m+2 ≤ a) (h : T a m < D a m) :
    D a m = 3*T a m := by
  obtain ⟨rfl,k,hk,rfl⟩ := (all_lengths hm ha).mp h
  exact sharp_lcm k hk

theorem scan (hm : 3 ≤ m) (hu : m ≤ 36) (ha : 2*m+2 ≤ a) :
    T a m < D a m ↔ (m = 8 ∧ a = 44) ∨ (m = 26 ∧ a = 134) := by
  rw [all_lengths hm ha]
  constructor
  · rintro ⟨rfl,k,hk,rfl⟩
    have hl : k < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < 3 by decide) h
      omega
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl <;> decide
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨rfl,2,le_rfl,rfl⟩
    · exact ⟨rfl,3,by decide,rfl⟩

end PathPeriods.LongReversal

namespace PathPeriods.PoleOutput
open Polynomial Word Poles SingleGaussian

def last : W := [(false,false)]

theorem cancel (a : ℕ) : P a last * Poles.factor ℂ 1 = Poles.factor ℂ (a+1) := by
  have h := block_product (a+1) 1
  simp [Q] at h
  simp only [last,P,List.length_nil,zero_add,Bool.not_false,Bool.toNat_true,
    mul_one,sub_mul,h]
  unfold Poles.factor
  rw [pow_succ X (a+1),pow_one]
  ring

def den (a : ℕ) := Q ℂ a * Poles.factor ℂ 1 * Poles.factor ℂ (a+2)

theorem expansion (a : ℕ) : P a last * den a = 1 * Q ℂ (a+last.length+1) := by
  rw [show last.length = 1 by rfl,one_mul,Q_step,Q_step,den,← cancel a]
  ac_rfl

theorem all_orders {a d : ℕ} (hd : 0 < d) (ha : d ≤ a) : WordFull.hit a last d := by
  let z := Complex.exp (2 * Real.pi * Complex.I / d)
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hn : den a ≠ 0 := mul_ne_zero
    (mul_ne_zero (Q_ne_zero a) (factor_ne_zero (by decide))) (factor_ne_zero (by omega))
  have hr := WordTest.same_pole (expansion a) (WordSeries.nonzero a last) hn z
  unfold den at hn hr
  rw [rootMultiplicity_mul hn,
    rootMultiplicity_mul (mul_ne_zero (Q_ne_zero a) (factor_ne_zero (by decide : 0 < (1:ℕ)))),
    Q_mult hd hz,Q_mult hd hz,rootMultiplicity_eq_zero (show ¬ IsRoot (1:ℂ[X]) z by simp [IsRoot.def])] at hr
  rw [← WordFull.pole_iff hd hz, Q_mult hd hz]
  have := Nat.div_pos ha hd
  omega

/-- Any list containing each pole order has exponentially many entries on
a family of inputs whose binary prefix lengths are k+1 bits. -/
theorem exponential (k : ℕ) (l : List ℕ) (h : ∀ d, WordFull.hit (2^k) last d → d ∈ l) :
    Nat.log 2 (2^k) + 1 = k+1 ∧ 2^k ≤ l.length := by
  have hsub : Finset.Icc 1 (2^k) ⊆ l.toFinset := by
    intro d hd
    exact List.mem_toFinset.mpr (h d (all_orders (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2))
  have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le l)
  exact ⟨by rw [Nat.log_pow (by decide : 1 < 2)], by simpa using hle⟩

end PathPeriods.PoleOutput

namespace PathPeriods.SieveFallback
open Polynomial TripleValue TripleScreen Word WordFull
open scoped Classical

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def orders : List (ℕ × ℕ) :=
  [(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,1),
    (3,2),(3,3),(3,4),(3,5),(5,1),(5,2),(5,3),(7,1),(7,2),
    (7,3),(11,1),(11,2),(13,1),(13,2),(17,1),(17,2),(19,1),(23,1),
    (29,1),(31,1),(37,1),(41,1),(43,1),(47,1),(53,1),(59,1),(61,1),
    (67,1),(71,1),(73,1),(79,1),(83,1),(89,1),(97,1),(101,1),(103,1),
    (107,1),(109,1),(113,1),(127,1),(131,1),(137,1),(139,1),(149,1),(151,1),
    (157,1),(163,1),(167,1),(173,1),(179,1),(181,1),(191,1),(193,1),(197,1),
    (199,1),(211,1),(223,1),(227,1),(229,1),(233,1),(239,1),(241,1),(251,1),
    (257,1),(263,1),(269,1),(271,1),(277,1),(281,1),(283,1),(293,1),(307,1),
    (311,1),(313,1),(317,1),(331,1),(337,1),(347,1),(349,1),(353,1)]

def samples : List (ℕ × List Bool) :=
  [(137,[false,false,false,false,false,false,false,true,true,true,true]),
    (91,[false,true,false,true,true,false,false,false,false,true,false,false,false,false,true,false]),
    (219,[false,true,false,false,false,false,true,true,true,false,false,true,false,true,false,false]),
    (124,[false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false]),
    (318,[false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (20,[false,true,true,true,true,true]),
    (14,[false,true,true,true,false,false]),
    (14,[false,true,false,true,false,false]),
    (32,[false,true,true,true,true,true,true,true,true,true]),
    (26,[false,true,true,true,true,true,true,true,false,false]),
    (29,[false,true,true,true,true,true,true,true,true,true,true,true,true]),
    (38,[false,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (53,[false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,false]),
    (56,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (50,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (53,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (68,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (65,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (80,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (74,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (77,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (92,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]),
    (86,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]),
    (89,[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true])]

def val : ℕ → List Bool → ℕ
  | _,[] => 1
  | a,true::w => val (a+1) w
  | a,false::w => g 2 (a+1) (w.length+1)*val 0 w - 2^(a+1)*val (a+1) w

def probe (n v p e : ℕ) :=
  let d := p^e
  if d ≤ n ∧ v % ((phi 2 p e)^(n/d)) ≠ 0 then d else 1

def lower (n v : ℕ) :=
  orders.foldl (fun k t => Nat.lcm k (probe n v t.1 t.2)) 1

def side (A : ℕ) (a : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev => (A % (k+1) == 0) && prev) a

def suff (n A : ℕ) : List Bool → Bool
  | [] => A % n == 0
  | false::w => suff n A w
  | true::w => (A % (n-(w.length+1)) == 0) && suff n A w

def checked (a : ℕ) (w : List Bool) :=
  let n := a+w.length+1
  let A := lower n (val a w)
  decide (w.length+1 < a) && side A a && suff n A w

theorem phi_two (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) :
    ((phi 2 p e : ℕ):ℤ) = (cyclotomic (p^e) ℤ).eval 2 := by
  cases e with
  | zero => omega
  | succ k =>
    have : Fact p.Prime := ⟨hp⟩
    have h := congrArg (Polynomial.eval (2:ℤ)) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k)
    simp only [eval_mul,eval_sub,eval_pow,eval_X,Polynomial.eval_one] at h
    have hu (j : ℕ) : 1 < 2^(p^j) := one_lt_pow₀ (by decide) (pow_ne_zero _ hp.ne_zero)
    rw [phi, Nat.succ_sub_one,Int.natCast_ediv, Int.natCast_sub (hu _).le,
      Int.natCast_sub (hu _).le]
    push_cast
    rw [← h,Int.mul_ediv_cancel]
    have := hu k
    exact (sub_pos.mpr (show (1:ℤ) < 2^(p^k) by exact_mod_cast this)).ne'

theorem actual (a : ℕ) (w : List Bool) :
    (WordPoly.PZ a (Word.weak w)).eval (2:ℤ) = (val a w:ℤ) := by
  induction w generalizing a with
  | nil => simp [Word.weak,WordPoly.PZ,val]
  | cons t w ih =>
    rw [show Word.weak (t::w) = (t,false)::Word.weak w by rfl]
    cases t with
    | true => simp [WordPoly.PZ,val,ih]
    | false =>
      have hx : 0 ≤ (WordPoly.PZ a ((false,false)::Word.weak w)).eval (2:ℤ) := by
        obtain ⟨ι,s,f,_,he⟩ := as_sum (prepend a ((false,false)::Word.weak w))
        rw [leading,zero_add] at he
        rw [he,eval_finsetSum]
        exact Finset.sum_nonneg (fun _ _ => by rw [eval_pow,eval_X]; positivity)
      have hlen : (Word.weak w).length = w.length := by simp [Word.weak]
      have he : (WordPoly.PZ a ((false,false)::Word.weak w)).eval (2:ℤ) =
          ((g 2 (a+1) (w.length+1) * val 0 w:ℕ):ℤ) - ((2^(a+1) * val (a+1) w:ℕ):ℤ) := by
        rw [WordPoly.PZ,hlen,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,ih,ih]
        simpa using congrArg (fun t : ℤ => t * (val 0 w:ℤ) - (2:ℤ)^(a+1) * (val (a+1) w:ℤ))
          (gaussian (show 1 < 2 by decide) (a+1) (w.length+1))
      rw [he] at hx
      rw [he,val,Int.natCast_sub (by omega)]

theorem probe_dvd (a : ℕ) (s : List Bool) (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    probe (a+s.length+1) (val a s) p e ∣ T a (Word.weak s) := by
  unfold probe
  dsimp only
  split
  · rename_i hh
    let d := p^e
    have hd : 0 < d := pow_pos hp.pos e
    have hz := Complex.isPrimitiveRoot_exp d hd.ne'
    apply WordValuation.hit_dvd hd
    rw [← WordFull.pole_iff hd hz,Poles.Q_mult hd hz,
      show (Word.weak s).length = s.length by simp [Word.weak]]
    by_contra! hc
    have h := multiple hd hz ((a+s.length+1)/d) (WordPoly.PZ a (Word.weak s))
      (by rw [WordPoly.map_PZ];exact WordSeries.nonzero _ _)
      (by rw [WordPoly.map_PZ];exact hc)
    obtain ⟨f,hf⟩ := h
    have hv : (cyclotomic d ℤ).eval 2 ^ ((a+s.length+1)/d) ∣ (val a s:ℤ) := by
      rw [← actual,hf,eval_mul,eval_pow]
      exact dvd_mul_right _ _
    unfold d at hv
    rw [← phi_two p e hp he,← Int.natCast_pow,Int.natCast_dvd_natCast] at hv
    exact hh.2 (Nat.mod_eq_zero_of_dvd hv)
  · exact one_dvd _

theorem primes : orders.all (fun t => decide (t.1.Prime ∧ 0 < t.2)) = true := by decide +kernel

theorem bound (a : ℕ) (s : List Bool) :
    lower (a+s.length+1) (val a s) ∣ T a (Word.weak s) := by
  have ht := List.all_eq_true.mp primes
  suffices ∀ (l : List (ℕ × ℕ)) (k : ℕ), l ⊆ orders → k ∣ T a (Word.weak s) →
      l.foldl (fun i t => Nat.lcm i (probe (a+s.length+1) (val a s) t.1 t.2)) k ∣
        T a (Word.weak s) from this orders 1 (by simp) (one_dvd _)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons t l ih =>
    intro k hl hk
    have hp := of_decide_eq_true (ht t (hl (List.mem_cons_self ..)))
    exact ih _ (fun _ he => hl (List.mem_cons_of_mem _ he))
      (Nat.lcm_dvd hk (probe_dvd a s _ _ hp.1 hp.2))

theorem cover_prefix {A a : ℕ} (h : side A a) (d : ℕ) (hd : 0 < d) (ha : d ≤ a) : d ∣ A := by
  induction a with
  | zero => omega
  | succ a ih =>
    change ((A % (a+1) == 0) && side A a) = true at h
    rw [Bool.and_eq_true,beq_iff_eq] at h
    rcases ha.eq_or_lt with he|he
    · exact he.symm ▸ Nat.dvd_of_mod_eq_zero h.1
    exact ih h.2 (by omega)

theorem cuts_dvd {A n : ℕ} {s : List Bool} (h : suff n A s) (j : ℕ)
    (hj : j ∈ cuts (Word.weak s)) : n-j ∣ A := by
  induction s with
  | nil =>
    simp [Word.weak,cuts] at hj
    subst j
    rw [Nat.sub_zero]
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
  | cons b s ih =>
    cases b
    · exact ih h (by simpa [Word.weak,cuts] using hj)
    · rw [suff,Bool.and_eq_true,beq_iff_eq] at h
      simp only [Word.weak,List.map_cons,cuts,List.length_map,Finset.mem_insert] at hj
      rcases hj with rfl|hj
      · exact Nat.dvd_of_mod_eq_zero h.1
      exact ih h.2 hj

theorem sound {a : ℕ} {s : List Bool} (h : checked a s) :
    T a (Word.weak s) = Word.D (signs a (Word.weak s)) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw : (Word.weak s).length = s.length := by simp [Word.weak]
  have ha : (Word.weak s).length+1 < a := by rw [hw]; exact h.1.1
  apply Nat.dvd_antisymm (T_dvd_D _ _)
  rw [← Nat.factorization_prime_le_iff_dvd (WordGeometry.D_pos _).ne' (T_pos _ _).ne']
  intro p hp
  let e := (Word.D (signs a (Word.weak s))).factorization p
  change e ≤ _
  by_cases he : 0 < e
  · apply (hp.pow_dvd_iff_le_factorization (T_pos _ _).ne').mp
    refine dvd_trans ?_ (bound a s)
    by_cases hl : p^e ≤ a
    · exact cover_prefix h.1.2 _ (pow_pos hp.pos _) hl
    have hd : p^e ∣ Word.D (signs a (Word.weak s)) := Nat.ordProj_dvd _ _
    obtain ⟨j,hj,hj'⟩ := ScanProof.large_power ha hp he hd (by omega)
    rw [hw] at hj'
    rw [show p^e = a+s.length+1-j by omega]
    exact cuts_dvd h.2 _ hj
  · omega

theorem kernel : samples.all (fun t => checked t.1 t.2) = true := by decide +kernel

theorem fallback (a : ℕ) (s : List Bool) (h : (a,s) ∈ samples) :
    T a (Word.weak s) = Word.D (signs a (Word.weak s)) :=
  sound (List.all_eq_true.mp kernel (a,s) h)

end PathPeriods.SieveFallback
