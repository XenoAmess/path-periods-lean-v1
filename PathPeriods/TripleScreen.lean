module

public import PathPeriods.TripleValue
public import PathPeriods.WordValuation
public import PathPeriods.WordCyclo

@[expose] public section
noncomputable section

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
