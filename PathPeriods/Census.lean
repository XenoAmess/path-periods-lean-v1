module

public import PathPeriods.GaussianTotal
public import PathPeriods.MarkedTotal

@[expose] public section
noncomputable section

namespace PathPeriods.Census
open Polynomial SingleGaussian GaussianTotal GaussianCensus MarkedCensus WordField Word

def atRoot (M r K d : ℕ) :=
  rootMultiplicity (Complex.exp (2*Real.pi*Complex.I/d)) (G M r - X^K)

def count (f : ℕ → ℕ → ℕ → ℕ → ℕ) (test : ℕ → Bool) :=
  ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range (i+1),
    ∑ k ∈ Finset.range ((i+1)*(j+1)+4), ∑ a ∈ Finset.range (i+1+(j+1)+3),
      (test (f (i+1) (j+1) k (a+1))).toNat

theorem histogram (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ M r K d, 1 ≤ M → M ≤ 12 → 1 ≤ r → r ≤ M → K ≤ M*r+3 →
      1 ≤ d → d ≤ M+r+3 → f M r K d = order M r K d) :
    count f (fun _ => true) = 71877 ∧ count f (fun t => t == 1) = 784 ∧
      count f (fun t => t == 2) = 14 := by
  exact ⟨(interpretation (fun _ => true) f h).symm.trans GaussianTotal.cases,
    (interpretation (fun t => t == 1) f h).symm.trans singles,
    (interpretation (fun t => t == 2) f h).symm.trans doubles⟩

theorem roots :
    count atRoot (fun _ => true) = 71877 ∧ count atRoot (fun t => t == 1) = 784 ∧
      count atRoot (fun t => t == 2) = 14 := by
  apply histogram
  intro M r K d _ _ hr hm _ hd _
  exact exact_order hr hm hd (Complex.isPrimitiveRoot_exp d (by omega)) K

theorem division_counts (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ M r K d, 1 ≤ M → M ≤ 12 → 1 ≤ r → r ≤ M → K ≤ M*r+3 →
      1 ≤ d → d ≤ M+r+3 → ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G M r - X^K ∧
        CyclotomicDivision.stops d p (f M r K d)) :
    count f (fun _ => true) = 71877 ∧ count f (fun t => t == 1) = 784 ∧
      count f (fun t => t == 2) = 14 := by
  apply histogram
  intro M r K d hl hu hr hm hk hd hb
  obtain ⟨p,hp,hh⟩ := h M r K d hl hu hr hm hk hd hb
  exact ((division hr hm hd K p hp _).mp hh).symm

theorem termination (M r K d : ℕ) (hr : 0 < r) (hm : r ≤ M) (hd : 0 < d) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℂ) = G M r - X^K ∧
      CyclotomicDivision.stops d p (order M r K d) := by
  obtain ⟨p,hp⟩ := SingleConjugate.rational_G M r
  have hh : (p-X^K).map (algebraMap ℚ ℂ) = G M r - X^K := by
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,hp]
  exact ⟨_,hh,(division hr hm hd K _ hh _).mpr rfl⟩

theorem marked :
    ∃ s l : List W, s.Nodup ∧ l.Nodup ∧ s.length = 10922 ∧ l.length = 152 ∧
      (∀ w : W, w ∈ s ↔ ∃ b v, v.length < 7 ∧ w = (false,b)::v) ∧
      (∀ w : W, w ∈ l ↔ w ∈ s ∧ ∃ t : ℤ, (H w).eval (q^t) = 0) ∧
      ∀ w ∈ s, ∀ t : ℤ, (H w).eval (q^t) = 0 →
        t = -1 ∧ rootMultiplicity (q^t) (H w) = 1 := by
  obtain ⟨l,hl,hn,hr⟩ := MarkedTotal.roots
  exact ⟨rows 7,l,nodup _,hl,MarkedTotal.total.1,hn,mem _,hr,
    fun _ hw t he => simple_root hw t he⟩

end PathPeriods.Census
