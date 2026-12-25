module

public import PathPeriods.BatchDivisor

@[expose] public section
noncomputable section

namespace PathPeriods.PathBatch
open Word WordFull SearchIndex SearchRegion

set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

def powers : List (ℕ × ℕ) :=
  [(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,1),
    (3,2),(3,3),(3,4),(3,5),(5,1),(5,2),(5,3),(7,1),(7,2),(7,3),
    (11,1),(11,2),(13,1),(13,2),(17,1),(17,2),(19,1),(19,2),(23,1),(23,2),
    (29,1),(31,1),(37,1),(41,1),(43,1),(47,1),(53,1),(59,1),(61,1),(67,1),
    (71,1),(73,1),(79,1),(83,1),(89,1),(97,1),(101,1),(103,1),(107,1),(109,1),
    (113,1),(127,1),(131,1),(137,1),(139,1),(149,1),(151,1),(157,1),(163,1),(167,1),
    (173,1),(179,1),(181,1),(191,1),(193,1),(197,1),(199,1),(211,1),(223,1),(227,1),
    (229,1),(233,1),(239,1),(241,1),(251,1),(257,1),(263,1),(269,1),(271,1),(277,1),
    (281,1),(283,1),(293,1),(307,1),(311,1),(313,1),(317,1),(331,1),(337,1),(347,1),
    (349,1),(353,1),(359,1),(367,1),(373,1),(379,1),(383,1),(389,1),(397,1),(401,1),
    (409,1),(419,1),(421,1),(431,1),(433,1),(439,1),(443,1),(449,1),(457,1),(461,1),
    (463,1),(467,1),(479,1),(487,1),(491,1),(499,1),(503,1),(509,1),(521,1),(523,1),
    (541,1)]

def possible (p : ℕ) := decide (2 ≤ p) && (List.range 22).all (fun i =>
  decide (p ≤ i+2 ∨ p%(i+2) ≠ 0))

def rangeTest (p : ℕ) :=
  if possible p then (List.range 10).all (fun e =>
    decide (0 < e ∧ p^e ≤ 541) == false || (p,e) ∈ powers) else true

theorem complete : (List.range 542).all rangeTest = true := by decide +kernel

theorem covered {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hu : p^e ≤ 541) :
    (p,e) ∈ powers := by
  have h := Nat.le_self_pow he.ne' p
  have he' : e < 10 := by
    by_contra! h'
    have hl := (Nat.pow_le_pow_left hp.two_le 10).trans
      (Nat.pow_le_pow_right hp.pos h')
    omega
  have r := List.all_eq_true.mp complete p (List.mem_range.mpr (by omega))
  have hpos : possible p = true := by
    rw [possible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨hp.two_le,fun i _ => decide_eq_true ?_⟩
    by_cases hi : p ≤ i+2
    · exact Or.inl hi
    right
    intro heq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero heq) with h|h <;> omega
  rw [rangeTest,ite_eq_left hpos] at r
  have s := List.all_eq_true.mp r e (List.mem_range.mpr he')
  simpa [he,hu] using s

def selected (a m : ℕ) (t : ℕ × ℕ) :=
  let q := t.1^t.2
  decide (q ≤ a+m+1 ∧ a < q*t.1 ∧ q ≠ a+1)

def targets (a m : ℕ) := powers.filter (selected a m)

def passes (a m : ℕ) (t : Tree) : Bool := (targets a m).all fun pe =>
    batch 2 a m t pe.1 pe.2 || batch 5 a m t pe.1 pe.2

theorem cut_entry {v : List Bool} {j : ℕ} (h : j ∈ cuts (Word.weak v)) (hj : 0 < j) :
    j ≤ v.length ∧ v[v.length-j]? = some true := by
  induction v with
  | nil =>
    simp [Word.weak,cuts] at h
    omega
  | cons b v ih =>
    have rest (hh : j ∈ cuts (Word.weak v)) :
        j ≤ (b::v).length ∧ (b::v)[(b::v).length-j]? = some true := by
      obtain ⟨hl,he⟩ := ih hh
      rw [List.length_cons,show v.length+1-j = v.length-j+1 by omega]
      exact ⟨by omega,he⟩
    cases b with
    | false => exact rest h
    | true =>
      rw [show Word.weak (true::v) = (true,false)::Word.weak v from rfl,cuts,
          show (Word.weak v).length=v.length by simp [Word.weak]] at h
      rcases Finset.mem_insert.mp h with rfl|h
      · simp
      exact rest h

theorem period {t : Tree} {v : List Bool} {m a : ℕ}
    (ht : Same t m) (hv : v ∈ words t)
    (ha : m+2 < a) (hn : a+(m+1)+1 ≤ 541) (hs : v ≠ mono (m+1)) (hk : v ≠ skip (m+1))
    (ok : passes a (m+1) t = true) :
    T a (Word.weak (false::v)) = Word.D (signs a (Word.weak (false::v))) := by
  let w := Word.weak (false::v)
  have len := ht v hv
  have hw : w.length = m+1 := by simp [w,Word.weak,len]
  have hl : w.length+1 < a := by omega
  apply Nat.dvd_antisymm (T_dvd_D _ _)
  rw [← Nat.factorization_prime_le_iff_dvd (WordGeometry.D_pos _).ne' (T_pos _ _).ne']
  intro p hp
  let e := (Word.D (signs a w)).factorization p
  change e ≤ (T a w).factorization p
  by_cases he : 0 < e
  · apply (hp.pow_dvd_iff_le_factorization (T_pos _ _).ne').mp
    have hd : p^e ∣ Word.D (signs a w) := Nat.ordProj_dvd _ _
    have hmax : a < p^e*p := by
      by_contra! h
      rw [← pow_succ] at h
      have hu := WordGeometry.size_dvd_D (ScanProof.prefix_size w (pow_pos hp.pos _) h)
      have hh : e+1 ≤ e := (hp.pow_dvd_iff_le_factorization (WordGeometry.D_pos _).ne').mp hu
      omega
    have hc : p^e ≤ a+(m+1)+1 ∧ p^e ≠ a+1 ∧ needed a (m+1) (p^e) v := by
      by_cases h : p^e ≤ a
      · exact ⟨by omega,by omega,Or.inl h⟩
      obtain ⟨j,hj,heq⟩ := ScanProof.large_power hl hp he hd (by omega)
      cases Nat.eq_zero_or_pos j with
      | inl hz => exact ⟨by omega,by omega,Or.inr (Or.inl (by omega))⟩
      | inr hj' =>
        have he := cut_entry (v:=v) hj hj'
        refine ⟨by omega,by omega,Or.inr (Or.inr ⟨by omega,?_⟩)⟩
        rw [show p^e-a-2 = v.length-j by omega]
        exact he.2
    have hi : (p,e) ∈ targets a (m+1) := by
      rw [targets,List.mem_filter]
      exact ⟨covered hp he (hc.1.trans hn),decide_eq_true ⟨hc.1,hmax,hc.2.1⟩⟩
    have htst := List.all_eq_true.mp ok (p,e) hi
    rcases Bool.or_eq_true_iff.mp htst with h|h
    · exact WordSample.retain (by decide : 1 < 2) a _ _ _ hp (SieveFallback.phi_two p e hp he)
        (checked ht hv (by decide) (by decide) hs hk hc.2.2 h)
    · exact WordSample.retain (by decide : 1 < 5) a _ _ _ hp (TripleScreen.phi_eval p e hp he)
        (checked ht hv (by decide) (by decide) hs hk hc.2.2 h)
  · omega

end PathPeriods.PathBatch
