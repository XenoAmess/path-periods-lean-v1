module

public import PathPeriods.BitInput

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open Word BinaryPrefix

theorem correct (test : ℕ → Bool) (ok : ∀ d, test d = true ↔ d.Prime) (x : Input) :
    ratio x = if test (query x) then query x else fallback x := by
  have cls := WordClassification.weak_case x.v
  have len : (weak (suffix x)).length = m x := by simp [weak,m]
  have hm : 0 < m x := Nat.succ_pos _
  have no : ¬test 1 = true := mt (ok 1).mp Nat.not_prime_one
  by_cases h : long x
  · rw [fallback,ite_eq_left h]
    have ha : 6*m x^2 ≤ x.a := h
    by_cases e : shape x
    · have le : 2*((weak (suffix x)).length+1) ≤ x.a := by rw [len]; nlinarith
      obtain ⟨_,yes,neg⟩ := cls.exceptional e x.a le
      change ∀ p i : ℕ, Nat.Prime p → 0 < i → x.a+(weak (suffix x)).length+1 =
        2*p^i-1 → ratio x = p at yes
      change (¬∃ p i : ℕ, Nat.Prime p ∧ 0 < i ∧ x.a+(weak (suffix x)).length+1 =
        2*p^i-1) → ratio x = 1 at neg
      rw [len] at yes neg
      let d := total x/2
      have hd : 1 < d := by
        have h6 : 6 ≤ 6*m x^2 := by nlinarith
        unfold d total
        omega
      by_cases parity : total x % 2 = 0
      · rw [query,ite_eq_left (show active x from ⟨h,e,parity⟩)]
        change ratio x = if test (base d) then base d else 1
        split
        · rename_i ht
          obtain ⟨i,_,_,he⟩ := maximal hd
          apply yes _ _ ((ok _).mp ht) i
          rw [he]
          unfold d
          unfold total at parity ⊢
          omega
        · rename_i ht
          apply neg
          rintro ⟨p,i,hp,hi,he⟩
          apply ht
          apply (ok _).mpr
          exact (prime_test hd).mpr ⟨p,i,hp,hi,by unfold d total; omega⟩
      · rw [query,ite_eq_right (fun hh : active x => parity hh.2.2),ite_eq_right no]
        apply neg
        rintro ⟨p,i,_,_,he⟩
        unfold total at parity
        omega
    · have ht : WordFull.T x.a (weak (suffix x)) = D (WordFull.signs x.a (weak (suffix x))) :=
        (cls.stable e).1 x.a (by change 6*(weak (suffix x)).length^2 ≤ x.a; rw [len]; exact ha)
      rw [query,ite_eq_right (fun he : active x => e he.2.1),ite_eq_right no,ratio,← ht]
      exact Nat.div_self (WordFull.T_pos ..)
  · rw [query,ite_eq_right (fun he : active x => h he.1),ite_eq_right no,
      fallback,ite_eq_right h]

theorem query_width : Width data query := by
  obtain ⟨_,hp,h⟩ := all_bits
  refine ⟨_,hp,fun (x : Input) => ?_⟩
  unfold query
  split
  · rename_i e
    have ha : 6*m x^2 ≤ x.a := e.1
    have hm : 0 < m x := Nat.succ_pos _
    have hd : 1 < total x/2 := by
      have h6 : 6 ≤ 6*m x^2 := by nlinarith
      unfold total
      omega
    obtain ⟨hi,_,_,he⟩ := maximal hd
    apply le_trans _ (h x)
    apply le_trans _ (Nat.div_le_self _ 2)
    exact (Nat.le_self_pow hi.ne' _).trans he.le
  · exact Nat.one_le_two_pow

theorem back_width : Width data fallback := by
  obtain ⟨_,hp,h⟩ := ((Small.lit data 6).mul (signs.bound.mul signs.bound)).add signs.bn
  refine ⟨_,hp.mul hp,fun (x : Input) => ?_⟩
  unfold fallback
  split
  · exact Nat.one_le_two_pow
  · rename_i he
    let s := WordFull.signs x.a (weak (suffix x))
    have ha : x.a < 6*((suffix x).length*(suffix x).length) := by
      simpa only [long,m,pow_two,not_le] using he
    have hb : s.length+1 ≤ 6*((suffix x).length*(suffix x).length)+n (suffix x) := by
      simp only [s,WordFull.signs,prepend,weak,List.length_map,List.length_append,
        List.length_replicate,n]
      omega
    have hd : D s ∣ (s.length+1).factorial :=
      One.fold_dvd_iff.mpr fun _ h₁ h₂ _ => Nat.dvd_factorial h₁ h₂
    apply (Nat.div_le_self (D s) _).trans
    apply (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans
    apply (Nat.factorial_le_pow _).trans
    rw [pow_mul]
    have hl := hb.trans (h x)
    exact (Nat.pow_le_pow_left (hl.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) hl)

/-- A uniform reduction with one Boolean answer and a polynomial bit budget
for both the queried integer and the alternative output. -/
theorem verifyR_reduction :
    ∃ (q b : Input → ℕ) (p : ℕ → ℕ), Rate p ∧
      (∃ u v, Run data q u ∧ Run data b v ∧ ∀ n, u n + v n ≤ p n) ∧
      Width data q ∧ Width data b ∧
      ∀ test : ℕ → Bool, (∀ d, test d = true ↔ d.Prime) → ∀ x : Input,
        ratio x = if test (q x) then q x else b x := by
  obtain ⟨u,hu⟩ := ask
  obtain ⟨v,hv⟩ := small_case
  exact ⟨query,fallback,_,(polynomial hu).add (polynomial hv),
    ⟨u,v,hu,hv,fun _ => le_rfl⟩,query_width,back_width,correct⟩

end PathPeriods.BitModel
