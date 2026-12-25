module

public import PathPeriods.Packed

@[expose] public section
noncomputable section

namespace PathPeriods.WordSample
open Word WordFull Polynomial TripleValue ThreeNumerator TripleScreen
def V (x : ℕ) : ℕ → List Bool → ℕ
  | _,[] => 1
  | a,true::w => V x (a+1) w
  | a,false::w => g x (a+1) (w.length+1)*V x 0 w - x^(a+1)*V x (a+1) w


theorem actual {x : ℕ} (hx' : 1 < x) (a : ℕ) (w : List Bool) :
    (WordPoly.PZ a (Word.weak w)).eval (x:ℤ) = (V x a w:ℤ) := by
  induction w generalizing a with
  | nil => simp [Word.weak,WordPoly.PZ,V]
  | cons t w ih =>
    rw [show Word.weak (t::w) = (t,false)::Word.weak w by rfl]
    cases t with
    | true => simp [WordPoly.PZ,V,ih]
    | false =>
      have hx : 0 ≤ (WordPoly.PZ a ((false,false)::Word.weak w)).eval (x:ℤ) := by
        obtain ⟨ι,s,f,_,he⟩ := as_sum (prepend a ((false,false)::Word.weak w))
        rw [leading,zero_add] at he
        rw [he,eval_finsetSum]
        exact Finset.sum_nonneg (fun _ _ => by rw [eval_pow,eval_X]; positivity)
      have hlen : (Word.weak w).length = w.length := by simp [Word.weak]
      have he : (WordPoly.PZ a ((false,false)::Word.weak w)).eval (x:ℤ) =
          ((g x (a+1) (w.length+1) * V x 0 w:ℕ):ℤ) - ((x^(a+1) * V x (a+1) w:ℕ):ℤ) := by
        rw [WordPoly.PZ,hlen,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,ih,ih]
        simpa using congrArg (fun t : ℤ => t * (V x 0 w:ℤ) - (x:ℤ)^(a+1) * (V x (a+1) w:ℤ))
          (gaussian hx' (a+1) (w.length+1))
      rw [he] at hx
      rw [he,V,Int.natCast_sub (by omega)]


theorem subtract {x : ℕ} (hx : 1 < x) (a : ℕ) (v : List Bool) :
    x^(a+1)*V x (a+1) v ≤ g x (a+1) (v.length+1)*V x 0 v := by
  have e := actual hx a (false::v)
  have hl : (Word.weak v).length = v.length := by simp [Word.weak]
  rw [show Word.weak (false::v) = (false,false)::Word.weak v from rfl,
    WordPoly.PZ,hl,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,actual hx,actual hx,
    gaussian hx] at e
  simp only [Bool.not_false,Bool.toNat_true,mul_one] at e
  have : (x:ℤ)^(a+1)*V x (a+1) v ≤ (g x (a+1) (v.length+1):ℤ)*V x 0 v := by omega
  exact_mod_cast this

theorem g_limit {x : ℕ} (hx : 1 < x) (i j : ℕ) : g x i j ≤ x^((i+1)*j) := by
  have left : ∀ k, g x 0 k = 1 := by
    intro k
    have h := gaussian hx 0 k
    simp [GZ] at h
    omega
  induction i generalizing j with
  | zero => rw [left];exact Nat.one_le_pow _ _ (by omega)
  | succ i hi =>
    induction j with
    | zero =>
      have h := gaussian hx (i+1) 0
      simp [GZ] at h
      simp
      omega
    | succ j hj =>
      have h := gaussian hx (i+1) (j+1)
      rw [GZ,eval_add,eval_mul,eval_X_pow,gaussian hx,gaussian hx] at h
      have e : g x (i+1) (j+1) = g x i (j+1)+x^(i+1)*g x (i+1) j := by
        exact_mod_cast h.symm
      rw [e,show (i+1+1)*(j+1) = (i+1+(i+1+1)*j)+1 by ring,pow_succ x (i+1+(i+1+1)*j)]
      apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ x from hx))
      rw [mul_two]
      apply Nat.add_le_add
      · exact (hi _).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
      · rw [pow_add x (i+1) ((i+1+1)*j)]
        exact Nat.mul_le_mul_left _ hj

theorem limit {x : ℕ} (hx : 1 < x) (a : ℕ) (v : List Bool) :
    V x a v ≤ x^(v.length*(a+v.length+1)) := by
  induction v generalizing a with
  | nil => simp [V]
  | cons b v ih =>
    rw [List.length_cons]
    cases b with
    | true =>
      rw [V]
      apply (ih (a+1)).trans
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    | false =>
      rw [V]
      apply (Nat.sub_le ..).trans
      apply (Nat.mul_le_mul (g_limit hx _ _) (ih 0)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem retain {x : ℕ} (hx : 1 < x) (a : ℕ) (s : List Bool) (p e : ℕ) (hp : p.Prime)
    (hphi : (phi x p e : ℤ) = (cyclotomic (p^e) ℤ).eval (x:ℤ))
    (h : ¬(phi x p e)^((a+s.length+1)/(p^e)) ∣ V x a s) :
    p^e ∣ T a (Word.weak s) := by
  let d := p^e
  have hd : 0 < d := pow_pos hp.pos e
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  apply WordValuation.hit_dvd hd
  rw [← WordFull.pole_iff hd hz,Poles.Q_mult hd hz,
    show (Word.weak s).length = s.length by simp [Word.weak]]
  by_contra! hc
  obtain ⟨f,hf⟩ := multiple hd hz ((a+s.length+1)/d) (WordPoly.PZ a (Word.weak s))
    (by rw [WordPoly.map_PZ];exact WordSeries.nonzero _ _)
    (by rw [WordPoly.map_PZ];exact hc)
  apply h
  rw [← Int.natCast_dvd_natCast,← actual hx,Int.natCast_pow,hphi,hf,eval_mul,eval_pow]
  exact dvd_mul_right _ _

end PathPeriods.WordSample
