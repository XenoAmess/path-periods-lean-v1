module

public import PathPeriods.Word

@[expose] public section

noncomputable section

namespace PathPeriods.WordCount

open Word
open scoped Classical

private theorem fits_length {w : W} {l : List ℕ} (h : Fits w l) :
    l.length = w.length + 1 := by
  induction w generalizing l with
  | nil =>
    match l with
    | [] | _ :: _ :: _ => contradiction
    | [_] => rfl
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    match l with
    | [] | [_] => contradiction
    | x :: y :: t =>
      rw [Fits] at h
      exact congrArg Nat.succ (ih h.2)

private theorem mem_labels {w : W} {N : ℕ} {l : List ℕ} :
    l ∈ labels w N ↔ Fits w l ∧ l.sum = N := by
  rw [labels,Finset.mem_filter,Count.mem_box]
  refine ⟨And.right,?_⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨fits_length h,fun _ hx => List.le_sum_of_mem hx⟩,h,rfl⟩

private theorem coeff (a : ℕ) (w : W) (N : ℕ) :
    PowerSeries.coeff N (F a w) = (labels (prepend a w) N).card :=
  PowerSeries.coeff_mk _ _

private theorem prepend_succ (a : ℕ) (w : W) :
    prepend (a+1) w = (true,false) :: prepend a w := by
  rw [prepend,List.replicate_succ,List.cons_append,prepend]

private theorem prepend_length (a : ℕ) (w : W) :
    (prepend a w).length = a + w.length := by
  rw [prepend,List.length_append,List.length_replicate]

/- A strict plus edge raises the entire weak prefix by one. -/
private def raiseFirst : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _+1, [] => []
  | k+1, x :: t => (x+1) :: raiseFirst k t

private theorem raise_inj (k : ℕ) : Function.Injective (raiseFirst k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro l r he
    cases l <;> cases r <;> simp only [raiseFirst,List.cons.injEq,reduceCtorEq,
      Nat.succ.injEq] at he ⊢
    exact ⟨he.1,ih he.2⟩

private theorem raise_sum (k : ℕ) (l : List ℕ) (hl : k ≤ l.length) :
    (raiseFirst k l).sum = l.sum + k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons x t =>
      rw [raiseFirst,List.sum_cons,ih t (Nat.le_of_succ_le_succ hl),List.sum_cons]
      omega

private theorem raise_iff (a : ℕ) (w : W) (l : List ℕ) :
    Fits (prepend a ((true,true)::w)) (raiseFirst (a+1) l) ↔ Fits (prepend (a+1) w) l := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] | _ :: _ :: _ => simp [prepend,Fits,raiseFirst]
  | succ a ih =>
    match l with
    | [] | [_] => simp [prepend_succ,Fits,raiseFirst]
    | x :: y :: t =>
      have h := ih (y :: t)
      rw [raiseFirst] at h
      rw [raiseFirst,raiseFirst,prepend_succ,prepend_succ (a+1),Fits,Fits,h]
      simp

private theorem raise_surj {a : ℕ} {w : W} {l : List ℕ}
    (h : Fits (prepend a ((true,true)::w)) l) : ∃ t, raiseFirst (a+1) t = l := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] => contradiction
    | x :: y :: t =>
      have hx : y+1 ≤ x := h.1
      exact ⟨(x-1) :: y :: t,by rw [raiseFirst,raiseFirst,Nat.sub_add_cancel (by omega)]⟩
  | succ a ih =>
    rw [prepend_succ] at h
    match l with
    | [] | [_] => contradiction
    | x :: y :: t =>
      rw [Fits] at h
      have hx : y ≤ x := h.1
      obtain ⟨r,hr⟩ := ih h.2
      cases r with
      | nil => simp [raiseFirst] at hr
      | cons z r =>
        have hz : z+1 = y := (List.cons.inj hr).1
        refine ⟨(x-1) :: z :: r,?_⟩
        rw [raiseFirst,hr,Nat.sub_add_cancel (by omega)]

private def delayed (k : ℕ) (w : W) (N : ℕ) :=
  if k ≤ N then labels (prepend k w) (N-k) else ∅

private theorem mem_delayed {k N : ℕ} {w : W} {l : List ℕ} :
    l ∈ delayed k w N ↔ Fits (prepend k w) l ∧ l.sum + k = N := by
  unfold delayed
  split
  · rw [mem_labels,show l.sum = N-k ↔ l.sum+k = N by omega]
  · simp only [Finset.notMem_empty,false_iff]
    rintro ⟨_,hs⟩
    omega

private theorem strict (a : ℕ) (w : W) :
    F a ((true,true)::w) = PowerSeries.X^(a+1) * F (a+1) w := by
  apply PowerSeries.ext
  intro N
  have hc : PowerSeries.coeff N (F (a+1) w * (PowerSeries.X : PowerSeries ℂ)^(a+1)) =
      (delayed (a+1) w N).card := by
    rw [PowerSeries.coeff_mul_X_pow',delayed]
    split <;> simp [coeff]
  rw [mul_comm,hc,coeff]
  symm
  apply congrArg (fun n : ℕ => (n : ℂ))
  refine Finset.card_bij (fun l _ => raiseFirst (a+1) l) ?_ ?_ ?_
  · intro l hl
    obtain ⟨hf,hs⟩ := mem_delayed.mp hl
    have hlen := fits_length hf
    rw [prepend_length] at hlen
    rw [mem_labels,raise_iff,raise_sum _ _ (by omega)]
    exact ⟨hf,hs⟩
  · exact fun _ _ _ _ he => raise_inj _ he
  · intro l hl
    obtain ⟨hf,hs⟩ := mem_labels.mp hl
    obtain ⟨t,rfl⟩ := raise_surj hf
    rw [raise_iff] at hf
    have hlen := fits_length hf
    rw [prepend_length] at hlen
    rw [raise_sum _ _ (by omega)] at hs
    exact ⟨t,mem_delayed.mpr ⟨hf,hs⟩,rfl⟩

/-- Absorb a plus edge into the prefix, translating precisely its left vertices. -/
theorem plus (a : ℕ) (b : Bool) (w : W) :
    F a ((true,b)::w) = PowerSeries.X^((a+1)*b.toNat) * F (a+1) w := by
  cases b with
  | false =>
    have he : prepend (a+1) w = prepend a ((true,false)::w) := by
      rw [prepend,List.replicate_succ',List.append_assoc,List.singleton_append,prepend]
    simp [F,he]
  | true => simpa using strict a w

/- Removing the next edge makes the prefix and suffix independent. -/
private def pairs (a : ℕ) (w : W) (N : ℕ) : Finset Count.Blocks :=
  (Finset.antidiagonal N).biUnion fun p => labels (prepend a []) p.1 ×ˢ labels w p.2

private theorem mem_pairs {a N : ℕ} {w : W} {l r : List ℕ} :
    (l,r) ∈ pairs a w N ↔ Fits (prepend a []) l ∧ Fits w r ∧ l.sum + r.sum = N := by
  simp only [pairs,Finset.mem_biUnion,Finset.mem_antidiagonal,Finset.mem_product,mem_labels]
  constructor
  · rintro ⟨⟨i,j⟩,h,⟨hl,hi⟩,hr,hj⟩
    exact ⟨hl,hr,by rw [hi,hj]; exact h⟩
  · rintro ⟨hl,hr,h⟩
    exact ⟨(l.sum,r.sum),h,⟨hl,rfl⟩,hr,rfl⟩

private theorem pairs_coeff (a : ℕ) (w : W) (N : ℕ) :
    PowerSeries.coeff N (F a [] * F 0 w) = (pairs a w N).card := by
  have hd : (↑(Finset.antidiagonal N) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => labels (prepend a []) p.1 ×ˢ labels w p.2) := by
    intro i _ j _ hij
    rw [Function.onFun,Finset.disjoint_left]
    intro p hi hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hj
    exact hij (Prod.ext ((mem_labels.mp hi₁).2.symm.trans (mem_labels.mp hj₁).2)
      ((mem_labels.mp hi₂).2.symm.trans (mem_labels.mp hj₂).2))
  rw [pairs,Finset.card_biUnion hd,PowerSeries.coeff_mul]
  simp only [Nat.cast_sum,Finset.card_product,Nat.cast_mul,coeff]
  rfl

private def across (s b : Bool) (p : Count.Blocks) : Prop :=
  if s then p.2.headD 0 + b.toNat ≤ p.1.getLastD 0
  else p.1.getLastD 0 + b.toNat ≤ p.2.headD 0

private theorem glue {a : ℕ} {w : W} {l r : List ℕ} (s b : Bool)
    (hl : l.length = a+1) (hr : r.length = w.length+1) :
    Fits (prepend a ((s,b)::w)) (l ++ r) ↔
      Fits (prepend a []) l ∧ Fits w r ∧ across s b (l,r) := by
  induction a generalizing l with
  | zero =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    have ht : t = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hl)
    subst t
    obtain ⟨y,t,rfl⟩ := List.exists_of_length_succ _ hr
    simp [prepend,Fits,across,List.headD,List.getLastD,and_comm]
  | succ a ih =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    have ht : t.length = a+1 := Nat.succ.inj hl
    obtain ⟨y,t,rfl⟩ := List.exists_of_length_succ _ ht
    have he : across s b (x :: y :: t,r) = across s b (y :: t,r) := by
      simp only [across,List.getLastD_cons]
    have h := ih ht
    rw [List.cons_append] at h
    rw [prepend_succ,prepend_succ,List.cons_append,List.cons_append,Fits,Fits,h,he,and_assoc]

private theorem count_across (a : ℕ) (s b : Bool) (w : W) (N : ℕ) :
    ((pairs a w N).filter (across s b)).card =
      (labels (prepend a ((s,b)::w)) N).card := by
  refine Finset.card_bij (fun p _ => p.1 ++ p.2) ?_ ?_ ?_
  · rintro ⟨l,r⟩ hp
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr,hs⟩ := mem_pairs.mp hp
    have hlen : l.length = a+1 := by rw [fits_length hl,prepend_length]; rfl
    rw [mem_labels,glue s b hlen (fits_length hr),List.sum_append]
    exact ⟨⟨hl,hr,hb⟩,hs⟩
  · rintro ⟨l,r⟩ hp ⟨x,y⟩ hq he
    have hl := fits_length (mem_pairs.mp (Finset.mem_filter.mp hp).1).1
    have hx := fits_length (mem_pairs.mp (Finset.mem_filter.mp hq).1).1
    obtain ⟨h₁,h₂⟩ := List.append_inj he (hl.trans hx.symm)
    exact Prod.ext h₁ h₂
  · intro t ht
    obtain ⟨hf,hs⟩ := mem_labels.mp ht
    have hlen := fits_length hf
    rw [prepend_length,List.length_cons] at hlen
    let l := t.take (a+1)
    let r := t.drop (a+1)
    have hl : l.length = a+1 := by unfold l; rw [List.length_take]; omega
    have hr : r.length = w.length+1 := by unfold r; rw [List.length_drop]; omega
    have he : l ++ r = t := List.take_append_drop _ _
    rw [← he,glue s b hl hr] at hf
    rw [← he,List.sum_append] at hs
    refine ⟨(l,r),?_,he⟩
    rw [Finset.mem_filter,mem_pairs]
    exact ⟨⟨hf.1,hf.2.1,hs⟩,hf.2.2⟩

/-- A minus edge and a plus edge of opposite strictness partition the free pairs. -/
theorem split (a : ℕ) (b : Bool) (w : W) :
    F a ((false,b)::w) + F a ((true,!b)::w) = F a [] * F 0 w := by
  apply PowerSeries.ext
  intro N
  rw [map_add,coeff,coeff,pairs_coeff,← Nat.cast_add,← count_across,← count_across]
  have he : across true (!b) = fun p => ¬ across false b p := by
    funext p
    cases b <;> simp [across]
  rw [he,Finset.card_filter_add_card_filter_not]

private theorem chain_step (x y : ℕ) (t : List ℕ) :
    (x :: y :: t).Pairwise (fun u v => v ≤ u) ↔
      y ≤ x ∧ (y :: t).Pairwise (fun u v => v ≤ u) := by
  rw [List.pairwise_cons,List.forall_mem_cons]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hy,h⟩
  exact ⟨⟨hy,fun z hz => le_trans ((List.pairwise_cons.mp h).1 z hz) hy⟩,h⟩

private theorem chain_iff (a : ℕ) (l : List ℕ) :
    Fits (prepend a []) l ↔ l.length = a+1 ∧ l.Pairwise (fun u v => v ≤ u) := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] | _ :: _ :: _ => simp [prepend,Fits]
  | succ a ih =>
    match l with
    | [] | [_] => simp [prepend_succ,Fits]
    | x :: y :: t =>
      rw [prepend_succ,Fits,ih,chain_step]
      simp only [Bool.toNat_false,Nat.add_zero,↓reduceIte,List.length_cons,Nat.succ.injEq]
      exact and_left_comm

private theorem chain_series (a : ℕ) : F a [] = Count.chain (a+1) := by
  apply PowerSeries.ext
  intro N
  rw [coeff,Count.chain,PowerSeries.coeff_mk]
  apply congrArg (fun n : ℕ => (n : ℂ))
  refine Finset.card_bij (fun l _ => l.reverse) ?_ ?_ ?_
  · intro l hl
    rw [mem_labels,chain_iff] at hl
    rw [Count.mem_rows,List.length_reverse,List.sum_reverse,List.pairwise_reverse]
    exact ⟨hl.1.1,hl.2,hl.1.2⟩
  · exact fun _ _ _ _ he => List.reverse_inj.mp he
  · intro t ht
    obtain ⟨hlen,hs,hp⟩ := Count.mem_rows.mp ht
    refine ⟨t.reverse,?_,List.reverse_reverse _⟩
    rw [mem_labels,chain_iff,List.length_reverse,List.pairwise_reverse,List.sum_reverse]
    exact ⟨⟨hlen,hp⟩,hs⟩

/-- An empty suffix leaves a weak chain of exactly a+1 vertices. -/
theorem nil (a : ℕ) : F a [] * (Poles.Q ℂ (a+1) : PowerSeries ℂ) = 1 := by
  rw [chain_series]
  exact Count.chain_mul_denom (a+1)

end PathPeriods.WordCount
