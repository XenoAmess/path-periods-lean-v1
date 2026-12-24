module

public import PathPeriods.SingleCount
public import PathPeriods.MarkedRoot
public import PathPeriods.PlusCount

@[expose] public section

noncomputable section

namespace PathPeriods.MarkedCount

open Polynomial hiding factor
open Poles
open ExceptionalCount (Family)
open _root_.PathPeriods.Count (box mem_box chain shifted mem_shifted chain_shift)
open scoped Classical

/-!
Lists of edge marks are in path order. A true entry requests a strict
inequality. The two positive runs are marked independently, and the
negative edge has a separate mark. Every list of labels is in path order.
-/

/-- Each strict edge contributes its one-based position. The recursion
sums the number of remaining strict edges over all initial vertices. -/
def B : List Bool → ℕ
  | [] => 0
  | b :: v => (b :: v).count true + B v

def h (b : Bool) (v : List Bool) := (!b).toNat + v.count true

theorem count_cons (b : Bool) (v : List Bool) :
    (b :: v).count true = b.toNat + v.count true := by
  cases b <;> simp [Nat.add_comm]

theorem h_le (b : Bool) (v : List Bool) : h b v ≤ v.length+1 := by
  have hc : v.count true ≤ v.length := List.count_le_length
  unfold h
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem h_range {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    ∃ b v, v.length+1 = m ∧ h b v = k := by
  by_cases he : k = m
  · refine ⟨false,List.replicate (m-1) true,?_⟩
    simp only [List.length_replicate,h,Bool.not_false,Bool.toNat_true,List.count_replicate_self]
    omega
  · refine ⟨true,List.replicate k true ++ List.replicate (m-1-k) false,?_⟩
    simp [h,List.count_append,List.count_replicate]
    omega

theorem B_le (v : List Bool) : B v ≤ (v.length+1)*((v.length+1)-1)/2 := by
  rw [Nat.succ_sub_one,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  induction v with
  | nil => simp [B]
  | cons b v ih =>
    have hc : (b :: v).count true ≤ (b :: v).length := List.count_le_length
    rw [B,List.length_cons]
    rw [List.length_cons] at hc
    rw [show (v.length+1+1)*(v.length+1) =
      (v.length+1)*v.length + 2*(v.length+1) by ring]
    omega

theorem B_weak (a : ℕ) : B (List.replicate a false) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ,B,List.count_replicate,ih]

theorem B_append (u v : List Bool) :
    B (u ++ v) = B u + B v + v.count true * u.length := by
  induction u with
  | nil => simp [B]
  | cons b u ih =>
    rw [List.cons_append,B,B,count_cons,count_cons,List.count_append,ih,List.length_cons,
      Nat.mul_add,Nat.mul_one]
    omega

theorem B_join (u : List Bool) (b : Bool) (v : List Bool) :
    B (u ++ (!b) :: v) = B u + B v + h b v * (u.length+1) := by
  rw [B_append,B,count_cons,h,Nat.mul_add,Nat.mul_one]
  omega

/-- All positive edges, with each prescribed jump enforced locally. -/
def Chain : List Bool → List ℕ → Prop
  | [], [_] => True
  | b :: u, x :: y :: l => y + b.toNat ≤ x ∧ Chain u (y :: l)
  | _, _ => False

theorem chain_length {u : List Bool} {l : List ℕ} (hc : Chain u l) :
    l.length = u.length+1 := by
  induction u generalizing l with
  | nil =>
    match l with
    | [] => contradiction
    | [_] => rfl
    | _ :: _ :: _ => contradiction
  | cons b u ih =>
    match l with
    | [] => contradiction
    | [_] => contradiction
    | x :: y :: t =>
      rw [Chain] at hc
      exact congrArg Nat.succ (ih hc.2)

/-- Increase each vertex by the number of strict jumps still to its right. -/
def mark : List Bool → List ℕ → List ℕ
  | [], l => l
  | _ :: _, [] => []
  | b :: u, x :: t => (x + (b :: u).count true) :: mark u t

theorem mark_cons (u : List Bool) (x : ℕ) (l : List ℕ) :
    mark u (x :: l) = (x + u.count true) :: mark u.tail l := by
  cases u <;> simp [mark]

theorem mark_sum (u : List Bool) (l : List ℕ) (hl : l.length = u.length+1) :
    (mark u l).sum = l.sum + B u := by
  induction u generalizing l with
  | nil => simp [mark,B]
  | cons b u ih =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    rw [mark,List.sum_cons,ih t (Nat.succ.inj hl),B,List.sum_cons]
    omega

theorem mark_injective (u : List Bool) : Function.Injective (mark u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons b u ih =>
    intro l r he
    cases l <;> cases r <;> simp only [mark,List.cons.injEq,reduceCtorEq,
      Nat.add_right_cancel_iff] at he ⊢
    exact ⟨he.1,ih he.2⟩

theorem pairwise_step (x y : ℕ) (t : List ℕ) :
    (x :: y :: t).Pairwise (fun a b => b ≤ a) ↔
      y ≤ x ∧ (y :: t).Pairwise (fun a b => b ≤ a) := by
  rw [List.pairwise_cons,List.forall_mem_cons]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,
    fun j hj => le_trans ((List.pairwise_cons.mp h.2).1 j hj) h.1⟩,h.2⟩⟩

theorem mark_iff (u : List Bool) (l : List ℕ) :
    Chain u (mark u l) ↔ l.length = u.length+1 ∧ l.Pairwise (fun a b => b ≤ a) := by
  induction u generalizing l with
  | nil =>
    match l with
    | [] | [_] | _ :: _ :: _ => simp [Chain,mark]
  | cons b u ih =>
    match l with
    | [] => simp [Chain,mark]
    | [x] => cases u <;> simp [Chain,mark]
    | x :: y :: t =>
      have ht := ih (y :: t)
      rw [mark_cons] at ht
      rw [mark,mark_cons,Chain,ht,count_cons,pairwise_step]
      simp only [List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨h₁,h₂,h₃⟩
        exact ⟨h₂,by omega,h₃⟩
      · rintro ⟨h₁,h₂,h₃⟩
        exact ⟨by omega,h₁,h₃⟩

theorem mark_surj {u : List Bool} {l : List ℕ} (hc : Chain u l) :
    ∃ r, mark u r = l := by
  induction u generalizing l with
  | nil => exact ⟨l,rfl⟩
  | cons b u ih =>
    match l with
    | [] | [_] => contradiction
    | x :: y :: t =>
      rw [Chain] at hc
      obtain ⟨r,hr⟩ := ih hc.2
      cases r with
      | nil => cases u <;> simp [mark] at hr
      | cons z r =>
        have hz := hr
        rw [mark_cons,List.cons.injEq] at hz
        refine ⟨(x - (b :: u).count true) :: z :: r,?_⟩
        rw [mark,hr,Nat.sub_add_cancel]
        rw [count_cons]
        omega

def block (u : List Bool) : Family (List ℕ) where
  valid l := Chain u l
  weight l := l.sum
  fibre N := (box N (u.length+1)).filter fun l => Chain u l ∧ l.sum = N
  mem := by
    intro l N
    rw [Finset.mem_filter,mem_box]
    refine ⟨And.right,?_⟩
    rintro ⟨h,rfl⟩
    exact ⟨⟨chain_length h,fun _ hx => List.le_sum_of_mem hx⟩,h,rfl⟩

theorem mem_block {u : List Bool} {l : List ℕ} {N : ℕ} :
    l ∈ (block u).fibre N ↔ Chain u l ∧ l.sum = N := Family.mem _

theorem block_series (u : List Bool) :
    (block u).series = chain (u.length+1) * (PowerSeries.X : PowerSeries ℂ)^(B u) := by
  apply PowerSeries.ext
  intro N
  rw [Family.coeff,chain_shift]
  symm
  apply congrArg (fun n : ℕ => (n : ℂ))
  refine Finset.card_bij (fun l _ => mark u l.reverse) ?_ ?_ ?_
  · intro l hl
    obtain ⟨hlen,hw,hp⟩ := mem_shifted.mp hl
    have he : l.reverse.length = u.length+1 := by rw [List.length_reverse,hlen]
    rw [mem_block,mark_iff,mark_sum u _ he,List.sum_reverse,List.pairwise_reverse]
    exact ⟨⟨he,hp⟩,hw⟩
  · intro l _ r _ he
    exact List.reverse_inj.mp (mark_injective u he)
  · intro l hl
    obtain ⟨hc,hw⟩ := mem_block.mp hl
    obtain ⟨r,rfl⟩ := mark_surj hc
    obtain ⟨hlen,hp⟩ := (mark_iff u r).mp hc
    rw [mark_sum u r hlen] at hw
    refine ⟨r.reverse,?_,by rw [List.reverse_reverse]⟩
    rw [mem_shifted,List.length_reverse,List.sum_reverse,List.pairwise_reverse]
    exact ⟨hlen,hw,hp⟩

/-- Crossing the removed negative edge. -/
def link (b : Bool) (l r : List ℕ) := l.getLastD 0 + b.toNat ≤ r.headD 0

/-- A violation precisely gives a positive edge of complementary strictness. -/
theorem join_iff {u v : List Bool} {l r : List ℕ} (b : Bool)
    (hl : l.length = u.length+1) (hr : r.length = v.length+1) :
    Chain (u ++ (!b) :: v) (l ++ r) ↔ Chain u l ∧ Chain v r ∧ ¬ link b l r := by
  unfold link
  induction u generalizing l with
  | nil =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    have ht : t = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hl)
    subst t
    obtain ⟨y,t,rfl⟩ := List.exists_of_length_succ _ hr
    cases b <;> simp [Chain,List.headD,List.getLastD,and_comm]
  | cons d u ih =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    have ht : t.length = u.length+1 := Nat.succ.inj hl
    obtain ⟨y,t,rfl⟩ := List.exists_of_length_succ _ ht
    have he : (x :: y :: t).getLastD 0 = (y :: t).getLastD 0 := by
      simp only [List.getLastD_cons]
    have h := ih ht
    rw [List.cons_append] at h
    simp only [List.cons_append,Chain,h,he,and_assoc]

abbrev Blocks := List ℕ × List ℕ

def pairs (u v : List Bool) := (block u).prod (block v)

theorem mem_pairs {u v : List Bool} {l r : List ℕ} {N : ℕ} :
    (l,r) ∈ (pairs u v).fibre N ↔ Chain u l ∧ Chain v r ∧ l.sum + r.sum = N := by
  rw [Family.mem]
  exact and_assoc

def read (p : Blocks) := p.1 ++ p.2

theorem read_inj {u v : List Bool} {N : ℕ} {p q : Blocks} (hp : p ∈ (pairs u v).fibre N)
    (hq : q ∈ (pairs u v).fibre N) (he : read p = read q) : p = q := by
  obtain ⟨l,r⟩ := p
  obtain ⟨x,y⟩ := q
  have hl := chain_length (mem_pairs.mp hp).1
  have hx := chain_length (mem_pairs.mp hq).1
  obtain ⟨h₁,h₂⟩ := List.append_inj he (hl.trans hx.symm)
  exact Prod.ext h₁ h₂

def bad (b : Bool) (p : Blocks) := ¬ link b p.1 p.2

theorem bad_card (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :
    (((pairs u v).fibre N).filter (bad b)).card =
      ((block (u ++ (!b) :: v)).fibre N).card := by
  refine Finset.card_bij (fun p _ => read p) ?_ ?_ ?_
  · rintro ⟨l,r⟩ hp
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr,hs⟩ := mem_pairs.mp hp
    rw [read,mem_block,List.sum_append]
    exact ⟨(join_iff b (chain_length hl) (chain_length hr)).mpr ⟨hl,hr,hb⟩,hs⟩
  · intro p hp q hq he
    exact read_inj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  · intro t ht
    obtain ⟨hc,hs⟩ := mem_block.mp ht
    have hlen := chain_length hc
    simp only [List.length_append,List.length_cons] at hlen
    let l := t.take (u.length+1)
    let r := t.drop (u.length+1)
    have hl : l.length = u.length+1 := by unfold l; rw [List.length_take]; omega
    have hr : r.length = v.length+1 := by unfold r; rw [List.length_drop]; omega
    have he : l ++ r = t := List.take_append_drop _ _
    rw [← he,join_iff b hl hr] at hc
    rw [← he,List.sum_append] at hs
    refine ⟨(l,r),?_,he⟩
    rw [Finset.mem_filter,mem_pairs]
    exact ⟨⟨hc.1,hc.2.1,hs⟩,hc.2.2⟩

/-- Actual nonnegative integer labels read from left to right, with one
inequality for each prescribed edge. -/
def Fits (u : List Bool) (b : Bool) (v : List Bool) (t : List ℕ) : Prop :=
  ∃ l r, l ++ r = t ∧ Chain u l ∧ Chain v r ∧ link b l r

def good (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :=
  ((pairs u v).fibre N).filter (fun p => ¬bad b p)

def labels (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :=
  (good u b v N).image read

def path (u : List Bool) (b : Bool) (v : List Bool) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (labels u b v N).card)

theorem mem_labels {u v : List Bool} {b : Bool} {t : List ℕ} {N : ℕ} :
    t ∈ labels u b v N ↔ Fits u b v t ∧ t.sum = N := by
  rw [labels,Finset.mem_image]
  constructor
  · rintro ⟨⟨l,r⟩,hp,rfl⟩
    rw [good,Finset.mem_filter,mem_pairs,bad,not_not] at hp
    refine ⟨⟨l,r,rfl,hp.1.1,hp.1.2.1,hp.2⟩,?_⟩
    rw [read,List.sum_append]
    exact hp.1.2.2
  · rintro ⟨⟨l,r,rfl,hl,hr,hb⟩,hs⟩
    rw [List.sum_append] at hs
    refine ⟨(l,r),?_,rfl⟩
    rw [good,Finset.mem_filter,mem_pairs,bad,not_not]
    exact ⟨⟨hl,hr,hs⟩,hb⟩

theorem coeff_labels (u : List Bool) (b : Bool) (v : List Bool) (N : ℕ) :
    PowerSeries.coeff N (path u b v) = (labels u b v N).card := PowerSeries.coeff_mk _ _

theorem difference (u : List Bool) (b : Bool) (v : List Bool) :
    path u b v = (block u).series * (block v).series -
      (block (u ++ (!b) :: v)).series := by
  have hp : (pairs u v).series = (block u).series * (block v).series := Family.series_prod _ _
  apply PowerSeries.ext
  intro N
  have hi : Set.InjOn read (↑(good u b v N)) := by
    intro p hp q hq he
    exact read_inj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  rw [coeff_labels,labels,Finset.card_image_of_injOn hi,map_sub,← hp,Family.coeff,Family.coeff,
    eq_sub_iff_add_eq]
  have hcard := Finset.card_filter_add_card_filter_not (s := (pairs u v).fibre N) (bad b)
  rw [bad_card u b v N] at hcard
  rw [add_comm,← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℂ)) hcard

theorem free_product (A m : ℕ) :
    chain A * chain m * (Q ℂ (A+m) : PowerSeries ℂ) =
      (SingleGaussian.G A m : PowerSeries ℂ) := by
  rw [← SingleGaussian.product,Polynomial.coe_mul,Polynomial.coe_mul]
  trans (chain A * (Q ℂ A : PowerSeries ℂ)) *
    (chain m * (Q ℂ m : PowerSeries ℂ)) * (SingleGaussian.G A m : PowerSeries ℂ)
  · ac_rfl
  · rw [SingleCount.clear,SingleCount.clear,one_mul,one_mul]

theorem rearrange (x y z p q t D : PowerSeries ℂ) :
    (x*p*(y*q) - z*(p*q*t))*D = p*q*(x*y*D - t*(z*D)) := by ring

/-- Exact identity for all edge marks, including strict edges before
the negative edge. The two block lengths are both positive. -/
theorem series (u : List Bool) (b : Bool) (v : List Bool) :
    path u b v * (Q ℂ (u.length+1+(v.length+1)) : PowerSeries ℂ) =
      ((X^(B u + B v) * MarkedRoot.H (u.length+1) (v.length+1) (h b v) : ℂ[X]) :
        PowerSeries ℂ) := by
  have hn : (u ++ (!b) :: v).length + 1 = u.length+1+(v.length+1) := by
    rw [List.length_append,List.length_cons]
    omega
  rw [difference,block_series,block_series,block_series,hn,B_join,MarkedRoot.H]
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_X,pow_add]
  rw [rearrange,free_product,SingleCount.clear,mul_one]

/-- The convention in the single-negative-edge theorem takes the initial
positive edges weak, so the only external shift comes from the right run. -/
theorem weak_series (a : ℕ) (b : Bool) (v : List Bool) :
    path (List.replicate a false) b v * (Q ℂ (a+1+(v.length+1)) : PowerSeries ℂ) =
      ((X^(B v) * MarkedRoot.H (a+1) (v.length+1) (h b v) : ℂ[X]) :
        PowerSeries ℂ) := by
  simpa only [List.length_replicate,B_weak,Nat.zero_add] using series (List.replicate a false) b v


/-- Recover the explicit sum of strict positions with a free starting offset. -/
theorem positions (u : List Bool) (j : ℕ) :
    ((u.zipIdx (j+1)).map (fun p => p.2 * p.1.toNat)).sum = B u + j * u.count true := by
  induction u generalizing j with
  | nil => simp [B]
  | cons b u ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih (j+1),B,count_cons]
    ring

theorem B_positions (u : List Bool) :
    ((u.zipIdx 1).map (fun p => p.2 * p.1.toNat)).sum = B u := by
  simpa using positions u 0

theorem weak_chain (a : ℕ) (l : List ℕ) :
    Chain (List.replicate a false) l ↔ Fibres.Fits (List.replicate a true) l := by
  induction a generalizing l with
  | zero =>
    match l with
    | [] | [_] | _ :: _ :: _ => simp [Chain,Fibres.Fits]
  | succ a ih =>
    match l with
    | [] | [_] | _ :: _ :: _ => simp [List.replicate_succ,Chain,Fibres.Fits,ih]

/-- With every edge weak this gives precisely the original path predicate. -/
theorem weak_fits (a k : ℕ) (t : List ℕ) :
    Fits (List.replicate a false) false (List.replicate k false) t ↔
      Fibres.Fits (Fibres.word a 1 k) t := by
  have aux (l r : List ℕ) (hl : l.length = a+1) (hr : r.length = k+1) :
      Fibres.Fits (Fibres.word a 1 k) (l ++ r) ↔
      Chain (List.replicate a false) l ∧ Chain (List.replicate k false) r ∧ link false l r := by
    rw [Fibres.word,List.replicate_one,List.singleton_append,
      PlusCount.glue false (by simp [hl]) (by omega),weak_chain,weak_chain]
    simp [link]
  constructor
  · rintro ⟨l,r,rfl,hl,hr,hb⟩
    have hl' := chain_length hl
    have hr' := chain_length hr
    rw [List.length_replicate] at hl' hr'
    exact (aux l r hl' hr').mpr ⟨hl,hr,hb⟩
  · intro hf
    have hlen := Fibres.fits_length hf
    simp only [Fibres.word,List.length_append,List.length_replicate] at hlen
    have hl : (t.take (a+1)).length = a+1 := by rw [List.length_take]; omega
    have hr : (t.drop (a+1)).length = k+1 := by rw [List.length_drop]; omega
    refine ⟨_,_,List.take_append_drop (a+1) t,(aux _ _ hl hr).mp ?_⟩
    rwa [List.take_append_drop]

theorem weak_path (a k : ℕ) :
    path (List.replicate a false) false (List.replicate k false) = SingleCount.path a (k+1) := by
  apply PowerSeries.ext
  intro N
  have he : labels (List.replicate a false) false (List.replicate k false) N =
      SingleCount.labels a (k+1) N := by
    ext t
    rw [mem_labels,SingleCount.mem_labels (by omega),weak_fits,Nat.succ_sub_one]
  rw [coeff_labels,SingleCount.coeff_labels,he]

end PathPeriods.MarkedCount
