module

public import PathPeriods.ExceptionalCount
public import PathPeriods.SingleGaussian

@[expose] public section

noncomputable section

namespace PathPeriods.PlusCount

open Polynomial hiding factor
open Poles
open ExceptionalCount (Family arm ray arm_clear ray_clear raise lower lower_raise raise_lower
  raise_sum raise_sorted fits_left fits_right)
open _root_.PathPeriods.Count (box mem_box unshift succ_sum succ_sorted)
open Fibres (Fits fits_length)
open scoped Classical

/-- The two runs on the left of the distinguished edge. -/
def base (a b : ℕ) := List.replicate a true ++ List.replicate b false

/-- The sign word of the path. The right block has L vertices. -/
def word (a b L : ℕ) := base a b ++ true :: List.replicate (L-1) false

theorem base_length {a b : ℕ} {l : List ℕ} (h : Fits (base a b) l) :
    l.length = a+b+1 := by simpa [base] using fits_length h

/-- Label the two runs in path order. -/
def wedge (a b : ℕ) : Family (List ℕ) where
  valid l := Fits (base a b) l
  weight l := l.sum
  fibre N := (box N (a+b+1)).filter fun l => Fits (base a b) l ∧ l.sum = N
  mem := by
    intro l N
    rw [Finset.mem_filter,mem_box]
    refine ⟨And.right,?_⟩
    rintro ⟨h,rfl⟩
    exact ⟨⟨base_length h,fun _ hx => List.le_sum_of_mem hx⟩,h,rfl⟩

theorem mem_wedge {a b N : ℕ} {l : List ℕ} :
    l ∈ (wedge a b).fibre N ↔ Fits (base a b) l ∧ l.sum = N := Family.mem _

/-- Subtract the central minimum from both arms. -/
def params (a b : ℕ) := ((arm a).prod (arm b)).prod (ray (a+b+1) (by omega))

theorem mem_params {a b N x : ℕ} {l r : List ℕ} :
    ((l,r),x) ∈ (params a b).fibre N ↔
      l.length = a ∧ r.length = b ∧ l.Pairwise (· ≤ ·) ∧ r.Pairwise (· ≤ ·) ∧
      l.sum + r.sum + (a+b+1)*x = N := by
  rw [Family.mem]
  constructor
  · rintro ⟨⟨⟨⟨hl,pl⟩,⟨hr,pr⟩⟩,_⟩,h⟩
    exact ⟨hl,hr,pl,pr,h⟩
  · rintro ⟨hl,hr,pl,pr,h⟩
    exact ⟨⟨⟨⟨hl,pl⟩,⟨hr,pr⟩⟩,trivial⟩,h⟩

def decode (p : (List ℕ × List ℕ) × ℕ) :=
  (raise p.2 p.1.1).reverse ++ p.2 :: raise p.2 p.1.2

theorem base_iff {a b : ℕ} {l r : List ℕ} (x : ℕ) (hl : l.length = a) (hr : r.length = b) :
    Fits (base a b) (l.reverse ++ x :: r) ↔
      (x :: l).Pairwise (· ≤ ·) ∧ (x :: r).Pairwise (· ≤ ·) := by
  rw [base,← hl,← hr,fits_left,fits_right]

theorem mem_decode {a b N x : ℕ} {l r : List ℕ} (hl : l.length = a) (hr : r.length = b) :
    decode ((l,r),x) ∈ (wedge a b).fibre N ↔ ((l,r),x) ∈ (params a b).fibre N := by
  have h₁ : (raise x l).length = a := by simp [raise,hl]
  have h₂ : (raise x r).length = b := by simp [raise,hr]
  have hw : (decode ((l,r),x)).sum = l.sum + r.sum + (a+b+1)*x := by
    simp only [decode,List.sum_append,List.sum_reverse,List.sum_cons,raise_sum,hl,hr,
      Nat.add_mul,Nat.one_mul]
    omega
  rw [mem_wedge,mem_params,hw]
  simp only [decode,base_iff x h₁ h₂,raise_sorted,hl,hr,true_and,and_assoc]

theorem wedge_series (a b : ℕ) : (wedge a b).series = (params a b).series := by
  apply PowerSeries.ext
  intro N
  rw [Family.coeff,Family.coeff]
  symm
  apply congrArg (fun n : ℕ => (n : ℂ))
  refine Finset.card_bij (fun p _ => decode p) ?_ ?_ ?_
  · rintro ⟨⟨l,r⟩,x⟩ h
    obtain ⟨hl,hr,_⟩ := mem_params.mp h
    exact (mem_decode hl hr).mpr h
  · rintro ⟨⟨l,r⟩,x⟩ h ⟨⟨l',r'⟩,y⟩ h' he
    obtain ⟨hl,_⟩ := mem_params.mp h
    obtain ⟨hl',_⟩ := mem_params.mp h'
    obtain ⟨he₁,he₂⟩ := List.append_inj he (by simp [raise,hl,hl'])
    obtain ⟨rfl,he₂⟩ := List.cons.inj he₂
    have h₁ := congrArg (lower x) (List.reverse_inj.mp he₁)
    have h₂ := congrArg (lower x) he₂
    simp only [lower_raise] at h₁ h₂
    rw [h₁,h₂]
  · intro v hv
    have hf := (mem_wedge.mp hv).1
    have hlen := base_length hf
    let l := (v.take a).reverse
    have hl : l.length = a := by simp only [l,List.length_reverse,List.length_take]; omega
    have htail : (v.drop a).length = b+1 := by rw [List.length_drop]; omega
    obtain ⟨x,r,hx⟩ := List.exists_of_length_succ _ htail
    rw [hx,List.length_cons] at htail
    have hr : r.length = b := Nat.succ.inj htail
    have he : l.reverse ++ x :: r = v := by rw [← hx]; simp [l]
    rw [← he,base_iff x hl hr] at hf
    have hdec : decode ((lower x l,lower x r),x) = v := by
      simp only [decode,raise_lower hf.1,raise_lower hf.2,he]
    refine ⟨((lower x l,lower x r),x),?_,hdec⟩
    apply (mem_decode (by simp [lower,hl]) (by simp [lower,hr])).mp
    rw [hdec]
    exact hv

theorem wedge_clear (a b : ℕ) :
    (wedge a b).series *
      ((Q ℂ a * Q ℂ b * factor ℂ (a+b+1) : ℂ[X]) : PowerSeries ℂ) = 1 := by
  rw [wedge_series,params,Family.series_prod,Family.series_prod]
  simp only [Polynomial.coe_mul]
  trans ((arm a).series * (Q ℂ a : PowerSeries ℂ)) *
      ((arm b).series * (Q ℂ b : PowerSeries ℂ)) *
      ((ray (a+b+1) (by omega)).series * (factor ℂ (a+b+1) : PowerSeries ℂ))
  · ac_rfl
  · rw [arm_clear,arm_clear,ray_clear,one_mul,one_mul]

/-- Cut a path at an edge of either sign. -/
theorem glue {w u : List Bool} {l r : List ℕ} (s : Bool)
    (hl : l.length = w.length+1) (hr : 0 < r.length) :
    Fits (w ++ s :: u) (l ++ r) ↔ Fits w l ∧ Fits u r ∧
      (if s then r.headD 0 ≤ l.getLastD 0 else l.getLastD 0 ≤ r.headD 0) := by
  induction w generalizing l with
  | nil =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    have ht : t = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hl)
    subst t
    cases r with
    | nil => simp at hr
    | cons y r => simp [Fits,List.headD,List.getLastD,and_comm]
  | cons d w ih =>
    obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ hl
    have ht : t.length = w.length+1 := Nat.succ.inj hl
    obtain ⟨y,t,rfl⟩ := List.exists_of_length_succ _ ht
    have he : (x :: y :: t).getLastD 0 = (y :: t).getLastD 0 := by
      simp only [List.getLastD_cons]
    have h := ih ht
    rw [List.cons_append] at h
    simp only [List.cons_append,Fits,h,he,and_assoc]

theorem glue_chain {a b L : ℕ} {l r : List ℕ} (s : Bool) (hL : 1 ≤ L)
    (hl : l.length = a+b+1) (hr : r.length = L) :
    Fits (base a b ++ s :: List.replicate (L-1) false) (l ++ r) ↔
      Fits (base a b) l ∧ r.Pairwise (· ≤ ·) ∧
      (if s then r.headD 0 ≤ l.getLastD 0 else l.getLastD 0 ≤ r.headD 0) := by
  rw [glue s (by simp [base,hl]) (by omega)]
  have h : r.length = L-1+1 := by omega
  obtain ⟨x,t,rfl⟩ := List.exists_of_length_succ _ h
  have ht : t.length = L-1 := Nat.succ.inj h
  rw [← ht,fits_right]

theorem join_base (a b L : ℕ) (hL : 1 ≤ L) :
    base a b ++ false :: List.replicate (L-1) false = base a (b+L) := by
  have h : false :: List.replicate (L-1) false = List.replicate L false := by
    rw [← List.replicate_succ,show L-1+1=L by omega]
  rw [base,base,List.append_assoc,List.replicate_add,h]

abbrev Blocks := List ℕ × List ℕ

def pair (a b L : ℕ) := (wedge a b).prod (arm L)

theorem mem_pair {a b L N : ℕ} {l r : List ℕ} :
    (l,r) ∈ (pair a b L).fibre N ↔ Fits (base a b) l ∧ r.length = L ∧
      r.Pairwise (· ≤ ·) ∧ l.sum + r.sum = N := by
  rw [Family.mem]
  exact ⟨fun ⟨⟨hf,hr,hp⟩,hs⟩ => ⟨hf,hr,hp,hs⟩,fun ⟨hf,hr,hp,hs⟩ => ⟨⟨hf,hr,hp⟩,hs⟩⟩

def bad (p : Blocks) := p.1.getLastD 0 < p.2.headD 0

def good (a b L N : ℕ) := ((pair a b L).fibre N).filter fun p => ¬bad p

def read (p : Blocks) := p.1 ++ p.2

theorem mem_good {a b L N : ℕ} {l r : List ℕ} (hL : 1 ≤ L) :
    (l,r) ∈ good a b L N ↔ l.length = a+b+1 ∧ r.length = L ∧
      Fits (word a b L) (l ++ r) ∧ (l ++ r).sum = N := by
  rw [good,Finset.mem_filter,mem_pair,List.sum_append,word]
  simp only [bad,not_lt]
  constructor
  · rintro ⟨⟨hf,hr,hp,hs⟩,hc⟩
    have hl := base_length hf
    exact ⟨hl,hr,(glue_chain true hL hl hr).mpr ⟨hf,hp,hc⟩,hs⟩
  · rintro ⟨hl,hr,hf,hs⟩
    obtain ⟨hf,hp,hc⟩ := (glue_chain true hL hl hr).mp hf
    exact ⟨⟨hf,hr,hp,hs⟩,hc⟩

def labels (a b L N : ℕ) := (good a b L N).image read

def path (a b L : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun N => (good a b L N).card

theorem mem_labels {a b L N : ℕ} {l : List ℕ} (hL : 1 ≤ L) :
    l ∈ labels a b L N ↔ Fits (word a b L) l ∧ l.sum = N := by
  rw [labels,Finset.mem_image]
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact ((mem_good hL).mp h).2.2
  · rintro ⟨hf,hs⟩
    have hlen := fits_length hf
    simp only [word,base,List.length_append,List.length_cons,List.length_replicate] at hlen
    let u := l.take (a+b+1)
    let v := l.drop (a+b+1)
    have hu : u.length = a+b+1 := by unfold u; rw [List.length_take]; omega
    have hv : v.length = L := by unfold v; rw [List.length_drop]; omega
    have he : u ++ v = l := List.take_append_drop _ _
    refine ⟨(u,v),(mem_good hL).mpr ⟨hu,hv,?_⟩,he⟩
    rw [he]
    exact ⟨hf,hs⟩

theorem coeff_labels (a b L N : ℕ) :
    PowerSeries.coeff N (path a b L) = (labels a b L N).card := by
  rw [path,PowerSeries.coeff_mk,labels]
  have hi : Set.InjOn read (↑(good a b L N)) := by
    rintro ⟨l,r⟩ hp ⟨x,y⟩ hq he
    have hl := base_length (mem_pair.mp (Finset.mem_filter.mp hp).1).1
    have hx := base_length (mem_pair.mp (Finset.mem_filter.mp hq).1).1
    obtain ⟨h₁,h₂⟩ := List.append_inj he (hl.trans hx.symm)
    exact Prod.ext h₁ h₂
  rw [Finset.card_image_of_injOn hi]

/-- The contribution of the longer two-run path shifted by L units. -/
def shifted (a b L N : ℕ) : Finset (List ℕ) :=
  if L ≤ N then (wedge a (b+L)).fibre (N-L) else ∅

theorem mem_shifted {a b L N : ℕ} {v : List ℕ} :
    v ∈ shifted a b L N ↔ Fits (base a (b+L)) v ∧ v.sum + L = N := by
  unfold shifted
  split
  · rw [mem_wedge,and_congr_right_iff]
    intro _
    omega
  · simp only [Finset.notMem_empty,false_iff,not_and]
    intro _
    omega

theorem coeff_shifted (a b L N : ℕ) :
    PowerSeries.coeff N ((wedge a (b+L)).series * (PowerSeries.X : PowerSeries ℂ)^L) =
      (shifted a b L N).card := by
  rw [PowerSeries.coeff_mul_X_pow',shifted]
  split
  · rw [Family.coeff]
  · simp

/-- Adding one to the final L entries turns the weak inequality at the
cut into strict violation of the required positive edge. -/
theorem bad_iff {a b L N : ℕ} {l r : List ℕ} (hL : 1 ≤ L)
    (hl : l.length = a+b+1) (hr : r.length = L) :
    (l,r.map Nat.succ) ∈ ((pair a b L).fibre N).filter bad ↔
      l ++ r ∈ shifted a b L N := by
  have hhead : (r.map Nat.succ).headD 0 = (r.headD 0).succ := by
    cases r with
    | nil => simp at hr; omega
    | cons y r => rfl
  rw [Finset.mem_filter,mem_pair,mem_shifted,← join_base a b L hL,glue_chain false hL hl hr]
  simp only [bad,hhead,Nat.lt_succ_iff,List.length_map,hr,true_and,succ_sorted,succ_sum,
    List.sum_append,Nat.add_assoc,Bool.false_eq_true,ite_false]
  exact ⟨fun ⟨⟨hf,hp,hs⟩,hc⟩ => ⟨⟨hf,hp,hc⟩,hs⟩,
    fun ⟨⟨hf,hp,hc⟩,hs⟩ => ⟨⟨hf,hp,hs⟩,hc⟩⟩

def cut (a b : ℕ) (v : List ℕ) : Blocks :=
  (v.take (a+b+1),(v.drop (a+b+1)).map Nat.succ)

theorem cut_append {a b : ℕ} {l : List ℕ} (hl : l.length = a+b+1) (r : List ℕ) :
    cut a b (l ++ r) = (l,r.map Nat.succ) := by
  rw [cut,← hl,List.take_left,List.drop_left]

theorem bad_card (a b L N : ℕ) (hL : 1 ≤ L) :
    (((pair a b L).fibre N).filter bad).card = (shifted a b L N).card := by
  symm
  refine Finset.card_bij (fun v _ => cut a b v) ?_ ?_ ?_
  · intro v hv
    have hlen := base_length (mem_shifted.mp hv).1
    let l := v.take (a+b+1)
    let r := v.drop (a+b+1)
    have hl : l.length = a+b+1 := by unfold l; rw [List.length_take]; omega
    have hr : r.length = L := by unfold r; rw [List.length_drop]; omega
    have he : l ++ r = v := List.take_append_drop _ _
    rw [← he,cut_append hl,bad_iff hL hl hr,he]
    exact hv
  · intro u _ v _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h₃ := (List.map_injective_iff.mpr Nat.succ_injective) h₂
    exact (List.take_append_drop (a+b+1) u).symm.trans
      ((congrArg₂ (· ++ ·) h₁ h₃).trans (List.take_append_drop _ _))
  · rintro ⟨l,r⟩ h
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hf,hr,hpr,_⟩ := mem_pair.mp hp
    have hl := base_length hf
    have hpos : ∀ x ∈ r, 0 < x := by
      intro x hx
      have hi : r.headD 0 ≤ x := by
        cases r with
        | nil => simp at hx
        | cons y t => exact hpr.rel_head hx
      exact lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hc hi)
    obtain ⟨t,rfl⟩ := unshift hpos
    rw [List.length_map] at hr
    exact ⟨l ++ t,(bad_iff hL hl hr).mp h,cut_append hl t⟩

theorem difference (a b L : ℕ) (hL : 1 ≤ L) :
    path a b L = (wedge a b).series * (arm L).series -
      (wedge a (b+L)).series * (PowerSeries.X : PowerSeries ℂ)^L := by
  have hp : (pair a b L).series = (wedge a b).series * (arm L).series := Family.series_prod _ _
  apply PowerSeries.ext
  intro N
  rw [path,PowerSeries.coeff_mk,map_sub,← hp,Family.coeff,coeff_shifted,eq_sub_iff_add_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (pair a b L).fibre N) bad
  rw [bad_card a b L N hL] at h
  rw [add_comm,← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℂ)) h

theorem rearrange_first (x y a g b l n e : PowerSeries ℂ) :
    x*y*(a*(g*b*l)*n*e) = x*(a*b*e) * (y*l) * (g*n) := by ac_rfl

theorem rearrange_second (x y a m n e : PowerSeries ℂ) :
    x*y*(a*m*n*e) = x*(a*m*n) * (y*e) := by ac_rfl

/-- Formal counting identity for every left run and every nonempty right
block. No restriction on the length of the intervening negative run is needed. -/
theorem product_all (a b L : ℕ) (hL : 1 ≤ L) :
    let m := b+L
    let n := a+m+1
    path a b L * ((Q ℂ a * Q ℂ m * factor ℂ n * factor ℂ (n-L) : ℂ[X]) :
      PowerSeries ℂ) =
      ((SingleGaussian.G b L * factor ℂ n - X^L * factor ℂ (n-L) : ℂ[X]) :
        PowerSeries ℂ) := by
  intro m n
  have h : n-L = a+b+1 := by unfold n m; omega
  rw [difference a b L hL,h,sub_mul,Polynomial.coe_sub]
  apply congrArg₂ (· - ·)
  · have hm : Q ℂ m = SingleGaussian.G b L * Q ℂ b * Q ℂ L :=
      (SingleGaussian.product b L).symm
    rw [hm]
    trans ((wedge a b).series *
        ((Q ℂ a * Q ℂ b * factor ℂ (a+b+1) : ℂ[X]) : PowerSeries ℂ)) *
      ((arm L).series * (Q ℂ L : PowerSeries ℂ)) *
      ((SingleGaussian.G b L * factor ℂ n : ℂ[X]) : PowerSeries ℂ)
    · simp only [Polynomial.coe_mul]
      exact rearrange_first _ _ _ _ _ _ _ _
    · rw [wedge_clear,arm_clear,one_mul,one_mul]
  · trans ((wedge a (b+L)).series *
        ((Q ℂ a * Q ℂ (b+L) * factor ℂ (a+(b+L)+1) : ℂ[X]) : PowerSeries ℂ)) *
      ((X^L * factor ℂ (a+b+1) : ℂ[X]) : PowerSeries ℂ)
    · unfold n m
      simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
      exact rearrange_second _ _ _ _ _ _
    · rw [wedge_clear,one_mul]

/-- Specialization to the parameters of the single positive edge theorem. -/
theorem product (a b L : ℕ) (_hb : 2 ≤ b) (hL : 1 ≤ L) :
    let m := b+L
    let n := a+m+1
    path a b L * ((Q ℂ a * Q ℂ m * factor ℂ n * factor ℂ (n-L) : ℂ[X]) :
      PowerSeries ℂ) =
      ((SingleGaussian.G b L * factor ℂ n - X^L * factor ℂ (n-L) : ℂ[X]) :
        PowerSeries ℂ) :=
  product_all a b L hL

end PathPeriods.PlusCount
