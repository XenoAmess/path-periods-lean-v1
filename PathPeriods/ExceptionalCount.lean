module

public import PathPeriods.Count
public import PathPeriods.Fibres
public import PathPeriods.Poles
public import PathPeriods.Exceptional

@[expose] public section

/-!
Weight series of the path with word +^a - + -^k, for a,k ≥ 0.
The left list is read from the bend out to the left endpoint. The right
list is read from the other bend out to the right endpoint.
-/

noncomputable section
namespace PathPeriods.ExceptionalCount

open Polynomial Exceptional
open scoped Classical

/-- A weighted set equipped with its finite fibres. -/
structure Family (α : Type) where
  valid : α → Prop
  weight : α → ℕ
  fibre : ℕ → Finset α
  mem : ∀ {x N}, x ∈ fibre N ↔ valid x ∧ weight x = N

namespace Family

variable {α β : Type}

def series (f : Family α) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (f.fibre N).card)

theorem coeff (f : Family α) (N : ℕ) :
    PowerSeries.coeff N f.series = (f.fibre N).card := PowerSeries.coeff_mk _ _

def prod (f : Family α) (g : Family β) : Family (α × β) where
  valid x := f.valid x.1 ∧ g.valid x.2
  weight x := f.weight x.1 + g.weight x.2
  fibre N := (Finset.antidiagonal N).biUnion fun p => f.fibre p.1 ×ˢ g.fibre p.2
  mem := by
    intro x N
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, f.mem,g.mem]
    constructor
    · rintro ⟨i,hi,⟨hf,hfi⟩,hg,hgi⟩
      exact ⟨⟨hf,hg⟩,by rw [hfi,hgi,hi]⟩
    · rintro ⟨⟨hf,hg⟩,h⟩
      exact ⟨(f.weight x.1,g.weight x.2),h,⟨hf,rfl⟩,hg,rfl⟩

theorem series_prod (f : Family α) (g : Family β) :
    (f.prod g).series = f.series * g.series := by
  have hd (N : ℕ) : (↑(Finset.antidiagonal N) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => f.fibre p.1 ×ˢ g.fibre p.2) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hj
    exact hij (Prod.ext ((f.mem.mp hi₁).2.symm.trans (f.mem.mp hj₁).2)
      ((g.mem.mp hi₂).2.symm.trans (g.mem.mp hj₂).2))
  apply PowerSeries.ext
  intro N
  rw [coeff, PowerSeries.coeff_mul]
  simp only [prod, Finset.card_biUnion (hd N), Nat.cast_sum, Finset.card_product, Nat.cast_mul,
    coeff]

end Family

/-- A free weakly increasing list contributes 1/Q_k. -/
def arm (k : ℕ) : Family (List ℕ) where
  valid l := l.length = k ∧ l.Pairwise (· ≤ ·)
  weight l := l.sum
  fibre := Count.rows k
  mem := by
    intro l N
    rw [Count.mem_rows]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem arm_clear (k : ℕ) :
    (arm k).series * (Poles.Q ℂ k : PowerSeries ℂ) = 1 :=
  Count.chain_mul_denom k

/-- Multiplicity one at every nonnegative multiple of d. -/
def ray (d : ℕ) (hd : 0 < d) : Family ℕ where
  valid _ := True
  weight x := d*x
  fibre N := (Finset.range (N+1)).filter (fun x => d*x = N)
  mem := by
    intro x N
    rw [Finset.mem_filter,Finset.mem_range]
    refine ⟨fun h => ⟨trivial,h.2⟩,?_⟩
    rintro ⟨_,rfl⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_mul_of_pos_left x hd),rfl⟩

variable {d : ℕ}

theorem ray_coeff (hd : 0 < d) (N : ℕ) :
    PowerSeries.coeff N (ray d hd).series = if d ∣ N then 1 else 0 := by
  rw [Family.coeff]
  split
  · next h =>
    obtain ⟨x,rfl⟩ := h
    have hf : (ray d hd).fibre (d*x) = {x} := by
      ext y
      rw [Family.mem,Finset.mem_singleton]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd h.2,fun h => ⟨trivial,by rw [h]; rfl⟩⟩
    rw [hf,Finset.card_singleton,Nat.cast_one]
  · next h =>
    have hf : (ray d hd).fibre N = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact h ⟨x, ((ray d hd).mem.mp hx).2.symm⟩
    rw [hf,Finset.card_empty,Nat.cast_zero]

theorem ray_clear (hd : 0 < d) :
    (ray d hd).series * (Poles.factor ℂ d : PowerSeries ℂ) = 1 := by
  apply PowerSeries.ext
  intro N
  rw [Poles.factor, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',ray_coeff,ray_coeff,PowerSeries.coeff_one]
  by_cases h : d ≤ N
  · have he : d ∣ N-d ↔ d ∣ N := Nat.dvd_sub_iff_left h (Nat.dvd_refl d)
    simp only [ite_eq_left h,he,sub_self,ite_eq_right (show N ≠ 0 by omega)]
  · rw [ite_eq_right h,sub_zero]
    by_cases h0 : N = 0
    · simp [h0]
    · have hn : ¬d ∣ N := fun hs => h (Nat.le_of_dvd (by omega) hs)
      rw [ite_eq_right hn,ite_eq_right h0]

/-- Two geometric factors, prior to removing their shifted overlap. -/
def grid (a k : ℕ) := (ray (a+2) (by omega)).prod (ray (k+2) (by omega))

theorem grid_mem {a k N : ℕ} {x : ℕ × ℕ} :
    x ∈ (grid a k).fibre N ↔ (a+2)*x.1 + (k+2)*x.2 = N := by
  rw [Family.mem]
  exact ⟨fun h => h.2,fun h => ⟨⟨trivial,trivial⟩,h⟩⟩

def both (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ 0 < p.2

def axes (a k : ℕ) : Family (ℕ × ℕ) where
  valid p := p.1 = 0 ∨ p.2 = 0
  weight p := (a+2)*p.1 + (k+2)*p.2
  fibre N := ((grid a k).fibre N).filter fun x => ¬both x
  mem := by
    intro p N
    rw [Finset.mem_filter,grid_mem,both]
    omega

def up (p : ℕ × ℕ) := (p.1+1,p.2+1)

/-- Removing one from both positive coordinates shifts weight by S = A+B. -/
theorem overlap (a k N : ℕ) :
    ((grid a k).fibre N).filter both =
      if S a k ≤ N then ((grid a k).fibre (N - S a k)).image up else ∅ := by
  ext p
  rw [Finset.mem_filter, grid_mem]
  rcases p with ⟨u,v⟩
  simp only [both]
  cases u with
  | zero => split <;> simp [up]
  | succ u =>
    cases v with
    | zero => split <;> simp [up]
    | succ v =>
      split
      · simp only [Finset.mem_image, Prod.exists,grid_mem,up,Prod.mk.injEq,Nat.succ.injEq,
          Nat.succ_pos, and_true]
        simp only [Nat.mul_succ]
        unfold S at *
        constructor
        · intro h
          exact ⟨u,v,by omega,rfl,rfl⟩
        · rintro ⟨x,y,h,rfl,rfl⟩
          omega
      · simp only [Finset.notMem_empty, iff_false]
        simp only [Nat.mul_succ]
        unfold S at *
        omega

theorem axes_series (a k : ℕ) :
    (axes a k).series = (grid a k).series * (Poles.factor ℂ (S a k) : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro N
  rw [Poles.factor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X,
    mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',Family.coeff,Family.coeff,Family.coeff,
    eq_sub_iff_add_eq,add_comm]
  have hc : ↑(((grid a k).fibre N).filter both).card =
      (if S a k ≤ N then ↑((grid a k).fibre (N-S a k)).card else (0 : ℂ)) := by
    rw [overlap]
    split
    · rw [Finset.card_image_of_injective _ (show Function.Injective up by
        rintro ⟨x,y⟩ ⟨u,v⟩ h
        simpa [up] using h)]
    · simp
  rw [← hc,← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℂ))
    (Finset.card_filter_add_card_filter_not (s := (grid a k).fibre N) both)

abbrev Param := (List ℕ × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))

/-- Parameters ((l,r),((u,v),(d,e))) have x=d+u, y=d+v and z=d+u+v+e.
The two chains store differences from the corresponding end labels x and y. -/
def params (a k : ℕ) : Family Param :=
  ((arm a).prod (arm k)).prod
    ((axes a k).prod ((ray (S a k - 1) (by unfold S; omega)).prod (ray 1 (by decide))))

/-- The a labels strictly left of x, the k labels strictly right of y,
and the three successive labels x,z,y. Lists run outwards from x and y. -/
structure Row where
  left : List ℕ
  right : List ℕ
  x : ℕ
  z : ℕ
  y : ℕ
  deriving DecidableEq

def Row.valid (p : Row) (a k : ℕ) : Prop :=
  p.left.length = a ∧ p.right.length = k ∧
  (p.x :: p.left).Pairwise (· ≤ ·) ∧ (p.y :: p.right).Pairwise (· ≤ ·) ∧
  p.x ≤ p.z ∧ p.y ≤ p.z

def Row.weight (p : Row) : ℕ := p.left.sum + p.x + p.z + p.y + p.right.sum

def raise (x : ℕ) (l : List ℕ) := l.map (fun j => x+j)
def lower (x : ℕ) (l : List ℕ) := l.map (fun j => j-x)

theorem raise_sum (x : ℕ) (l : List ℕ) : (raise x l).sum = l.sum + l.length*x := by
  induction l with
  | nil => simp [raise]
  | cons a l ih =>
    change (x+a) + (raise x l).sum = _
    rw [ih,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem raise_sorted (x : ℕ) (l : List ℕ) :
    (x :: raise x l).Pairwise (· ≤ ·) ↔ l.Pairwise (· ≤ ·) := by
  simp [raise,List.pairwise_cons,List.pairwise_map]

theorem lower_raise (x : ℕ) (l : List ℕ) : lower x (raise x l) = l := by
  simp [raise,lower,Function.comp_def]

theorem raise_lower {x : ℕ} {l : List ℕ} (h : (x :: l).Pairwise (· ≤ ·)) :
    raise x (lower x l) = l := by
  rw [raise,lower,List.map_map]
  conv => rhs; rw [← List.map_id l]
  exact List.map_inj_left.mpr (fun j hj => Nat.add_sub_of_le ((List.pairwise_cons.mp h).1 j hj))

def decode : Param → Row
  | ((l,r),((u,v),(d,e))) =>
      ⟨raise (d+u) l,raise (d+v) r,d+u,d+u+v+e,d+v⟩

def encode (p : Row) : Param :=
  ((lower p.x p.left,lower p.y p.right),
    ((p.x - min p.x p.y,p.y - min p.x p.y),(min p.x p.y,p.z - max p.x p.y)))

theorem decode_encode {a k : ℕ} {p : Row} (h : p.valid a k) : decode (encode p) = p := by
  rcases p with ⟨l,r,x,z,y⟩
  obtain ⟨_,_,hl,hr,hxz,hyz⟩ := h
  change x ≤ z at hxz
  change y ≤ z at hyz
  change (x :: l).Pairwise (· ≤ ·) at hl
  change (y :: r).Pairwise (· ≤ ·) at hr
  simp only [decode,encode,show min x y + (x-min x y) = x by omega,
    show min x y + (y-min x y) = y by omega,raise_lower hl,raise_lower hr]
  congr 1
  omega

theorem encode_decode {a k : ℕ} {p : Param} (h : (params a k).valid p) :
    encode (decode p) = p := by
  rcases p with ⟨⟨l,r⟩,⟨⟨u,v⟩,⟨d,e⟩⟩⟩
  have huv : u = 0 ∨ v = 0 := h.2.1
  simp [encode,decode,lower_raise]
  omega

theorem valid_decode {a k : ℕ} {p : Param} (h : (params a k).valid p) :
    (decode p).valid a k := by
  rcases p with ⟨⟨l,r⟩,⟨⟨u,v⟩,⟨d,e⟩⟩⟩
  obtain ⟨⟨⟨hl,hpl⟩,⟨hr,hpr⟩⟩,_⟩ := h
  simp only [Row.valid,decode,raise_sorted]
  exact ⟨by simpa [raise] using hl,by simpa [raise] using hr,hpl,hpr,by omega,by omega⟩

theorem valid_encode {a k : ℕ} {p : Row} (h : p.valid a k) :
    (params a k).valid (encode p) := by
  obtain ⟨hl,hr,hpl,hpr,_⟩ := h
  have hl' := (raise_sorted p.x (lower p.x p.left)).mp
    (by rw [raise_lower hpl]; exact hpl)
  have hr' := (raise_sorted p.y (lower p.y p.right)).mp
    (by rw [raise_lower hpr]; exact hpr)
  exact ⟨⟨⟨by simpa [encode,lower,params,Family.prod,arm] using hl,hl'⟩,
           ⟨by simpa [encode,lower,params,Family.prod,arm] using hr,hr'⟩⟩,
    (show p.x - min p.x p.y = 0 ∨ p.y - min p.x p.y = 0 by omega),trivial,trivial⟩

theorem weight_decode {a k : ℕ} {p : Param} (h : (params a k).valid p) :
    (decode p).weight = (params a k).weight p := by
  rcases p with ⟨⟨l,r⟩,⟨⟨u,v⟩,⟨d,e⟩⟩⟩
  have hl : l.length = a := h.1.1.1
  have hr : r.length = k := h.1.2.1
  simp only [Row.weight,decode,raise_sum,hl,hr,params,Family.prod,arm,ray,axes]
  rw [show S a k - 1 = a+k+3 by unfold S; omega]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

/-- Exhaustive finite set of the antitone labellings of total weight N. -/
def labellings (a k N : ℕ) : Finset Row := ((params a k).fibre N).image decode

theorem mem_labellings {a k N : ℕ} {p : Row} :
    p ∈ labellings a k N ↔ p.valid a k ∧ p.weight = N := by
  rw [labellings,Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hv,hw⟩ := (params a k).mem.mp hq
    exact ⟨valid_decode hv,(weight_decode hv).trans hw⟩
  · rintro ⟨hv,hw⟩
    have hp := valid_encode hv
    refine ⟨encode p,(params a k).mem.mpr ⟨hp,?_⟩,decode_encode hv⟩
    rw [← weight_decode hp,decode_encode hv,hw]

theorem labellings_card (a k N : ℕ) :
    (labellings a k N).card = ((params a k).fibre N).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  rw [← encode_decode ((params a k).mem.mp hp).1,he,encode_decode ((params a k).mem.mp hq).1]

def path (a k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (labellings a k N).card)

theorem coeff_path (a k N : ℕ) :
    PowerSeries.coeff N (path a k) = (labellings a k N).card := PowerSeries.coeff_mk _ _

theorem path_eq (a k : ℕ) : path a k = (params a k).series := by
  apply PowerSeries.ext
  intro N
  rw [coeff_path,Family.coeff,labellings_card]

/-- All lengths, including a=0 or k=0. -/
theorem formula (a k : ℕ) :
    path a k *
      ((Poles.Q ℂ a * Poles.Q ℂ k * Poles.factor ℂ 1 *
        Poles.factor ℂ (a+2) * Poles.factor ℂ (k+2) *
        Poles.factor ℂ (S a k-1) : ℂ[X]) : PowerSeries ℂ) =
      (Poles.factor ℂ (S a k) : PowerSeries ℂ) := by
  rw [path_eq,params,Family.series_prod,Family.series_prod,Family.series_prod,
    Family.series_prod,axes_series,grid,Family.series_prod]
  simp only [Polynomial.coe_mul]
  have hn : 0 < S a k - 1 := by unfold S; omega
  trans ((arm a).series * (Poles.Q ℂ a : PowerSeries ℂ)) *
        ((arm k).series * (Poles.Q ℂ k : PowerSeries ℂ)) *
        ((ray 1 (by decide)).series * (Poles.factor ℂ 1 : PowerSeries ℂ)) *
        ((ray (a+2) (by omega)).series * (Poles.factor ℂ (a+2) : PowerSeries ℂ)) *
        ((ray (k+2) (by omega)).series * (Poles.factor ℂ (k+2) : PowerSeries ℂ)) *
        ((ray (S a k - 1) hn).series * (Poles.factor ℂ (S a k-1) : PowerSeries ℂ)) *
        (Poles.factor ℂ (S a k) : PowerSeries ℂ)
  · ac_rfl
  · simp only [arm_clear,ray_clear,one_mul]

/-! The raw labels are in the order of the original path. -/

def word (a k : ℕ) : List Bool :=
  List.replicate a true ++ false :: true :: List.replicate k false

def Row.read (p : Row) : List ℕ := p.left.reverse ++ p.x :: p.z :: p.y :: p.right

theorem read_weight (p : Row) : p.read.sum = p.weight := by
  simp only [Row.read,Row.weight,List.sum_append,List.sum_reverse,List.sum_cons]
  omega

theorem sorted_step (x y : ℕ) (l : List ℕ) :
    (x :: y :: l).Pairwise (· ≤ ·) ↔ x ≤ y ∧ (y :: l).Pairwise (· ≤ ·) := by
  rw [List.pairwise_cons,List.forall_mem_cons]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hxy,h⟩
    exact ⟨⟨hxy,fun z hz => le_trans hxy ((List.pairwise_cons.mp h).1 z hz)⟩,h⟩

theorem fits_left (l : List ℕ) (x : ℕ) (t : List ℕ) (w : List Bool) :
    Fibres.Fits (List.replicate l.length true ++ w) (l.reverse ++ x :: t) ↔
      (x :: l).Pairwise (· ≤ ·) ∧ Fibres.Fits w (x :: t) := by
  induction l generalizing x t w with
  | nil => simp
  | cons y l ih =>
    rw [List.length_cons,List.replicate_succ',List.reverse_cons,List.append_assoc,List.append_assoc]
    simp only [List.singleton_append,ih,Fibres.Fits,ite_true,sorted_step]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩

theorem fits_right (r : List ℕ) (y : ℕ) :
    Fibres.Fits (List.replicate r.length false) (y :: r) ↔
      (y :: r).Pairwise (· ≤ ·) := by
  induction r generalizing y with
  | nil => simp [Fibres.Fits]
  | cons z r ih =>
    rw [List.length_cons,List.replicate_succ,sorted_step]
    simp [Fibres.Fits,ih]

theorem valid_iff {a k : ℕ} (p : Row) (hl : p.left.length = a) (hr : p.right.length = k) :
    p.valid a k ↔ Fibres.Fits (word a k) p.read := by
  subst a k
  rw [Row.valid,word,Row.read,fits_left]
  simp only [Fibres.Fits,Bool.false_eq_true,ite_false,ite_true,fits_right,true_and]
  exact ⟨fun h => ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2.2,h.2.1,h.2.2.1⟩⟩

theorem read_inj {p q : Row} (hl : p.left.length = q.left.length)
    (he : p.read = q.read) : p = q := by
  have h := List.append_inj he (by simpa using hl)
  rw [List.reverse_inj,List.cons.injEq,List.cons.injEq,List.cons.injEq] at h
  cases p
  cases q
  simp only [Row.mk.injEq] at *
  exact ⟨h.1,h.2.2.2.2,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem split_labels {a k : ℕ} {l : List ℕ} (h : Fibres.Fits (word a k) l) :
    ∃ p : Row, p.valid a k ∧ p.read = l := by
  have hl := Fibres.fits_length h
  simp only [word,List.length_append,List.length_replicate,List.length_cons] at hl
  have hleft : (l.take a).reverse.length = a := by
    rw [List.length_reverse,List.length_take]; omega
  have ht : (l.drop a).length = k+3 := by rw [List.length_drop]; omega
  obtain ⟨x,t,hx⟩ := List.exists_of_length_succ _ ht
  rw [hx,List.length_cons,Nat.succ.injEq] at ht
  obtain ⟨z,u,rfl⟩ := List.exists_of_length_succ _ ht
  rw [List.length_cons,Nat.succ.injEq] at ht
  obtain ⟨y,r,rfl⟩ := List.exists_of_length_succ _ ht
  rw [List.length_cons,Nat.succ.injEq] at ht
  let p : Row := ⟨(l.take a).reverse,r,x,z,y⟩
  have he : p.read = l := by
    simp only [p,Row.read,List.reverse_reverse,← hx,List.take_append_drop]
  exact ⟨p,(valid_iff p hleft ht).mpr (by rw [he]; exact h),he⟩

def labels (a k N : ℕ) : Finset (List ℕ) := (labellings a k N).image Row.read

theorem mem_labels {a k N : ℕ} {l : List ℕ} :
    l ∈ labels a k N ↔ Fibres.Fits (word a k) l ∧ l.sum = N := by
  rw [labels,Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hv,hw⟩ := mem_labellings.mp hp
    exact ⟨(valid_iff p hv.1 hv.2.1).mp hv,(read_weight p).trans hw⟩
  · rintro ⟨hf,hw⟩
    obtain ⟨p,hv,rfl⟩ := split_labels hf
    exact ⟨p,mem_labellings.mpr ⟨hv,(read_weight p).symm.trans hw⟩,rfl⟩

theorem coeff_labels (a k N : ℕ) :
    PowerSeries.coeff N (path a k) = (labels a k N).card := by
  rw [coeff_path,labels]
  have hi : Set.InjOn Row.read (↑(labellings a k N)) := by
    intro p hp q hq he
    exact read_inj ((mem_labellings.mp hp).1.1.trans (mem_labellings.mp hq).1.1.symm) he
  rw [Finset.card_image_of_injOn hi]

end PathPeriods.ExceptionalCount
