module

public import PathPeriods.WordCount
public import PathPeriods.WordSeries

@[expose] public section
noncomputable section

namespace PathPeriods.WordConditional

open Word
open scoped Classical

/-- Only the labels after t contribute to N. -/
def rows (w : W) (t N : ℕ) :=
  (Count.box N w.length).filter (fun l => Fits w (t::l) ∧ l.sum = N)

theorem fits_length {w : W} {l : List ℕ} (h : Fits w l) :
    l.length = w.length+1 := by
  induction w generalizing l with
  | nil =>
    match l with
    | [] | _ :: _ :: _ => contradiction
    | [_] => rfl
  | cons e w ih =>
    obtain ⟨s,b⟩ := e
    match l with
    | [] | [_] => contradiction
    | x :: y :: u =>
      rw [Fits] at h
      exact congrArg Nat.succ (ih h.2)

theorem mem_rows {w : W} {t N : ℕ} {l : List ℕ} :
    l ∈ rows w t N ↔ Fits w (t::l) ∧ l.sum = N := by
  rw [rows,Finset.mem_filter,Count.mem_box]
  refine ⟨And.right,?_⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨Nat.succ.inj (fits_length h),fun _ hx => List.le_sum_of_mem hx⟩,h,rfl⟩

theorem mem_full {w : W} {N : ℕ} {l : List ℕ} :
    l ∈ labels w N ↔ Fits w l ∧ l.sum = N := by
  rw [labels,Finset.mem_filter,Count.mem_box]
  refine ⟨And.right,?_⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨fits_length h,fun _ hx => List.le_sum_of_mem hx⟩,h,rfl⟩

def tail (w : W) (t : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (rows w t N).card)

def box (w : W) (t N : ℕ) :=
  (labels w N).filter (fun l => t ≤ l.headD 0)

def bound (w : W) (t : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun N => (box w t N).card)

theorem start (w : W) : bound w 0 = F 0 w := by
  simp [bound,box,F,prepend]

theorem nil (t : ℕ) : tail [] t = 1 := by
  apply PowerSeries.ext
  intro N
  rw [tail,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  have h : rows [] t N = if N = 0 then {[]} else ∅ := by
    ext l
    cases l with
    | nil => split <;> simp_all [mem_rows,Fits,eq_comm]
    | cons => split <;> simp [mem_rows,Fits]
  rw [h]
  split <;> simp

theorem lower (b : Bool) (w : W) (t : ℕ) :
    tail ((false,b)::w) t = bound w (t+b.toNat) := by
  have he (N : ℕ) : rows ((false,b)::w) t N = box w (t+b.toNat) N := by
    ext l
    rw [mem_rows,box,Finset.mem_filter,mem_full]
    cases l with
    | nil =>
      have hn : ¬Fits w [] := by intro hf; simpa using fits_length hf
      simp [Fits,hn]
    | cons v l => simp [Fits,and_comm,and_left_comm]
  simp only [tail,he,bound]

theorem upper (b : Bool) (w : W) (t : ℕ) :
    tail ((true,b)::w) t + bound w (t+(!b).toNat) = F 0 w := by
  let u := t+(!b).toNat
  have he (N : ℕ) :
      rows ((true,b)::w) t N = (labels w N).filter (fun l => ¬ u ≤ l.headD 0) := by
    ext l
    rw [mem_rows,Finset.mem_filter,mem_full]
    cases l with
    | nil =>
      have hn : ¬Fits w [] := by intro hf; simpa using fits_length hf
      simp [Fits,hn]
    | cons v l =>
      have hv : (v+b.toNat ≤ t) ↔ ¬ u ≤ v := by
        unfold u
        cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,
          Bool.toNat_false] <;> omega
      simp only [Fits,ite_true,hv,List.headD_cons]
      tauto
  apply PowerSeries.ext
  intro N
  rw [map_add,tail,bound,F,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk,
      he,add_comm,← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℂ))
    (Finset.card_filter_add_card_filter_not (s:=labels w N) (fun l => u ≤ l.headD 0))

private theorem fixed (w : W) (t N : ℕ) :
    (((box w t N).filter (fun l => ¬ t+1 ≤ l.headD 0)).card : ℂ) =
      if t ≤ N then ((rows w t (N-t)).card : ℂ) else 0 := by
  have hs {l : List ℕ} (hl : l ∈ (box w t N).filter (fun l => ¬ t+1 ≤ l.headD 0)) :
      ∃ r : List ℕ, l = t::r ∧ Fits w (t::r) ∧ t+r.sum=N := by
    simp only [box,Finset.mem_filter,mem_full] at hl
    cases l with
    | nil => simpa using fits_length hl.1.1.1
    | cons v l =>
      simp only [List.headD_cons,List.sum_cons] at hl
      obtain rfl : v = t := by omega
      exact ⟨l,rfl,hl.1.1⟩
  split
  next h =>
    symm
    apply congrArg (fun n : ℕ => (n : ℂ))
    apply Finset.card_bij (fun l _ => t::l)
    · intro l hl
      obtain ⟨hf,hw⟩ := mem_rows.mp hl
      simp [box,mem_full,hf,hw,Nat.add_sub_of_le h]
    · exact fun _ _ _ _ e => (List.cons.inj e).2
    · intro l hl
      obtain ⟨r,rfl,hf,hw⟩ := hs hl
      exact ⟨r,mem_rows.mpr ⟨hf,by omega⟩,rfl⟩
  next h =>
    have hz : (box w t N).filter (fun l => ¬ t+1 ≤ l.headD 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨r,_,_,hw⟩ := hs hl
      omega
    rw [hz,Finset.card_empty,Nat.cast_zero]

/-- Difference of consecutive lower bounds. No infinite sum exchange is needed. -/
theorem step (w : W) (t : ℕ) :
    bound w (t+1) + tail w t * PowerSeries.X^t = bound w t := by
  apply PowerSeries.ext
  intro N
  rw [map_add,PowerSeries.coeff_mul_X_pow',bound,bound,tail]
  simp only [PowerSeries.coeff_mk]
  rw [← fixed,← Nat.cast_add]
  have h : box w (t+1) N = (box w t N).filter (fun l => t+1 ≤ l.headD 0) := by
    ext l
    simp only [box,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [h]
  exact congrArg (fun n : ℕ => (n : ℂ))
    (Finset.card_filter_add_card_filter_not (s:=box w t N) (fun l => t+1 ≤ l.headD 0))

end PathPeriods.WordConditional
