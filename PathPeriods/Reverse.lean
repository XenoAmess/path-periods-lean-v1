module

public import PathPeriods.Fibres
public import PathPeriods.Count
public import PathPeriods.PathGeometry
public import PathPeriods.Quasi

@[expose] public section

namespace PathPeriods.Reverse

open Fibres Geometry Quasi
open scoped Classical
noncomputable section

/-- Change every direction, keeping the order of the edges fixed. -/
def dual (ss : List Bool) := ss.map Bool.not

/-- Change the order of the vertices, hence also the reading of every sign. -/
def flip (ss : List Bool) := dual ss.reverse

theorem flip_involutive (ss : List Bool) : flip (flip ss) = ss := by
  simp [flip, dual, List.map_reverse, Function.comp_def]

theorem flip_length (ss : List Bool) : (flip ss).length = ss.length := by
  simp [flip, dual]

theorem flip_prepend (a : ℕ) (ss : List Bool) :
    flip (List.replicate a true ++ ss) = flip ss ++ List.replicate a false := by
  simp [flip, dual]

theorem flip_word (a b c : ℕ) : flip (word a b c) = dual (word c b a) := by
  simp [flip, word, List.append_assoc]

private theorem append_last {ss : List Bool} {xs : List ℕ} {x y : ℕ} {s : Bool}
    (h : Fits ss (xs ++ [y])) (he : if s then x ≤ y else y ≤ x) :
    Fits (ss ++ [s]) (xs ++ [y,x]) := by
  induction xs generalizing ss with
  | nil =>
    cases ss with
    | nil => exact ⟨he, trivial⟩
    | cons => contradiction
  | cons u us ih =>
    cases ss with
    | nil => cases us <;> contradiction
    | cons t ts =>
      cases us with
      | nil => exact ⟨h.1, ih (ss := ts) h.2⟩
      | cons => exact ⟨h.1, ih (ss := ts) h.2⟩

private theorem fits_to {ss : List Bool} {xs : List ℕ} (h : Fits ss xs) :
    Fits (flip ss) xs.reverse := by
  induction ss generalizing xs with
  | nil =>
    match xs with
    | [_] => trivial
    | [] | _ :: _ :: _ => contradiction
  | cons s ss ih =>
    match xs with
    | [] | [_] => contradiction
    | x :: y :: ys =>
      have ht := ih (xs := y :: ys) h.2
      rw [List.reverse_cons] at ht
      have he : if !s then x ≤ y else y ≤ x := by
        cases s <;> exact h.1
      simpa only [flip, dual, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using
        append_last (s := !s) ht he

theorem fits_iff (ss : List Bool) (xs : List ℕ) :
    Fits (flip ss) xs.reverse ↔ Fits ss xs := by
  refine ⟨fun h => ?_, fits_to⟩
  simpa only [flip_involutive, List.reverse_reverse] using fits_to h

theorem weight_iff (ss : List Bool) (xs : List ℕ) (N : ℕ) :
    (Fits (flip ss) xs.reverse ∧ xs.reverse.sum = N) ↔ (Fits ss xs ∧ xs.sum = N) := by
  rw [fits_iff, List.sum_reverse]

/-- Every weak labelling of weight N, including the zero weight. -/
def labels (ss : List Bool) (N : ℕ) :=
  (Count.box N (ss.length+1)).filter (fun xs => Fits ss xs ∧ xs.sum = N)

theorem mem_labels {ss : List Bool} {xs : List ℕ} {N : ℕ} :
    xs ∈ labels ss N ↔ Fits ss xs ∧ xs.sum = N := by
  rw [labels, Finset.mem_filter, Count.mem_box]
  refine ⟨fun h => h.2, ?_⟩
  rintro ⟨hf,rfl⟩
  exact ⟨⟨fits_length hf, fun _ hx => List.le_sum_of_mem hx⟩, hf, rfl⟩

theorem mem_reverse (ss : List Bool) (xs : List ℕ) (N : ℕ) :
    xs.reverse ∈ labels (flip ss) N ↔ xs ∈ labels ss N := by
  rw [mem_labels, mem_labels, weight_iff]

theorem card_eq (ss : List Bool) (N : ℕ) :
    (labels (flip ss) N).card = (labels ss N).card := by
  refine Finset.card_bij' (fun xs _ => xs.reverse) (fun xs _ => xs.reverse) ?_ ?_ ?_ ?_
  · intro xs hx
    simpa only [flip_involutive] using (mem_reverse (flip ss) xs N).mpr hx
  · exact fun xs hx => (mem_reverse ss xs N).mpr hx
  · exact fun xs _ => List.reverse_reverse xs
  · exact fun xs _ => List.reverse_reverse xs

def counts (ss : List Bool) (N : ℕ) : ℂ := (labels ss N).card

theorem counts_eq (ss : List Bool) : counts (flip ss) = counts ss := by
  funext N
  rw [counts, counts, card_eq]

theorem period_iff (ss : List Bool) (t : ℕ) :
    HasPeriod (counts (flip ss)) t ↔ HasPeriod (counts ss) t := by
  rw [counts_eq]

section Transport

variable {X Y : Type*} [Fintype X] [Fintype Y] {E : X → X → Prop} {F : Y → Y → Prop}

private theorem pull_slice (e : X ≃ Y) (he : ∀ i j, E i j ↔ F (e i) (e j))
    {x : Y → ℝ} (hx : Slice F x) : Slice E (fun i => x (e i)) :=
  ⟨⟨fun i => hx.1.1 (e i), fun i j h => hx.1.2 _ _ ((he i j).mp h)⟩,
    (e.sum_comp x).trans hx.2⟩

omit [Fintype X] [Fintype Y] in
private theorem symm_edge (e : X ≃ Y) (he : ∀ i j, E i j ↔ F (e i) (e j)) :
    ∀ i j, F i j ↔ E (e.symm i) (e.symm j) := by
  intro i j
  simp only [he, Equiv.apply_symm_apply]

theorem pull_vertex (e : X ≃ Y) (he : ∀ i j, E i j ↔ F (e i) (e j))
    {x : Y → ℝ} (hx : Vertex F x) : Vertex E (fun i => x (e i)) := by
  refine ⟨pull_slice e he hx.1, ?_⟩
  intro y z a b hy hz ha hb hab h
  have hh := hx.2 _ _ a b (pull_slice e.symm (symm_edge e he) hy)
    (pull_slice e.symm (symm_edge e he) hz) ha hb hab (fun j => by
      simpa only [Equiv.apply_symm_apply] using h (e.symm j))
  funext i
  simpa only [Equiv.symm_apply_apply] using congrFun hh (e i)

private theorem push_clears (e : X ≃ Y) (he : ∀ i j, E i j ↔ F (e i) (e j))
    {d : ℕ} (h : ∀ x : X → ℝ, Vertex E x → Clears d x) :
    ∀ y : Y → ℝ, Vertex F y → Clears d y := by
  intro y hy j
  simpa only [Equiv.apply_symm_apply] using h _ (pull_vertex e he hy) (e.symm j)

theorem transport_clears (e : X ≃ Y) (he : ∀ i j, E i j ↔ F (e i) (e j)) (d : ℕ) :
    (∀ x : X → ℝ, Vertex E x → Clears d x) ↔
    (∀ y : Y → ℝ, Vertex F y → Clears d y) :=
  ⟨push_clears e he, push_clears e.symm (symm_edge e he)⟩

end Transport

abbrev V (ss : List Bool) := Fin (ss.length+1)

def edge (ss : List Bool) (i j : V ss) : Prop :=
  (i.val+1 = j.val ∧ ss[i.val]? = some true) ∨
  (j.val+1 = i.val ∧ ss[j.val]? = some false)

def reflect (ss : List Bool) : V ss ≃ V (flip ss) where
  toFun i := ⟨ss.length - i.val, by rw [flip_length]; omega⟩
  invFun j := ⟨ss.length - j.val, by omega⟩
  left_inv i := by apply Fin.ext; simp only; omega
  right_inv j := by
    have := flip_length ss
    apply Fin.ext
    simp only
    omega

theorem reflect_val (ss : List Bool) (i : V ss) :
    (reflect ss i).val = ss.length - i.val := rfl

private theorem reflect_sign {ss : List Bool} {i j : V ss} (h : i.val+1 = j.val) :
    (flip ss)[(reflect ss j).val]? = Option.map Bool.not ss[i.val]? := by
  rw [reflect_val, flip, dual, List.getElem?_map, List.getElem?_reverse (by omega),
    show ss.length - 1 - (ss.length - j.val) = i.val by omega]

theorem edge_iff (ss : List Bool) (i j : V ss) :
    edge ss i j ↔ edge (flip ss) (reflect ss i) (reflect ss j) := by
  constructor
  · rintro (⟨h,hs⟩|⟨h,hs⟩)
    · exact .inr ⟨by rw [reflect_val, reflect_val]; omega, by rw [reflect_sign h, hs]; rfl⟩
    · exact .inl ⟨by rw [reflect_val, reflect_val]; omega, by rw [reflect_sign h, hs]; rfl⟩
  · rintro (⟨h,hs⟩|⟨h,hs⟩)
    · rw [reflect_val, reflect_val] at h
      have h' : j.val+1 = i.val := by omega
      rw [reflect_sign h'] at hs
      exact .inr ⟨h', by cases he : ss[j.val]? with
        | none => simp [he] at hs
        | some b => cases b <;> simp_all⟩
    · rw [reflect_val, reflect_val] at h
      have h' : i.val+1 = j.val := by omega
      rw [reflect_sign h'] at hs
      exact .inl ⟨h', by cases he : ss[i.val]? with
        | none => simp [he] at hs
        | some b => cases b <;> simp_all⟩

def ClearsAll (ss : List Bool) (d : ℕ) :=
  ∀ x : V ss → ℝ, Vertex (edge ss) x → Clears d x

theorem clears_iff (ss : List Bool) (d : ℕ) :
    ClearsAll (flip ss) d ↔ ClearsAll ss d :=
  (transport_clears (reflect ss) (edge_iff ss) d).symm

/-- A prepended positive chain becomes an appended negative chain. -/
theorem prepend_append (a : ℕ) (ss : List Bool) :
    counts (flip ss ++ List.replicate a false) = counts (List.replicate a true ++ ss) ∧
    ∀ d, ClearsAll (flip ss ++ List.replicate a false) d ↔
      ClearsAll (List.replicate a true ++ ss) d := by
  rw [← flip_prepend]
  exact ⟨counts_eq _, clears_iff _⟩

/-- The same vertex indices in the existing three-run geometry. -/
def wordIndex (a b c : ℕ) : PathGeometry.V a b c ≃ V (word a b c) :=
  finCongr (by simp [word, Nat.add_assoc])

private theorem word_sign {a b c i : ℕ} (hi : i < a+b+c) :
    (word a b c)[i]? = some (if Intervals.minus a b (i+1) then false else true) := by
  unfold word Intervals.minus
  by_cases ha : i < a
  · rw [List.getElem?_append_left (by simpa using ha), List.getElem?_replicate,
      ite_eq_left ha, ite_eq_right (by omega)]
  rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
  by_cases hb : i < a+b
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
      ite_eq_left (by omega), ite_eq_left (by omega)]
  rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
    List.getElem?_replicate, ite_eq_left (by omega), ite_eq_right (by omega)]

theorem word_edge (a b c : ℕ) (i j : PathGeometry.V a b c) :
    PathGeometry.edge a b c i j ↔ edge (word a b c) (wordIndex a b c i) (wordIndex a b c j) := by
  unfold PathGeometry.edge edge
  simp only [wordIndex, finCongr_apply, Fin.val_cast]
  apply or_congr
  · apply and_congr_right
    intro h
    rw [word_sign (by omega)]
    by_cases hm : Intervals.minus a b (i.val+1) <;> simp [hm]
  · apply and_congr_right
    intro h
    rw [word_sign (by omega)]
    by_cases hm : Intervals.minus a b (j.val+1) <;> simp [hm]

theorem dual_counts (a b c : ℕ) :
    counts (dual (word a b c)) = counts (word c b a) := by
  rw [← flip_word, counts_eq]

theorem dual_period_iff (a b c t : ℕ) :
    HasPeriod (counts (dual (word a b c))) t ↔ HasPeriod (counts (word c b a)) t := by
  rw [dual_counts]

theorem dual_clears_iff (a b c d : ℕ) :
    ClearsAll (dual (word a b c)) d ↔
    (∀ x : PathGeometry.V c b a → ℝ, Vertex (PathGeometry.edge c b a) x → Clears d x) := by
  rw [← flip_word, clears_iff]
  exact (transport_clears (wordIndex c b a) (word_edge c b a) d).symm

theorem dual_sizes_iff (a b c d : ℕ) :
    ClearsAll (dual (word a b c)) d ↔ (∀ k, Intervals.hasSize c b a k → k ∣ d) :=
  (dual_clears_iff a b c d).trans PathGeometry.clears_iff

end
end PathPeriods.Reverse
