module

public import PathPeriods.PathBatch

@[expose] public section
noncomputable section

namespace PathPeriods.PathBatch
open Packed WordSample Word WordFull SearchIndex SearchRegion TripleScreen

def needed (a m q : ℕ) (v : List Bool) : Prop :=
  q ≤ a ∨ q = a+m+1 ∨ (q ≠ a+1 ∧ v[q-a-2]? = some true)

def demand (w z : ℕ) (t : Tree) (a m q : ℕ) :=
  if q ≤ a ∨ q = a+m+1 then dup w z t
  else if q = a+1 then 0 else mark w z t (q-a-2)

theorem demand_eq (w z : ℕ) (t : Tree) (a m q : ℕ) :
    demand w z t a m q =
      pack w (words t) (fun v => if q ≤ a ∨ q = a+m+1 then z
        else if q = a+1 then 0 else if v[q-a-2]? = some true then z else 0) := by
  unfold demand
  by_cases h : q ≤ a ∨ q = a+m+1
  · simp only [ite_eq_left h,dup_eq]
  · by_cases e : q = a+1
    · simp only [ite_eq_right h,ite_eq_left e,pack_zero]
    · simp only [ite_eq_right h,ite_eq_right e,mark_eq]

def bits (x a m : ℕ) := (if x = 2 then 1 else 3)*(m*(a+m+1))+1
def cutBit (x a m : ℕ) := bits x a m + (if x = 2 then 1 else 3)*(a+m+1) + 1

def batch (x a m : ℕ) (t : Tree) (p e : ℕ) :=
  let b := bits x a m
  let j := cutBit x a m
  let w := width b j
  let z := 2^j
  let q := p^e
  let d := (phi x p e)^((a+m+1)/q)
  let v := row w x (.put false t) a
  let u := ((z/d+1)*v &&& dup w (z-1) t) + dup w (z-2^b) t
  let req := demand w z t a m q
  let good := u ||| matchWord w z t (mono m) ||| matchWord w z t (skip m)
  (good &&& req) == req

theorem v_bound {x a m : ℕ} (hx : 1 < x) (hu : x ≤ 5) {v : List Bool}
    (h : v.length+1=m) : V x a (false::v) < 2^(bits x a m) := by
  apply (limit hx ..).trans_lt
  rw [List.length_cons,h,bits]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  rw [pow_mul 2]
  apply Nat.pow_le_pow_left
  split <;> norm_num <;> omega

theorem pick {t : Tree} {v : List Bool} {m a q i j w : ℕ}
    (hi : i < (words t).length) (hv : (words t)[i] = v) (hw : j < w)
    (hn : needed a m q v) : (demand w (2^j) t a m q).testBit (w*i+j) = true := by
  rw [demand_eq,bit _ hi j hw,hv]
  · unfold needed at hn
    split
    · simp
    · rename_i h
      have he := hn.resolve_left (fun e => h (.inl e))
      obtain ⟨h1,h2⟩ := he.resolve_left (fun e => h (.inr e))
      simp [h1,h2]
  · intro y _
    have h0 : 0 < (2:ℕ)^w := by positivity
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
    split_ifs <;> omega

theorem unmarked {t : Tree} {v s : List Bool} {i j w : ℕ}
    (hi : i < (words t).length) (hv : (words t)[i] = v) (hw : j < w) (h : v ≠ s) :
    (matchWord w (2^j) t s).testBit (w*i+j) = false := by
  rw [match_eq,bit _ hi j hw,hv,ite_eq_right h]
  · simp
  · intro y _
    have h0 : 0 < (2:ℕ)^w := by positivity
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
    split <;> omega

theorem checked {t : Tree} {v : List Bool} {m a p e x : ℕ}
    (ht : Same t m) (hv : v ∈ words t) (hx : 1 < x) (hu : x ≤ 5)
    (hs : v ≠ mono (m+1)) (hn : v ≠ skip (m+1))
    (hd : needed a (m+1) (p^e) v) (h : batch x a (m+1) t p e = true) :
    ¬(phi x p e)^((a+(false::v).length+1)/(p^e)) ∣ V x a (false::v) := by
  let b := bits x a (m+1)
  let j := cutBit x a (m+1)
  let w := width b j
  let z := 2^j
  let d := (phi x p e)^((a+(m+1)+1)/(p^e))
  let f := fun u => V x a (false :: u)
  intro bad
  rw [List.length_cons,ht v hv] at bad
  obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hv
  have hj : b ≤ j := by unfold j cutBit b; omega
  have hw : j < w := by unfold w width; omega
  have hf (u) (h : u ∈ words t) : f u < 2^b := v_bound hx hu (congrArg Nat.succ (ht u h))
  have ha := no_carry (t:=j) (m:=d) hj hf hi (by rw [hi'];exact bad)
  change (alarm (words t) b j d f).testBit (w*i+j) = false at ha
  have he :
      ((alarm (words t) b j d f ||| matchWord w z t (mono (m+1)) |||
      matchWord w z t (skip (m+1))) &&& demand w z t a (m+1) (p^e)) =
      demand w z t a (m+1) (p^e) := by
    have hr : row w x (.put false t) a = pack w (words t) f := by
      rw [row_eq hx (ht.put false),words,mapping]
    have e := beq_iff_eq.mp h
    change (( _ + _ ||| _ ||| _ ) &&& _) = _ at e
    rw [hr,dup_eq,dup_eq] at e
    exact e
  have g := congrArg (fun y => Nat.testBit y (w*i+j)) he
  simp only [Nat.testBit_and,Nat.testBit_or,ha,show z=2^j from rfl,
    unmarked hi hi' hw hs,unmarked hi hi' hw hn,pick hi hi' hw hd] at g
  contradiction

end PathPeriods.PathBatch
