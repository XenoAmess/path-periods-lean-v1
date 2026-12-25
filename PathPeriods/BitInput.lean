module

public import PathPeriods.BitRoot
public import PathPeriods.BitPeriod
public import PathPeriods.WordClassification

@[expose] public section
noncomputable section

namespace PathPeriods.BitModel
open scoped Classical
variable {F G : Frame}
open Word BinaryPrefix

structure Input where
  a : ℕ
  v : List Bool

def suffix (x : Input) := false :: x.v
def m (x : Input) := (suffix x).length
def length (x : Input) := m x + Nat.log 2 (x.a+2)
def signBit (x : Input) (j _ : ℕ) : ℤ := if (suffix x)[j]? = some true then 1 else 0

def data : Frame where
  X := Input
  length := length
  scalars := {Input.a,m}
  arrays := {signBit}

def ratio (x : Input) :=
  D (WordFull.signs x.a (weak (suffix x))) / WordFull.T x.a (weak (suffix x))

def long (x : Input) := 6*m x^2 ≤ x.a
def shape (x : Input) := Inversions.I (suffix x) = 1
def total (x : Input) := x.a + m x + 2
def active (x : Input) := long x ∧ shape x ∧ total x % 2 = 0
def query (x : Input) := if active x then base (total x / 2) else 1
def fallback (x : Input) := if long x then 1 else ratio x

theorem input_bound : Width data Input.a := by
  refine ⟨_,.size,fun (x : Input) => ?_⟩
  have he : Nat.log 2 (x.a+2)+1 ≤ length x := by unfold length m suffix; simp
  exact le_trans (by omega : x.a ≤ x.a+2) ((Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (x.a+2)).le.trans (Nat.pow_le_pow_right (by decide) he))

theorem input : Fast data Input.a :=
  .reg (Set.mem_insert _ _) input_bound

theorem signs : Explicit data suffix := by
  have h : Small data m := (Small.size data).sub (fun x => Nat.le_add_right _ _)
  refine ⟨Fast.reg (F:=data) (f:=m) (Set.mem_insert_of_mem _ rfl) h.width,h,?_⟩
  intro G u pu j hj
  have e : Width G (fun z => (signBit (u z) (j z) 0).natAbs) := by
    refine ⟨_,.lit 1,fun z => ?_⟩
    simp only [signBit]
    split <;> decide
  have b := Fast.read (pu.arr signBit rfl) e hj (.lit _ 0)
  refine ((Fast.lit _ 0).cast.ltZ b).castEq fun z => ?_
  simp [signBit]
  split <;> simp_all

theorem is_long : Fast data long :=
  ((Fast.lit _ 6).mul (signs.len.pow (.lit _ 2) (.lit _ 2))).le input

theorem shape_iff (x : Input) : shape x ↔
    (suffix x)[1]? = some true ∧ ¬ ∃ i < m x, 1 < i ∧ (suffix x)[i]? = some true := by
  rcases x with ⟨a,v⟩
  simp only [shape,m,suffix,WordClassification.shape]
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨rfl,?_⟩
    rintro ⟨i,_,hi,h⟩
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    simp [List.getElem?_replicate] at h
  · rintro ⟨ht,h⟩
    cases v with
    | nil => simp at ht
    | cons b v =>
      have he : b = true := by simpa using ht
      subst b
      refine ⟨v.length,congrArg (List.cons true) ?_⟩
      apply List.ext_getElem (by simp)
      intro j hj hj'
      rw [List.getElem_replicate]
      by_contra e
      apply h
      exact ⟨j+2,by simp [hj],by omega,by simp [hj,
        Bool.eq_true_of_not_eq_false e]⟩

theorem is_shape : Fast data shape := by
  have l := idxPull data m
  have i := Fast.idx signs.bound
  have h := Fast.any (F:=data) (v:=fun x j => 1 < j ∧ (suffix x)[j]? = some true)
    signs.len signs.bound (((Fast.lit _ 1).lt i).and (signs.entry l i))
  exact ((signs.get (.lit _ 1)).and h.not).castEq (fun x => propext (shape_iff x).symm)

theorem all_bits : Width data total := by
  refine ⟨_,(Rate.size.add (.lit 1)).add (.lit 1),fun (x : Input) => ?_⟩
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x.a+2)
  have ht := hu.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.log 2 (x.a+2)+1 ≤ length x+1 by unfold length; omega))
  have hm : m x ≤ 2^(length x+1) :=
    (Nat.le_add_right (m x) (Nat.log 2 (x.a+2))).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  change total x ≤ 2^(length x+1+1)
  rw [pow_succ,mul_two]
  unfold total
  omega

theorem ask : Fast data query := by
  have H : Fast data total := (input.add signs.len).add (.lit _ 2)
  have B : Width data (fun x => total x / 2) := by
    obtain ⟨_,hp,h⟩ := all_bits
    exact ⟨_,hp,fun z => (Nat.div_le_self ..).trans (h z)⟩
  have e : Fast data active := is_long.and (is_shape.and ((H.mod (.lit _ 2)).eq (.lit _ 0)))
  let decActive : ∀ x : data.X, Decidable (active x) := fun _ => Classical.propDecidable _
  exact e.ite ((H.div (.lit _ 2)).base2 B) (.lit _ 1)

theorem small_case : Fast data fallback := by
  apply is_long.casesOnTest
  · exact (Fast.lit _ 1).castEq fun x => (ite_eq_left x.property).symm
  · have u := subPull data (fun x => ¬long x)
    have S := signs.up u
    have bound : Small (restrict data (fun x => ¬long x)) (fun z => z.val.a) := by
      apply ((Small.lit _ 6).mul (S.bound.mul S.bound)).sub
      intro z
      exact (not_le.mp (by simpa only [long,m,pow_two] using z.property :
        ¬6*((suffix z.val).length*(suffix z.val).length) ≤ z.val.a)).le
    have L := S.prefix (input.up u) bound
    refine (L.den.div L.period).castEq fun z => ?_
    dsimp only
    exact (congrArg (fun t => D (WordFull.signs z.val.a (weak (suffix z.val))) / t)
      (expand z.val.a (suffix z.val))).trans (ite_eq_right z.property).symm

end PathPeriods.BitModel
