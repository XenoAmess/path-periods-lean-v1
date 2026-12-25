module

public import PathPeriods.BatchSlice
public import PathPeriods.Light

@[expose] public section
noncomputable section

namespace PathPeriods.Light
def convert : Tree → PathBatch.Tree
  | .tip => .tip
  | .put b t => .put b (convert t)
  | .cat l r => .cat (convert l) (convert r)

theorem fac_same (x n : ℕ) : TripleValue.fac x n = fac x n := by
  induction n <;> simp_all [TripleValue.fac,fac]

theorem g_same (x i j : ℕ) : TripleValue.g x i j = g x i j := by
  simp [TripleValue.g,g,fac_same]

theorem count_same (t : Tree) : PathBatch.count (convert t) = count t := by
  induction t <;> simp_all [PathBatch.count,convert,count]

theorem dep_same (t : Tree) : PathBatch.dep (convert t) = dep t := by
  induction t <;> simp_all [PathBatch.dep,convert,dep]

theorem dup_same (w z : ℕ) (t : Tree) : PathBatch.dup w z (convert t) = dup w z t := by
  induction t <;> simp_all [PathBatch.dup,convert,dup,count_same]

theorem mark_same (w z i : ℕ) (t : Tree) :
    PathBatch.mark w z (convert t) i = mark w z t i := by
  induction t generalizing i with
  | tip => rfl
  | put b t ih => cases i <;> simp [convert,PathBatch.mark,mark,dup_same,ih]
  | cat l r hl hr => simp [convert,PathBatch.mark,mark,count_same,hl,hr]

theorem match_same (w z : ℕ) (t : Tree) (s : List Bool) :
    PathBatch.matchWord w z (convert t) s = matchWord w z t s := by
  induction t generalizing s with
  | tip => cases s <;> rfl
  | put b t ih => cases s <;> simp [convert,PathBatch.matchWord,matchWord,ih]
  | cat l r hl hr => simp [convert,PathBatch.matchWord,matchWord,count_same,hl,hr]

theorem row_same (w x : ℕ) (t : Tree) (i : ℕ) :
    PathBatch.row w x (convert t) i = row w x t i := by
  induction t generalizing i with
  | tip => rfl
  | put b t ih => cases b <;> simp [convert,PathBatch.row,row,dep_same,g_same,ih]
  | cat l r hl hr => simp [convert,PathBatch.row,row,count_same,hl,hr]

theorem demand_same (w z : ℕ) (t : Tree) (a m q : ℕ) :
    PathBatch.demand w z (convert t) a m q = demand w z t a m q := by
  simp only [PathBatch.demand,demand,dup_same,mark_same]

theorem batch_same (x a m : ℕ) (t : Tree) (p e : ℕ) :
    PathBatch.batch x a m (convert t) p e = batch x a m t p e := by
  unfold PathBatch.batch batch
  simp only [show PathBatch.Tree.put false (convert t) = convert (.put false t) from rfl,
    row_same,dup_same,demand_same,match_same]
  rfl

theorem passes_same (a m : ℕ) (t : Tree) :
    PathBatch.passes a m (convert t) = passes a m t := by
  simp only [PathBatch.passes,passes,batch_same]
  rfl

theorem fixed_same (s : List Bool) : convert (fixed s) = PathBatch.fixed s := by
  induction s <;> simp_all [convert,fixed,PathBatch.fixed]

theorem free_same (s : List Bool) (k : ℕ) : convert (free s k) = PathBatch.free s k := by
  induction k <;> simp_all [convert,free,PathBatch.free,fixed_same]

theorem few_same (k : ℕ) (b : Bool) (d : ℕ) :
    convert (few k b d) = PathBatch.few k b d := by
  induction k generalizing b d with
  | zero => rfl
  | succ k ih => cases d <;> simp [convert,few,PathBatch.few,ih]

theorem early_same (k d : ℕ) : convert (early k d) = PathBatch.early k d := by
  induction d <;> simp_all [convert,early,PathBatch.early,few_same]

theorem delay_same (u : ℕ) (t : Tree) :
    convert (delay u t) = PathBatch.delay u (convert t) := by
  induction u <;> simp_all [convert,delay,PathBatch.delay]

theorem liftFree {a m k : ℕ} {s : List Bool} (h : passes a m (free s k) = true) :
    PathBatch.passes a m (PathBatch.free s k) = true := by
  rw [← free_same,passes_same,h]

theorem liftFew {a m u k : ℕ} (h : passes a m (delay u (few k false 2)) = true) :
    PathBatch.passes a m (PathBatch.delay u (PathBatch.few k false 2)) = true := by
  rw [← few_same,← delay_same,passes_same,h]

theorem liftEarly {a m u k d : ℕ} (h : passes a m (delay u (early k d)) = true) :
    PathBatch.passes a m (PathBatch.delay u (PathBatch.early k d)) = true := by
  rw [← early_same,← delay_same,passes_same,h]

end PathPeriods.Light
