module

public import PathPeriods.BatchSlice

@[expose] public section
noncomputable section

namespace PathPeriods.BatchTop
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s36a504u25 : After 36 504 25 10 :=
  after_end 504 25 10 (by decide) (by decide) (by decide +kernel)

theorem s36a504u19 : After 36 504 19 16 :=
  after_step 504 19 10 5 (by decide) (by decide) (by decide +kernel) s36a504u25

theorem s36a504u13 : After 36 504 13 22 :=
  after_step 504 13 16 5 (by decide) (by decide) (by decide +kernel) s36a504u19

theorem s36a504u8 : After 36 504 8 27 :=
  after_step 504 8 22 4 (by decide) (by decide) (by decide +kernel) s36a504u13

theorem s36a504u4 : After 36 504 4 31 :=
  after_step 504 4 27 3 (by decide) (by decide) (by decide +kernel) s36a504u8

theorem s36a504u0 : After 36 504 0 35 :=
  after_step 504 0 31 3 (by decide) (by decide) (by decide +kernel) s36a504u4

theorem row36a504n1 : Block 36 504 1 :=
  after_row 504 35 (by decide) s36a504u0

end PathPeriods.BatchTop
