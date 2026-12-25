module

public import PathPeriods.BatchTree

@[expose] public section
noncomputable section

namespace PathPeriods.BatchSmall
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem pilot : Part 16 221 [false,true,false,true] :=
  @free_part 221 11 [false,true,false,true] (by decide) (by decide) (by decide +kernel)

end PathPeriods.BatchSmall
