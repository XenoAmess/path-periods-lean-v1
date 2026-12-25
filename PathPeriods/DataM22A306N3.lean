module

public import PathPeriods.Light

@[expose] public section
noncomputable section

namespace PathPeriods.Light
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem cs22a306u0 : passes 306 22 (delay 0 (few 21 false 2)) = true := by decide +kernel
theorem cs22a307u0 : passes 307 22 (delay 0 (few 21 false 2)) = true := by decide +kernel
theorem cs22a308u0 : passes 308 22 (delay 0 (few 21 false 2)) = true := by decide +kernel

end PathPeriods.Light
