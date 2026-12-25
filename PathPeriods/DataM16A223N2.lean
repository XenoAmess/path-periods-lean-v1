module

public import PathPeriods.Light

@[expose] public section
noncomputable section

namespace PathPeriods.Light
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem cpart16a223s0000 : passes 223 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a223s1000 : passes 223 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a223s0100 : passes 223 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a223s1100 : passes 223 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a223s0010 : passes 223 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a223s1010 : passes 223 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a223s0110 : passes 223 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a223s1110 : passes 223 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a223s0001 : passes 223 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a223s1001 : passes 223 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a223s0101 : passes 223 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a223s1101 : passes 223 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a223s0011 : passes 223 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a223s1011 : passes 223 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a223s0111 : passes 223 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a223s1111 : passes 223 16 (free [true,true,true,true] 11) = true := by decide +kernel
theorem cpart16a224s0000 : passes 224 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a224s1000 : passes 224 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a224s0100 : passes 224 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a224s1100 : passes 224 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a224s0010 : passes 224 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a224s1010 : passes 224 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a224s0110 : passes 224 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a224s1110 : passes 224 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a224s0001 : passes 224 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a224s1001 : passes 224 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a224s0101 : passes 224 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a224s1101 : passes 224 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a224s0011 : passes 224 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a224s1011 : passes 224 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a224s0111 : passes 224 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a224s1111 : passes 224 16 (free [true,true,true,true] 11) = true := by decide +kernel

end PathPeriods.Light
