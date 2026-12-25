module

public import PathPeriods.Light

@[expose] public section
noncomputable section

namespace PathPeriods.Light
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem cpart16a124s000 : passes 124 16 (free [false,false,false] 12) = true := by decide +kernel
theorem cpart16a124s100 : passes 124 16 (free [true,false,false] 12) = true := by decide +kernel
theorem cpart16a124s010 : passes 124 16 (free [false,true,false] 12) = true := by decide +kernel
theorem cpart16a124s110 : passes 124 16 (free [true,true,false] 12) = true := by decide +kernel
theorem cpart16a124s001 : passes 124 16 (free [false,false,true] 12) = true := by decide +kernel
theorem cpart16a124s101 : passes 124 16 (free [true,false,true] 12) = true := by decide +kernel
theorem cpart16a124s011 : passes 124 16 (free [false,true,true] 12) = true := by decide +kernel
theorem cpart16a124s111 : passes 124 16 (free [true,true,true] 12) = true := by decide +kernel
theorem cpart16a125s000 : passes 125 16 (free [false,false,false] 12) = true := by decide +kernel
theorem cpart16a125s100 : passes 125 16 (free [true,false,false] 12) = true := by decide +kernel
theorem cpart16a125s010 : passes 125 16 (free [false,true,false] 12) = true := by decide +kernel
theorem cpart16a125s110 : passes 125 16 (free [true,true,false] 12) = true := by decide +kernel
theorem cpart16a125s001 : passes 125 16 (free [false,false,true] 12) = true := by decide +kernel
theorem cpart16a125s101 : passes 125 16 (free [true,false,true] 12) = true := by decide +kernel
theorem cpart16a125s011 : passes 125 16 (free [false,true,true] 12) = true := by decide +kernel
theorem cpart16a125s111 : passes 125 16 (free [true,true,true] 12) = true := by decide +kernel
theorem cpart16a126s000 : passes 126 16 (free [false,false,false] 12) = true := by decide +kernel
theorem cpart16a126s100 : passes 126 16 (free [true,false,false] 12) = true := by decide +kernel
theorem cpart16a126s010 : passes 126 16 (free [false,true,false] 12) = true := by decide +kernel
theorem cpart16a126s110 : passes 126 16 (free [true,true,false] 12) = true := by decide +kernel
theorem cpart16a126s001 : passes 126 16 (free [false,false,true] 12) = true := by decide +kernel
theorem cpart16a126s101 : passes 126 16 (free [true,false,true] 12) = true := by decide +kernel
theorem cpart16a126s011 : passes 126 16 (free [false,true,true] 12) = true := by decide +kernel
theorem cpart16a126s111 : passes 126 16 (free [true,true,true] 12) = true := by decide +kernel
theorem cpart16a127s0000 : passes 127 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a127s1000 : passes 127 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a127s0100 : passes 127 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a127s1100 : passes 127 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a127s0010 : passes 127 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a127s1010 : passes 127 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a127s0110 : passes 127 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a127s1110 : passes 127 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a127s0001 : passes 127 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a127s1001 : passes 127 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a127s0101 : passes 127 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a127s1101 : passes 127 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a127s0011 : passes 127 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a127s1011 : passes 127 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a127s0111 : passes 127 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a127s1111 : passes 127 16 (free [true,true,true,true] 11) = true := by decide +kernel
theorem cpart16a128s0000 : passes 128 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a128s1000 : passes 128 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a128s0100 : passes 128 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a128s1100 : passes 128 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a128s0010 : passes 128 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a128s1010 : passes 128 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a128s0110 : passes 128 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a128s1110 : passes 128 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a128s0001 : passes 128 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a128s1001 : passes 128 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a128s0101 : passes 128 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a128s1101 : passes 128 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a128s0011 : passes 128 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a128s1011 : passes 128 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a128s0111 : passes 128 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a128s1111 : passes 128 16 (free [true,true,true,true] 11) = true := by decide +kernel
theorem cpart16a129s0000 : passes 129 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a129s1000 : passes 129 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a129s0100 : passes 129 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a129s1100 : passes 129 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a129s0010 : passes 129 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a129s1010 : passes 129 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a129s0110 : passes 129 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a129s1110 : passes 129 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a129s0001 : passes 129 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a129s1001 : passes 129 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a129s0101 : passes 129 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a129s1101 : passes 129 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a129s0011 : passes 129 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a129s1011 : passes 129 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a129s0111 : passes 129 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a129s1111 : passes 129 16 (free [true,true,true,true] 11) = true := by decide +kernel
theorem cpart16a130s0000 : passes 130 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a130s1000 : passes 130 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a130s0100 : passes 130 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a130s1100 : passes 130 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a130s0010 : passes 130 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a130s1010 : passes 130 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a130s0110 : passes 130 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a130s1110 : passes 130 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a130s0001 : passes 130 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a130s1001 : passes 130 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a130s0101 : passes 130 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a130s1101 : passes 130 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a130s0011 : passes 130 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a130s1011 : passes 130 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a130s0111 : passes 130 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a130s1111 : passes 130 16 (free [true,true,true,true] 11) = true := by decide +kernel
theorem cpart16a131s0000 : passes 131 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a131s1000 : passes 131 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a131s0100 : passes 131 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a131s1100 : passes 131 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a131s0010 : passes 131 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a131s1010 : passes 131 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a131s0110 : passes 131 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a131s1110 : passes 131 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a131s0001 : passes 131 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a131s1001 : passes 131 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a131s0101 : passes 131 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a131s1101 : passes 131 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a131s0011 : passes 131 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a131s1011 : passes 131 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a131s0111 : passes 131 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a131s1111 : passes 131 16 (free [true,true,true,true] 11) = true := by decide +kernel
theorem cpart16a132s0000 : passes 132 16 (free [false,false,false,false] 11) = true := by decide +kernel
theorem cpart16a132s1000 : passes 132 16 (free [true,false,false,false] 11) = true := by decide +kernel
theorem cpart16a132s0100 : passes 132 16 (free [false,true,false,false] 11) = true := by decide +kernel
theorem cpart16a132s1100 : passes 132 16 (free [true,true,false,false] 11) = true := by decide +kernel
theorem cpart16a132s0010 : passes 132 16 (free [false,false,true,false] 11) = true := by decide +kernel
theorem cpart16a132s1010 : passes 132 16 (free [true,false,true,false] 11) = true := by decide +kernel
theorem cpart16a132s0110 : passes 132 16 (free [false,true,true,false] 11) = true := by decide +kernel
theorem cpart16a132s1110 : passes 132 16 (free [true,true,true,false] 11) = true := by decide +kernel
theorem cpart16a132s0001 : passes 132 16 (free [false,false,false,true] 11) = true := by decide +kernel
theorem cpart16a132s1001 : passes 132 16 (free [true,false,false,true] 11) = true := by decide +kernel
theorem cpart16a132s0101 : passes 132 16 (free [false,true,false,true] 11) = true := by decide +kernel
theorem cpart16a132s1101 : passes 132 16 (free [true,true,false,true] 11) = true := by decide +kernel
theorem cpart16a132s0011 : passes 132 16 (free [false,false,true,true] 11) = true := by decide +kernel
theorem cpart16a132s1011 : passes 132 16 (free [true,false,true,true] 11) = true := by decide +kernel
theorem cpart16a132s0111 : passes 132 16 (free [false,true,true,true] 11) = true := by decide +kernel
theorem cpart16a132s1111 : passes 132 16 (free [true,true,true,true] 11) = true := by decide +kernel

end PathPeriods.Light
