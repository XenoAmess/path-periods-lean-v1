module

public import PathPeriods.LightProof
public import PathPeriods.DataM16A178N9
public import PathPeriods.DataM16A187N9
public import PathPeriods.DataM16A196N9
public import PathPeriods.DataM16A205N9
public import PathPeriods.DataM16A214N9
public import PathPeriods.CubeT
public import PathPeriods.DataM16A223N2

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem part16a178s0000 : Part 16 178 [false,false,false,false] :=
  @free_part 178 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0000)

theorem part16a178s1000 : Part 16 178 [true,false,false,false] :=
  @free_part 178 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1000)

theorem part16a178s000 : Part 16 178 [false,false,false] :=
  @combine 16 178 [false,false,false] (by decide) part16a178s0000 part16a178s1000

theorem part16a178s0100 : Part 16 178 [false,true,false,false] :=
  @free_part 178 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0100)

theorem part16a178s1100 : Part 16 178 [true,true,false,false] :=
  @free_part 178 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1100)

theorem part16a178s100 : Part 16 178 [true,false,false] :=
  @combine 16 178 [true,false,false] (by decide) part16a178s0100 part16a178s1100

theorem part16a178s00 : Part 16 178 [false,false] :=
  @combine 16 178 [false,false] (by decide) part16a178s000 part16a178s100

theorem part16a178s0010 : Part 16 178 [false,false,true,false] :=
  @free_part 178 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0010)

theorem part16a178s1010 : Part 16 178 [true,false,true,false] :=
  @free_part 178 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1010)

theorem part16a178s010 : Part 16 178 [false,true,false] :=
  @combine 16 178 [false,true,false] (by decide) part16a178s0010 part16a178s1010

theorem part16a178s0110 : Part 16 178 [false,true,true,false] :=
  @free_part 178 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0110)

theorem part16a178s1110 : Part 16 178 [true,true,true,false] :=
  @free_part 178 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1110)

theorem part16a178s110 : Part 16 178 [true,true,false] :=
  @combine 16 178 [true,true,false] (by decide) part16a178s0110 part16a178s1110

theorem part16a178s10 : Part 16 178 [true,false] :=
  @combine 16 178 [true,false] (by decide) part16a178s010 part16a178s110

theorem part16a178s0 : Part 16 178 [false] :=
  @combine 16 178 [false] (by decide) part16a178s00 part16a178s10

theorem part16a178s0001 : Part 16 178 [false,false,false,true] :=
  @free_part 178 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0001)

theorem part16a178s1001 : Part 16 178 [true,false,false,true] :=
  @free_part 178 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1001)

theorem part16a178s001 : Part 16 178 [false,false,true] :=
  @combine 16 178 [false,false,true] (by decide) part16a178s0001 part16a178s1001

theorem part16a178s0101 : Part 16 178 [false,true,false,true] :=
  @free_part 178 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0101)

theorem part16a178s1101 : Part 16 178 [true,true,false,true] :=
  @free_part 178 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1101)

theorem part16a178s101 : Part 16 178 [true,false,true] :=
  @combine 16 178 [true,false,true] (by decide) part16a178s0101 part16a178s1101

theorem part16a178s01 : Part 16 178 [false,true] :=
  @combine 16 178 [false,true] (by decide) part16a178s001 part16a178s101

theorem part16a178s0011 : Part 16 178 [false,false,true,true] :=
  @free_part 178 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0011)

theorem part16a178s1011 : Part 16 178 [true,false,true,true] :=
  @free_part 178 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1011)

theorem part16a178s011 : Part 16 178 [false,true,true] :=
  @combine 16 178 [false,true,true] (by decide) part16a178s0011 part16a178s1011

theorem part16a178s0111 : Part 16 178 [false,true,true,true] :=
  @free_part 178 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s0111)

theorem part16a178s1111 : Part 16 178 [true,true,true,true] :=
  @free_part 178 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a178s1111)

theorem part16a178s111 : Part 16 178 [true,true,true] :=
  @combine 16 178 [true,true,true] (by decide) part16a178s0111 part16a178s1111

theorem part16a178s11 : Part 16 178 [true,true] :=
  @combine 16 178 [true,true] (by decide) part16a178s011 part16a178s111

theorem part16a178s1 : Part 16 178 [true] :=
  @combine 16 178 [true] (by decide) part16a178s01 part16a178s11

theorem part16a178s : Part 16 178 [] :=
  @combine 16 178 [] (by decide) part16a178s0 part16a178s1

theorem row16a178n1 : Block 16 178 1 :=
  by
    intro i hl hu
    rw [show i=178 by omega]
    exact finish part16a178s

theorem part16a179s0000 : Part 16 179 [false,false,false,false] :=
  @free_part 179 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0000)

theorem part16a179s1000 : Part 16 179 [true,false,false,false] :=
  @free_part 179 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1000)

theorem part16a179s000 : Part 16 179 [false,false,false] :=
  @combine 16 179 [false,false,false] (by decide) part16a179s0000 part16a179s1000

theorem part16a179s0100 : Part 16 179 [false,true,false,false] :=
  @free_part 179 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0100)

theorem part16a179s1100 : Part 16 179 [true,true,false,false] :=
  @free_part 179 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1100)

theorem part16a179s100 : Part 16 179 [true,false,false] :=
  @combine 16 179 [true,false,false] (by decide) part16a179s0100 part16a179s1100

theorem part16a179s00 : Part 16 179 [false,false] :=
  @combine 16 179 [false,false] (by decide) part16a179s000 part16a179s100

theorem part16a179s0010 : Part 16 179 [false,false,true,false] :=
  @free_part 179 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0010)

theorem part16a179s1010 : Part 16 179 [true,false,true,false] :=
  @free_part 179 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1010)

theorem part16a179s010 : Part 16 179 [false,true,false] :=
  @combine 16 179 [false,true,false] (by decide) part16a179s0010 part16a179s1010

theorem part16a179s0110 : Part 16 179 [false,true,true,false] :=
  @free_part 179 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0110)

theorem part16a179s1110 : Part 16 179 [true,true,true,false] :=
  @free_part 179 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1110)

theorem part16a179s110 : Part 16 179 [true,true,false] :=
  @combine 16 179 [true,true,false] (by decide) part16a179s0110 part16a179s1110

theorem part16a179s10 : Part 16 179 [true,false] :=
  @combine 16 179 [true,false] (by decide) part16a179s010 part16a179s110

theorem part16a179s0 : Part 16 179 [false] :=
  @combine 16 179 [false] (by decide) part16a179s00 part16a179s10

theorem part16a179s0001 : Part 16 179 [false,false,false,true] :=
  @free_part 179 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0001)

theorem part16a179s1001 : Part 16 179 [true,false,false,true] :=
  @free_part 179 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1001)

theorem part16a179s001 : Part 16 179 [false,false,true] :=
  @combine 16 179 [false,false,true] (by decide) part16a179s0001 part16a179s1001

theorem part16a179s0101 : Part 16 179 [false,true,false,true] :=
  @free_part 179 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0101)

theorem part16a179s1101 : Part 16 179 [true,true,false,true] :=
  @free_part 179 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1101)

theorem part16a179s101 : Part 16 179 [true,false,true] :=
  @combine 16 179 [true,false,true] (by decide) part16a179s0101 part16a179s1101

theorem part16a179s01 : Part 16 179 [false,true] :=
  @combine 16 179 [false,true] (by decide) part16a179s001 part16a179s101

theorem part16a179s0011 : Part 16 179 [false,false,true,true] :=
  @free_part 179 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0011)

theorem part16a179s1011 : Part 16 179 [true,false,true,true] :=
  @free_part 179 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1011)

theorem part16a179s011 : Part 16 179 [false,true,true] :=
  @combine 16 179 [false,true,true] (by decide) part16a179s0011 part16a179s1011

theorem part16a179s0111 : Part 16 179 [false,true,true,true] :=
  @free_part 179 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s0111)

theorem part16a179s1111 : Part 16 179 [true,true,true,true] :=
  @free_part 179 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a179s1111)

theorem part16a179s111 : Part 16 179 [true,true,true] :=
  @combine 16 179 [true,true,true] (by decide) part16a179s0111 part16a179s1111

theorem part16a179s11 : Part 16 179 [true,true] :=
  @combine 16 179 [true,true] (by decide) part16a179s011 part16a179s111

theorem part16a179s1 : Part 16 179 [true] :=
  @combine 16 179 [true] (by decide) part16a179s01 part16a179s11

theorem part16a179s : Part 16 179 [] :=
  @combine 16 179 [] (by decide) part16a179s0 part16a179s1

theorem row16a179n1 : Block 16 179 1 :=
  by
    intro i hl hu
    rw [show i=179 by omega]
    exact finish part16a179s

theorem row16a178n2 : Block 16 178 2 :=
  @merge 16 178 1 1 row16a178n1 row16a179n1

theorem part16a180s0000 : Part 16 180 [false,false,false,false] :=
  @free_part 180 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0000)

theorem part16a180s1000 : Part 16 180 [true,false,false,false] :=
  @free_part 180 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1000)

theorem part16a180s000 : Part 16 180 [false,false,false] :=
  @combine 16 180 [false,false,false] (by decide) part16a180s0000 part16a180s1000

theorem part16a180s0100 : Part 16 180 [false,true,false,false] :=
  @free_part 180 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0100)

theorem part16a180s1100 : Part 16 180 [true,true,false,false] :=
  @free_part 180 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1100)

theorem part16a180s100 : Part 16 180 [true,false,false] :=
  @combine 16 180 [true,false,false] (by decide) part16a180s0100 part16a180s1100

theorem part16a180s00 : Part 16 180 [false,false] :=
  @combine 16 180 [false,false] (by decide) part16a180s000 part16a180s100

theorem part16a180s0010 : Part 16 180 [false,false,true,false] :=
  @free_part 180 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0010)

theorem part16a180s1010 : Part 16 180 [true,false,true,false] :=
  @free_part 180 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1010)

theorem part16a180s010 : Part 16 180 [false,true,false] :=
  @combine 16 180 [false,true,false] (by decide) part16a180s0010 part16a180s1010

theorem part16a180s0110 : Part 16 180 [false,true,true,false] :=
  @free_part 180 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0110)

theorem part16a180s1110 : Part 16 180 [true,true,true,false] :=
  @free_part 180 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1110)

theorem part16a180s110 : Part 16 180 [true,true,false] :=
  @combine 16 180 [true,true,false] (by decide) part16a180s0110 part16a180s1110

theorem part16a180s10 : Part 16 180 [true,false] :=
  @combine 16 180 [true,false] (by decide) part16a180s010 part16a180s110

theorem part16a180s0 : Part 16 180 [false] :=
  @combine 16 180 [false] (by decide) part16a180s00 part16a180s10

theorem part16a180s0001 : Part 16 180 [false,false,false,true] :=
  @free_part 180 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0001)

theorem part16a180s1001 : Part 16 180 [true,false,false,true] :=
  @free_part 180 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1001)

theorem part16a180s001 : Part 16 180 [false,false,true] :=
  @combine 16 180 [false,false,true] (by decide) part16a180s0001 part16a180s1001

theorem part16a180s0101 : Part 16 180 [false,true,false,true] :=
  @free_part 180 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0101)

theorem part16a180s1101 : Part 16 180 [true,true,false,true] :=
  @free_part 180 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1101)

theorem part16a180s101 : Part 16 180 [true,false,true] :=
  @combine 16 180 [true,false,true] (by decide) part16a180s0101 part16a180s1101

theorem part16a180s01 : Part 16 180 [false,true] :=
  @combine 16 180 [false,true] (by decide) part16a180s001 part16a180s101

theorem part16a180s0011 : Part 16 180 [false,false,true,true] :=
  @free_part 180 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0011)

theorem part16a180s1011 : Part 16 180 [true,false,true,true] :=
  @free_part 180 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1011)

theorem part16a180s011 : Part 16 180 [false,true,true] :=
  @combine 16 180 [false,true,true] (by decide) part16a180s0011 part16a180s1011

theorem part16a180s0111 : Part 16 180 [false,true,true,true] :=
  @free_part 180 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s0111)

theorem part16a180s1111 : Part 16 180 [true,true,true,true] :=
  @free_part 180 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a180s1111)

theorem part16a180s111 : Part 16 180 [true,true,true] :=
  @combine 16 180 [true,true,true] (by decide) part16a180s0111 part16a180s1111

theorem part16a180s11 : Part 16 180 [true,true] :=
  @combine 16 180 [true,true] (by decide) part16a180s011 part16a180s111

theorem part16a180s1 : Part 16 180 [true] :=
  @combine 16 180 [true] (by decide) part16a180s01 part16a180s11

theorem part16a180s : Part 16 180 [] :=
  @combine 16 180 [] (by decide) part16a180s0 part16a180s1

theorem row16a180n1 : Block 16 180 1 :=
  by
    intro i hl hu
    rw [show i=180 by omega]
    exact finish part16a180s

theorem part16a181s0000 : Part 16 181 [false,false,false,false] :=
  @free_part 181 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0000)

theorem part16a181s1000 : Part 16 181 [true,false,false,false] :=
  @free_part 181 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1000)

theorem part16a181s000 : Part 16 181 [false,false,false] :=
  @combine 16 181 [false,false,false] (by decide) part16a181s0000 part16a181s1000

theorem part16a181s0100 : Part 16 181 [false,true,false,false] :=
  @free_part 181 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0100)

theorem part16a181s1100 : Part 16 181 [true,true,false,false] :=
  @free_part 181 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1100)

theorem part16a181s100 : Part 16 181 [true,false,false] :=
  @combine 16 181 [true,false,false] (by decide) part16a181s0100 part16a181s1100

theorem part16a181s00 : Part 16 181 [false,false] :=
  @combine 16 181 [false,false] (by decide) part16a181s000 part16a181s100

theorem part16a181s0010 : Part 16 181 [false,false,true,false] :=
  @free_part 181 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0010)

theorem part16a181s1010 : Part 16 181 [true,false,true,false] :=
  @free_part 181 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1010)

theorem part16a181s010 : Part 16 181 [false,true,false] :=
  @combine 16 181 [false,true,false] (by decide) part16a181s0010 part16a181s1010

theorem part16a181s0110 : Part 16 181 [false,true,true,false] :=
  @free_part 181 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0110)

theorem part16a181s1110 : Part 16 181 [true,true,true,false] :=
  @free_part 181 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1110)

theorem part16a181s110 : Part 16 181 [true,true,false] :=
  @combine 16 181 [true,true,false] (by decide) part16a181s0110 part16a181s1110

theorem part16a181s10 : Part 16 181 [true,false] :=
  @combine 16 181 [true,false] (by decide) part16a181s010 part16a181s110

theorem part16a181s0 : Part 16 181 [false] :=
  @combine 16 181 [false] (by decide) part16a181s00 part16a181s10

theorem part16a181s0001 : Part 16 181 [false,false,false,true] :=
  @free_part 181 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0001)

theorem part16a181s1001 : Part 16 181 [true,false,false,true] :=
  @free_part 181 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1001)

theorem part16a181s001 : Part 16 181 [false,false,true] :=
  @combine 16 181 [false,false,true] (by decide) part16a181s0001 part16a181s1001

theorem part16a181s0101 : Part 16 181 [false,true,false,true] :=
  @free_part 181 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0101)

theorem part16a181s1101 : Part 16 181 [true,true,false,true] :=
  @free_part 181 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1101)

theorem part16a181s101 : Part 16 181 [true,false,true] :=
  @combine 16 181 [true,false,true] (by decide) part16a181s0101 part16a181s1101

theorem part16a181s01 : Part 16 181 [false,true] :=
  @combine 16 181 [false,true] (by decide) part16a181s001 part16a181s101

theorem part16a181s0011 : Part 16 181 [false,false,true,true] :=
  @free_part 181 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0011)

theorem part16a181s1011 : Part 16 181 [true,false,true,true] :=
  @free_part 181 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1011)

theorem part16a181s011 : Part 16 181 [false,true,true] :=
  @combine 16 181 [false,true,true] (by decide) part16a181s0011 part16a181s1011

theorem part16a181s0111 : Part 16 181 [false,true,true,true] :=
  @free_part 181 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s0111)

theorem part16a181s1111 : Part 16 181 [true,true,true,true] :=
  @free_part 181 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a181s1111)

theorem part16a181s111 : Part 16 181 [true,true,true] :=
  @combine 16 181 [true,true,true] (by decide) part16a181s0111 part16a181s1111

theorem part16a181s11 : Part 16 181 [true,true] :=
  @combine 16 181 [true,true] (by decide) part16a181s011 part16a181s111

theorem part16a181s1 : Part 16 181 [true] :=
  @combine 16 181 [true] (by decide) part16a181s01 part16a181s11

theorem part16a181s : Part 16 181 [] :=
  @combine 16 181 [] (by decide) part16a181s0 part16a181s1

theorem row16a181n1 : Block 16 181 1 :=
  by
    intro i hl hu
    rw [show i=181 by omega]
    exact finish part16a181s

theorem row16a180n2 : Block 16 180 2 :=
  @merge 16 180 1 1 row16a180n1 row16a181n1

theorem row16a178n4 : Block 16 178 4 :=
  @merge 16 178 2 2 row16a178n2 row16a180n2

theorem part16a182s0000 : Part 16 182 [false,false,false,false] :=
  @free_part 182 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0000)

theorem part16a182s1000 : Part 16 182 [true,false,false,false] :=
  @free_part 182 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1000)

theorem part16a182s000 : Part 16 182 [false,false,false] :=
  @combine 16 182 [false,false,false] (by decide) part16a182s0000 part16a182s1000

theorem part16a182s0100 : Part 16 182 [false,true,false,false] :=
  @free_part 182 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0100)

theorem part16a182s1100 : Part 16 182 [true,true,false,false] :=
  @free_part 182 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1100)

theorem part16a182s100 : Part 16 182 [true,false,false] :=
  @combine 16 182 [true,false,false] (by decide) part16a182s0100 part16a182s1100

theorem part16a182s00 : Part 16 182 [false,false] :=
  @combine 16 182 [false,false] (by decide) part16a182s000 part16a182s100

theorem part16a182s0010 : Part 16 182 [false,false,true,false] :=
  @free_part 182 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0010)

theorem part16a182s1010 : Part 16 182 [true,false,true,false] :=
  @free_part 182 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1010)

theorem part16a182s010 : Part 16 182 [false,true,false] :=
  @combine 16 182 [false,true,false] (by decide) part16a182s0010 part16a182s1010

theorem part16a182s0110 : Part 16 182 [false,true,true,false] :=
  @free_part 182 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0110)

theorem part16a182s1110 : Part 16 182 [true,true,true,false] :=
  @free_part 182 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1110)

theorem part16a182s110 : Part 16 182 [true,true,false] :=
  @combine 16 182 [true,true,false] (by decide) part16a182s0110 part16a182s1110

theorem part16a182s10 : Part 16 182 [true,false] :=
  @combine 16 182 [true,false] (by decide) part16a182s010 part16a182s110

theorem part16a182s0 : Part 16 182 [false] :=
  @combine 16 182 [false] (by decide) part16a182s00 part16a182s10

theorem part16a182s0001 : Part 16 182 [false,false,false,true] :=
  @free_part 182 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0001)

theorem part16a182s1001 : Part 16 182 [true,false,false,true] :=
  @free_part 182 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1001)

theorem part16a182s001 : Part 16 182 [false,false,true] :=
  @combine 16 182 [false,false,true] (by decide) part16a182s0001 part16a182s1001

theorem part16a182s0101 : Part 16 182 [false,true,false,true] :=
  @free_part 182 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0101)

theorem part16a182s1101 : Part 16 182 [true,true,false,true] :=
  @free_part 182 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1101)

theorem part16a182s101 : Part 16 182 [true,false,true] :=
  @combine 16 182 [true,false,true] (by decide) part16a182s0101 part16a182s1101

theorem part16a182s01 : Part 16 182 [false,true] :=
  @combine 16 182 [false,true] (by decide) part16a182s001 part16a182s101

theorem part16a182s0011 : Part 16 182 [false,false,true,true] :=
  @free_part 182 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0011)

theorem part16a182s1011 : Part 16 182 [true,false,true,true] :=
  @free_part 182 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1011)

theorem part16a182s011 : Part 16 182 [false,true,true] :=
  @combine 16 182 [false,true,true] (by decide) part16a182s0011 part16a182s1011

theorem part16a182s0111 : Part 16 182 [false,true,true,true] :=
  @free_part 182 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s0111)

theorem part16a182s1111 : Part 16 182 [true,true,true,true] :=
  @free_part 182 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a182s1111)

theorem part16a182s111 : Part 16 182 [true,true,true] :=
  @combine 16 182 [true,true,true] (by decide) part16a182s0111 part16a182s1111

theorem part16a182s11 : Part 16 182 [true,true] :=
  @combine 16 182 [true,true] (by decide) part16a182s011 part16a182s111

theorem part16a182s1 : Part 16 182 [true] :=
  @combine 16 182 [true] (by decide) part16a182s01 part16a182s11

theorem part16a182s : Part 16 182 [] :=
  @combine 16 182 [] (by decide) part16a182s0 part16a182s1

theorem row16a182n1 : Block 16 182 1 :=
  by
    intro i hl hu
    rw [show i=182 by omega]
    exact finish part16a182s

theorem part16a183s0000 : Part 16 183 [false,false,false,false] :=
  @free_part 183 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0000)

theorem part16a183s1000 : Part 16 183 [true,false,false,false] :=
  @free_part 183 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1000)

theorem part16a183s000 : Part 16 183 [false,false,false] :=
  @combine 16 183 [false,false,false] (by decide) part16a183s0000 part16a183s1000

theorem part16a183s0100 : Part 16 183 [false,true,false,false] :=
  @free_part 183 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0100)

theorem part16a183s1100 : Part 16 183 [true,true,false,false] :=
  @free_part 183 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1100)

theorem part16a183s100 : Part 16 183 [true,false,false] :=
  @combine 16 183 [true,false,false] (by decide) part16a183s0100 part16a183s1100

theorem part16a183s00 : Part 16 183 [false,false] :=
  @combine 16 183 [false,false] (by decide) part16a183s000 part16a183s100

theorem part16a183s0010 : Part 16 183 [false,false,true,false] :=
  @free_part 183 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0010)

theorem part16a183s1010 : Part 16 183 [true,false,true,false] :=
  @free_part 183 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1010)

theorem part16a183s010 : Part 16 183 [false,true,false] :=
  @combine 16 183 [false,true,false] (by decide) part16a183s0010 part16a183s1010

theorem part16a183s0110 : Part 16 183 [false,true,true,false] :=
  @free_part 183 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0110)

theorem part16a183s1110 : Part 16 183 [true,true,true,false] :=
  @free_part 183 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1110)

theorem part16a183s110 : Part 16 183 [true,true,false] :=
  @combine 16 183 [true,true,false] (by decide) part16a183s0110 part16a183s1110

theorem part16a183s10 : Part 16 183 [true,false] :=
  @combine 16 183 [true,false] (by decide) part16a183s010 part16a183s110

theorem part16a183s0 : Part 16 183 [false] :=
  @combine 16 183 [false] (by decide) part16a183s00 part16a183s10

theorem part16a183s0001 : Part 16 183 [false,false,false,true] :=
  @free_part 183 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0001)

theorem part16a183s1001 : Part 16 183 [true,false,false,true] :=
  @free_part 183 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1001)

theorem part16a183s001 : Part 16 183 [false,false,true] :=
  @combine 16 183 [false,false,true] (by decide) part16a183s0001 part16a183s1001

theorem part16a183s0101 : Part 16 183 [false,true,false,true] :=
  @free_part 183 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0101)

theorem part16a183s1101 : Part 16 183 [true,true,false,true] :=
  @free_part 183 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1101)

theorem part16a183s101 : Part 16 183 [true,false,true] :=
  @combine 16 183 [true,false,true] (by decide) part16a183s0101 part16a183s1101

theorem part16a183s01 : Part 16 183 [false,true] :=
  @combine 16 183 [false,true] (by decide) part16a183s001 part16a183s101

theorem part16a183s0011 : Part 16 183 [false,false,true,true] :=
  @free_part 183 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0011)

theorem part16a183s1011 : Part 16 183 [true,false,true,true] :=
  @free_part 183 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1011)

theorem part16a183s011 : Part 16 183 [false,true,true] :=
  @combine 16 183 [false,true,true] (by decide) part16a183s0011 part16a183s1011

theorem part16a183s0111 : Part 16 183 [false,true,true,true] :=
  @free_part 183 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s0111)

theorem part16a183s1111 : Part 16 183 [true,true,true,true] :=
  @free_part 183 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a183s1111)

theorem part16a183s111 : Part 16 183 [true,true,true] :=
  @combine 16 183 [true,true,true] (by decide) part16a183s0111 part16a183s1111

theorem part16a183s11 : Part 16 183 [true,true] :=
  @combine 16 183 [true,true] (by decide) part16a183s011 part16a183s111

theorem part16a183s1 : Part 16 183 [true] :=
  @combine 16 183 [true] (by decide) part16a183s01 part16a183s11

theorem part16a183s : Part 16 183 [] :=
  @combine 16 183 [] (by decide) part16a183s0 part16a183s1

theorem row16a183n1 : Block 16 183 1 :=
  by
    intro i hl hu
    rw [show i=183 by omega]
    exact finish part16a183s

theorem row16a182n2 : Block 16 182 2 :=
  @merge 16 182 1 1 row16a182n1 row16a183n1

theorem part16a184s0000 : Part 16 184 [false,false,false,false] :=
  @free_part 184 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0000)

theorem part16a184s1000 : Part 16 184 [true,false,false,false] :=
  @free_part 184 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1000)

theorem part16a184s000 : Part 16 184 [false,false,false] :=
  @combine 16 184 [false,false,false] (by decide) part16a184s0000 part16a184s1000

theorem part16a184s0100 : Part 16 184 [false,true,false,false] :=
  @free_part 184 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0100)

theorem part16a184s1100 : Part 16 184 [true,true,false,false] :=
  @free_part 184 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1100)

theorem part16a184s100 : Part 16 184 [true,false,false] :=
  @combine 16 184 [true,false,false] (by decide) part16a184s0100 part16a184s1100

theorem part16a184s00 : Part 16 184 [false,false] :=
  @combine 16 184 [false,false] (by decide) part16a184s000 part16a184s100

theorem part16a184s0010 : Part 16 184 [false,false,true,false] :=
  @free_part 184 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0010)

theorem part16a184s1010 : Part 16 184 [true,false,true,false] :=
  @free_part 184 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1010)

theorem part16a184s010 : Part 16 184 [false,true,false] :=
  @combine 16 184 [false,true,false] (by decide) part16a184s0010 part16a184s1010

theorem part16a184s0110 : Part 16 184 [false,true,true,false] :=
  @free_part 184 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0110)

theorem part16a184s1110 : Part 16 184 [true,true,true,false] :=
  @free_part 184 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1110)

theorem part16a184s110 : Part 16 184 [true,true,false] :=
  @combine 16 184 [true,true,false] (by decide) part16a184s0110 part16a184s1110

theorem part16a184s10 : Part 16 184 [true,false] :=
  @combine 16 184 [true,false] (by decide) part16a184s010 part16a184s110

theorem part16a184s0 : Part 16 184 [false] :=
  @combine 16 184 [false] (by decide) part16a184s00 part16a184s10

theorem part16a184s0001 : Part 16 184 [false,false,false,true] :=
  @free_part 184 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0001)

theorem part16a184s1001 : Part 16 184 [true,false,false,true] :=
  @free_part 184 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1001)

theorem part16a184s001 : Part 16 184 [false,false,true] :=
  @combine 16 184 [false,false,true] (by decide) part16a184s0001 part16a184s1001

theorem part16a184s0101 : Part 16 184 [false,true,false,true] :=
  @free_part 184 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0101)

theorem part16a184s1101 : Part 16 184 [true,true,false,true] :=
  @free_part 184 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1101)

theorem part16a184s101 : Part 16 184 [true,false,true] :=
  @combine 16 184 [true,false,true] (by decide) part16a184s0101 part16a184s1101

theorem part16a184s01 : Part 16 184 [false,true] :=
  @combine 16 184 [false,true] (by decide) part16a184s001 part16a184s101

theorem part16a184s0011 : Part 16 184 [false,false,true,true] :=
  @free_part 184 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0011)

theorem part16a184s1011 : Part 16 184 [true,false,true,true] :=
  @free_part 184 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1011)

theorem part16a184s011 : Part 16 184 [false,true,true] :=
  @combine 16 184 [false,true,true] (by decide) part16a184s0011 part16a184s1011

theorem part16a184s0111 : Part 16 184 [false,true,true,true] :=
  @free_part 184 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s0111)

theorem part16a184s1111 : Part 16 184 [true,true,true,true] :=
  @free_part 184 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a184s1111)

theorem part16a184s111 : Part 16 184 [true,true,true] :=
  @combine 16 184 [true,true,true] (by decide) part16a184s0111 part16a184s1111

theorem part16a184s11 : Part 16 184 [true,true] :=
  @combine 16 184 [true,true] (by decide) part16a184s011 part16a184s111

theorem part16a184s1 : Part 16 184 [true] :=
  @combine 16 184 [true] (by decide) part16a184s01 part16a184s11

theorem part16a184s : Part 16 184 [] :=
  @combine 16 184 [] (by decide) part16a184s0 part16a184s1

theorem row16a184n1 : Block 16 184 1 :=
  by
    intro i hl hu
    rw [show i=184 by omega]
    exact finish part16a184s

theorem part16a185s0000 : Part 16 185 [false,false,false,false] :=
  @free_part 185 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0000)

theorem part16a185s1000 : Part 16 185 [true,false,false,false] :=
  @free_part 185 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1000)

theorem part16a185s000 : Part 16 185 [false,false,false] :=
  @combine 16 185 [false,false,false] (by decide) part16a185s0000 part16a185s1000

theorem part16a185s0100 : Part 16 185 [false,true,false,false] :=
  @free_part 185 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0100)

theorem part16a185s1100 : Part 16 185 [true,true,false,false] :=
  @free_part 185 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1100)

theorem part16a185s100 : Part 16 185 [true,false,false] :=
  @combine 16 185 [true,false,false] (by decide) part16a185s0100 part16a185s1100

theorem part16a185s00 : Part 16 185 [false,false] :=
  @combine 16 185 [false,false] (by decide) part16a185s000 part16a185s100

theorem part16a185s0010 : Part 16 185 [false,false,true,false] :=
  @free_part 185 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0010)

theorem part16a185s1010 : Part 16 185 [true,false,true,false] :=
  @free_part 185 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1010)

theorem part16a185s010 : Part 16 185 [false,true,false] :=
  @combine 16 185 [false,true,false] (by decide) part16a185s0010 part16a185s1010

theorem part16a185s0110 : Part 16 185 [false,true,true,false] :=
  @free_part 185 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0110)

theorem part16a185s1110 : Part 16 185 [true,true,true,false] :=
  @free_part 185 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1110)

theorem part16a185s110 : Part 16 185 [true,true,false] :=
  @combine 16 185 [true,true,false] (by decide) part16a185s0110 part16a185s1110

theorem part16a185s10 : Part 16 185 [true,false] :=
  @combine 16 185 [true,false] (by decide) part16a185s010 part16a185s110

theorem part16a185s0 : Part 16 185 [false] :=
  @combine 16 185 [false] (by decide) part16a185s00 part16a185s10

theorem part16a185s0001 : Part 16 185 [false,false,false,true] :=
  @free_part 185 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0001)

theorem part16a185s1001 : Part 16 185 [true,false,false,true] :=
  @free_part 185 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1001)

theorem part16a185s001 : Part 16 185 [false,false,true] :=
  @combine 16 185 [false,false,true] (by decide) part16a185s0001 part16a185s1001

theorem part16a185s0101 : Part 16 185 [false,true,false,true] :=
  @free_part 185 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0101)

theorem part16a185s1101 : Part 16 185 [true,true,false,true] :=
  @free_part 185 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1101)

theorem part16a185s101 : Part 16 185 [true,false,true] :=
  @combine 16 185 [true,false,true] (by decide) part16a185s0101 part16a185s1101

theorem part16a185s01 : Part 16 185 [false,true] :=
  @combine 16 185 [false,true] (by decide) part16a185s001 part16a185s101

theorem part16a185s0011 : Part 16 185 [false,false,true,true] :=
  @free_part 185 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0011)

theorem part16a185s1011 : Part 16 185 [true,false,true,true] :=
  @free_part 185 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1011)

theorem part16a185s011 : Part 16 185 [false,true,true] :=
  @combine 16 185 [false,true,true] (by decide) part16a185s0011 part16a185s1011

theorem part16a185s0111 : Part 16 185 [false,true,true,true] :=
  @free_part 185 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s0111)

theorem part16a185s1111 : Part 16 185 [true,true,true,true] :=
  @free_part 185 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a185s1111)

theorem part16a185s111 : Part 16 185 [true,true,true] :=
  @combine 16 185 [true,true,true] (by decide) part16a185s0111 part16a185s1111

theorem part16a185s11 : Part 16 185 [true,true] :=
  @combine 16 185 [true,true] (by decide) part16a185s011 part16a185s111

theorem part16a185s1 : Part 16 185 [true] :=
  @combine 16 185 [true] (by decide) part16a185s01 part16a185s11

theorem part16a185s : Part 16 185 [] :=
  @combine 16 185 [] (by decide) part16a185s0 part16a185s1

theorem row16a185n1 : Block 16 185 1 :=
  by
    intro i hl hu
    rw [show i=185 by omega]
    exact finish part16a185s

theorem part16a186s0000 : Part 16 186 [false,false,false,false] :=
  @free_part 186 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0000)

theorem part16a186s1000 : Part 16 186 [true,false,false,false] :=
  @free_part 186 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1000)

theorem part16a186s000 : Part 16 186 [false,false,false] :=
  @combine 16 186 [false,false,false] (by decide) part16a186s0000 part16a186s1000

theorem part16a186s0100 : Part 16 186 [false,true,false,false] :=
  @free_part 186 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0100)

theorem part16a186s1100 : Part 16 186 [true,true,false,false] :=
  @free_part 186 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1100)

theorem part16a186s100 : Part 16 186 [true,false,false] :=
  @combine 16 186 [true,false,false] (by decide) part16a186s0100 part16a186s1100

theorem part16a186s00 : Part 16 186 [false,false] :=
  @combine 16 186 [false,false] (by decide) part16a186s000 part16a186s100

theorem part16a186s0010 : Part 16 186 [false,false,true,false] :=
  @free_part 186 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0010)

theorem part16a186s1010 : Part 16 186 [true,false,true,false] :=
  @free_part 186 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1010)

theorem part16a186s010 : Part 16 186 [false,true,false] :=
  @combine 16 186 [false,true,false] (by decide) part16a186s0010 part16a186s1010

theorem part16a186s0110 : Part 16 186 [false,true,true,false] :=
  @free_part 186 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0110)

theorem part16a186s1110 : Part 16 186 [true,true,true,false] :=
  @free_part 186 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1110)

theorem part16a186s110 : Part 16 186 [true,true,false] :=
  @combine 16 186 [true,true,false] (by decide) part16a186s0110 part16a186s1110

theorem part16a186s10 : Part 16 186 [true,false] :=
  @combine 16 186 [true,false] (by decide) part16a186s010 part16a186s110

theorem part16a186s0 : Part 16 186 [false] :=
  @combine 16 186 [false] (by decide) part16a186s00 part16a186s10

theorem part16a186s0001 : Part 16 186 [false,false,false,true] :=
  @free_part 186 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0001)

theorem part16a186s1001 : Part 16 186 [true,false,false,true] :=
  @free_part 186 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1001)

theorem part16a186s001 : Part 16 186 [false,false,true] :=
  @combine 16 186 [false,false,true] (by decide) part16a186s0001 part16a186s1001

theorem part16a186s0101 : Part 16 186 [false,true,false,true] :=
  @free_part 186 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0101)

theorem part16a186s1101 : Part 16 186 [true,true,false,true] :=
  @free_part 186 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1101)

theorem part16a186s101 : Part 16 186 [true,false,true] :=
  @combine 16 186 [true,false,true] (by decide) part16a186s0101 part16a186s1101

theorem part16a186s01 : Part 16 186 [false,true] :=
  @combine 16 186 [false,true] (by decide) part16a186s001 part16a186s101

theorem part16a186s0011 : Part 16 186 [false,false,true,true] :=
  @free_part 186 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0011)

theorem part16a186s1011 : Part 16 186 [true,false,true,true] :=
  @free_part 186 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1011)

theorem part16a186s011 : Part 16 186 [false,true,true] :=
  @combine 16 186 [false,true,true] (by decide) part16a186s0011 part16a186s1011

theorem part16a186s0111 : Part 16 186 [false,true,true,true] :=
  @free_part 186 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s0111)

theorem part16a186s1111 : Part 16 186 [true,true,true,true] :=
  @free_part 186 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a186s1111)

theorem part16a186s111 : Part 16 186 [true,true,true] :=
  @combine 16 186 [true,true,true] (by decide) part16a186s0111 part16a186s1111

theorem part16a186s11 : Part 16 186 [true,true] :=
  @combine 16 186 [true,true] (by decide) part16a186s011 part16a186s111

theorem part16a186s1 : Part 16 186 [true] :=
  @combine 16 186 [true] (by decide) part16a186s01 part16a186s11

theorem part16a186s : Part 16 186 [] :=
  @combine 16 186 [] (by decide) part16a186s0 part16a186s1

theorem row16a186n1 : Block 16 186 1 :=
  by
    intro i hl hu
    rw [show i=186 by omega]
    exact finish part16a186s

theorem row16a185n2 : Block 16 185 2 :=
  @merge 16 185 1 1 row16a185n1 row16a186n1

theorem row16a184n3 : Block 16 184 3 :=
  @merge 16 184 1 2 row16a184n1 row16a185n2

theorem row16a182n5 : Block 16 182 5 :=
  @merge 16 182 2 3 row16a182n2 row16a184n3

theorem row16a178n9 : Block 16 178 9 :=
  @merge 16 178 4 5 row16a178n4 row16a182n5

theorem part16a187s0000 : Part 16 187 [false,false,false,false] :=
  @free_part 187 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0000)

theorem part16a187s1000 : Part 16 187 [true,false,false,false] :=
  @free_part 187 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1000)

theorem part16a187s000 : Part 16 187 [false,false,false] :=
  @combine 16 187 [false,false,false] (by decide) part16a187s0000 part16a187s1000

theorem part16a187s0100 : Part 16 187 [false,true,false,false] :=
  @free_part 187 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0100)

theorem part16a187s1100 : Part 16 187 [true,true,false,false] :=
  @free_part 187 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1100)

theorem part16a187s100 : Part 16 187 [true,false,false] :=
  @combine 16 187 [true,false,false] (by decide) part16a187s0100 part16a187s1100

theorem part16a187s00 : Part 16 187 [false,false] :=
  @combine 16 187 [false,false] (by decide) part16a187s000 part16a187s100

theorem part16a187s0010 : Part 16 187 [false,false,true,false] :=
  @free_part 187 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0010)

theorem part16a187s1010 : Part 16 187 [true,false,true,false] :=
  @free_part 187 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1010)

theorem part16a187s010 : Part 16 187 [false,true,false] :=
  @combine 16 187 [false,true,false] (by decide) part16a187s0010 part16a187s1010

theorem part16a187s0110 : Part 16 187 [false,true,true,false] :=
  @free_part 187 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0110)

theorem part16a187s1110 : Part 16 187 [true,true,true,false] :=
  @free_part 187 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1110)

theorem part16a187s110 : Part 16 187 [true,true,false] :=
  @combine 16 187 [true,true,false] (by decide) part16a187s0110 part16a187s1110

theorem part16a187s10 : Part 16 187 [true,false] :=
  @combine 16 187 [true,false] (by decide) part16a187s010 part16a187s110

theorem part16a187s0 : Part 16 187 [false] :=
  @combine 16 187 [false] (by decide) part16a187s00 part16a187s10

theorem part16a187s0001 : Part 16 187 [false,false,false,true] :=
  @free_part 187 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0001)

theorem part16a187s1001 : Part 16 187 [true,false,false,true] :=
  @free_part 187 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1001)

theorem part16a187s001 : Part 16 187 [false,false,true] :=
  @combine 16 187 [false,false,true] (by decide) part16a187s0001 part16a187s1001

theorem part16a187s0101 : Part 16 187 [false,true,false,true] :=
  @free_part 187 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0101)

theorem part16a187s1101 : Part 16 187 [true,true,false,true] :=
  @free_part 187 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1101)

theorem part16a187s101 : Part 16 187 [true,false,true] :=
  @combine 16 187 [true,false,true] (by decide) part16a187s0101 part16a187s1101

theorem part16a187s01 : Part 16 187 [false,true] :=
  @combine 16 187 [false,true] (by decide) part16a187s001 part16a187s101

theorem part16a187s0011 : Part 16 187 [false,false,true,true] :=
  @free_part 187 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0011)

theorem part16a187s1011 : Part 16 187 [true,false,true,true] :=
  @free_part 187 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1011)

theorem part16a187s011 : Part 16 187 [false,true,true] :=
  @combine 16 187 [false,true,true] (by decide) part16a187s0011 part16a187s1011

theorem part16a187s0111 : Part 16 187 [false,true,true,true] :=
  @free_part 187 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s0111)

theorem part16a187s1111 : Part 16 187 [true,true,true,true] :=
  @free_part 187 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a187s1111)

theorem part16a187s111 : Part 16 187 [true,true,true] :=
  @combine 16 187 [true,true,true] (by decide) part16a187s0111 part16a187s1111

theorem part16a187s11 : Part 16 187 [true,true] :=
  @combine 16 187 [true,true] (by decide) part16a187s011 part16a187s111

theorem part16a187s1 : Part 16 187 [true] :=
  @combine 16 187 [true] (by decide) part16a187s01 part16a187s11

theorem part16a187s : Part 16 187 [] :=
  @combine 16 187 [] (by decide) part16a187s0 part16a187s1

theorem row16a187n1 : Block 16 187 1 :=
  by
    intro i hl hu
    rw [show i=187 by omega]
    exact finish part16a187s

theorem part16a188s0000 : Part 16 188 [false,false,false,false] :=
  @free_part 188 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0000)

theorem part16a188s1000 : Part 16 188 [true,false,false,false] :=
  @free_part 188 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1000)

theorem part16a188s000 : Part 16 188 [false,false,false] :=
  @combine 16 188 [false,false,false] (by decide) part16a188s0000 part16a188s1000

theorem part16a188s0100 : Part 16 188 [false,true,false,false] :=
  @free_part 188 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0100)

theorem part16a188s1100 : Part 16 188 [true,true,false,false] :=
  @free_part 188 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1100)

theorem part16a188s100 : Part 16 188 [true,false,false] :=
  @combine 16 188 [true,false,false] (by decide) part16a188s0100 part16a188s1100

theorem part16a188s00 : Part 16 188 [false,false] :=
  @combine 16 188 [false,false] (by decide) part16a188s000 part16a188s100

theorem part16a188s0010 : Part 16 188 [false,false,true,false] :=
  @free_part 188 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0010)

theorem part16a188s1010 : Part 16 188 [true,false,true,false] :=
  @free_part 188 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1010)

theorem part16a188s010 : Part 16 188 [false,true,false] :=
  @combine 16 188 [false,true,false] (by decide) part16a188s0010 part16a188s1010

theorem part16a188s0110 : Part 16 188 [false,true,true,false] :=
  @free_part 188 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0110)

theorem part16a188s1110 : Part 16 188 [true,true,true,false] :=
  @free_part 188 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1110)

theorem part16a188s110 : Part 16 188 [true,true,false] :=
  @combine 16 188 [true,true,false] (by decide) part16a188s0110 part16a188s1110

theorem part16a188s10 : Part 16 188 [true,false] :=
  @combine 16 188 [true,false] (by decide) part16a188s010 part16a188s110

theorem part16a188s0 : Part 16 188 [false] :=
  @combine 16 188 [false] (by decide) part16a188s00 part16a188s10

theorem part16a188s0001 : Part 16 188 [false,false,false,true] :=
  @free_part 188 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0001)

theorem part16a188s1001 : Part 16 188 [true,false,false,true] :=
  @free_part 188 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1001)

theorem part16a188s001 : Part 16 188 [false,false,true] :=
  @combine 16 188 [false,false,true] (by decide) part16a188s0001 part16a188s1001

theorem part16a188s0101 : Part 16 188 [false,true,false,true] :=
  @free_part 188 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0101)

theorem part16a188s1101 : Part 16 188 [true,true,false,true] :=
  @free_part 188 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1101)

theorem part16a188s101 : Part 16 188 [true,false,true] :=
  @combine 16 188 [true,false,true] (by decide) part16a188s0101 part16a188s1101

theorem part16a188s01 : Part 16 188 [false,true] :=
  @combine 16 188 [false,true] (by decide) part16a188s001 part16a188s101

theorem part16a188s0011 : Part 16 188 [false,false,true,true] :=
  @free_part 188 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0011)

theorem part16a188s1011 : Part 16 188 [true,false,true,true] :=
  @free_part 188 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1011)

theorem part16a188s011 : Part 16 188 [false,true,true] :=
  @combine 16 188 [false,true,true] (by decide) part16a188s0011 part16a188s1011

theorem part16a188s0111 : Part 16 188 [false,true,true,true] :=
  @free_part 188 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s0111)

theorem part16a188s1111 : Part 16 188 [true,true,true,true] :=
  @free_part 188 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a188s1111)

theorem part16a188s111 : Part 16 188 [true,true,true] :=
  @combine 16 188 [true,true,true] (by decide) part16a188s0111 part16a188s1111

theorem part16a188s11 : Part 16 188 [true,true] :=
  @combine 16 188 [true,true] (by decide) part16a188s011 part16a188s111

theorem part16a188s1 : Part 16 188 [true] :=
  @combine 16 188 [true] (by decide) part16a188s01 part16a188s11

theorem part16a188s : Part 16 188 [] :=
  @combine 16 188 [] (by decide) part16a188s0 part16a188s1

theorem row16a188n1 : Block 16 188 1 :=
  by
    intro i hl hu
    rw [show i=188 by omega]
    exact finish part16a188s

theorem row16a187n2 : Block 16 187 2 :=
  @merge 16 187 1 1 row16a187n1 row16a188n1

theorem part16a189s0000 : Part 16 189 [false,false,false,false] :=
  @free_part 189 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0000)

theorem part16a189s1000 : Part 16 189 [true,false,false,false] :=
  @free_part 189 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1000)

theorem part16a189s000 : Part 16 189 [false,false,false] :=
  @combine 16 189 [false,false,false] (by decide) part16a189s0000 part16a189s1000

theorem part16a189s0100 : Part 16 189 [false,true,false,false] :=
  @free_part 189 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0100)

theorem part16a189s1100 : Part 16 189 [true,true,false,false] :=
  @free_part 189 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1100)

theorem part16a189s100 : Part 16 189 [true,false,false] :=
  @combine 16 189 [true,false,false] (by decide) part16a189s0100 part16a189s1100

theorem part16a189s00 : Part 16 189 [false,false] :=
  @combine 16 189 [false,false] (by decide) part16a189s000 part16a189s100

theorem part16a189s0010 : Part 16 189 [false,false,true,false] :=
  @free_part 189 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0010)

theorem part16a189s1010 : Part 16 189 [true,false,true,false] :=
  @free_part 189 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1010)

theorem part16a189s010 : Part 16 189 [false,true,false] :=
  @combine 16 189 [false,true,false] (by decide) part16a189s0010 part16a189s1010

theorem part16a189s0110 : Part 16 189 [false,true,true,false] :=
  @free_part 189 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0110)

theorem part16a189s1110 : Part 16 189 [true,true,true,false] :=
  @free_part 189 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1110)

theorem part16a189s110 : Part 16 189 [true,true,false] :=
  @combine 16 189 [true,true,false] (by decide) part16a189s0110 part16a189s1110

theorem part16a189s10 : Part 16 189 [true,false] :=
  @combine 16 189 [true,false] (by decide) part16a189s010 part16a189s110

theorem part16a189s0 : Part 16 189 [false] :=
  @combine 16 189 [false] (by decide) part16a189s00 part16a189s10

theorem part16a189s0001 : Part 16 189 [false,false,false,true] :=
  @free_part 189 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0001)

theorem part16a189s1001 : Part 16 189 [true,false,false,true] :=
  @free_part 189 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1001)

theorem part16a189s001 : Part 16 189 [false,false,true] :=
  @combine 16 189 [false,false,true] (by decide) part16a189s0001 part16a189s1001

theorem part16a189s0101 : Part 16 189 [false,true,false,true] :=
  @free_part 189 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0101)

theorem part16a189s1101 : Part 16 189 [true,true,false,true] :=
  @free_part 189 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1101)

theorem part16a189s101 : Part 16 189 [true,false,true] :=
  @combine 16 189 [true,false,true] (by decide) part16a189s0101 part16a189s1101

theorem part16a189s01 : Part 16 189 [false,true] :=
  @combine 16 189 [false,true] (by decide) part16a189s001 part16a189s101

theorem part16a189s0011 : Part 16 189 [false,false,true,true] :=
  @free_part 189 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0011)

theorem part16a189s1011 : Part 16 189 [true,false,true,true] :=
  @free_part 189 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1011)

theorem part16a189s011 : Part 16 189 [false,true,true] :=
  @combine 16 189 [false,true,true] (by decide) part16a189s0011 part16a189s1011

theorem part16a189s0111 : Part 16 189 [false,true,true,true] :=
  @free_part 189 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s0111)

theorem part16a189s1111 : Part 16 189 [true,true,true,true] :=
  @free_part 189 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a189s1111)

theorem part16a189s111 : Part 16 189 [true,true,true] :=
  @combine 16 189 [true,true,true] (by decide) part16a189s0111 part16a189s1111

theorem part16a189s11 : Part 16 189 [true,true] :=
  @combine 16 189 [true,true] (by decide) part16a189s011 part16a189s111

theorem part16a189s1 : Part 16 189 [true] :=
  @combine 16 189 [true] (by decide) part16a189s01 part16a189s11

theorem part16a189s : Part 16 189 [] :=
  @combine 16 189 [] (by decide) part16a189s0 part16a189s1

theorem row16a189n1 : Block 16 189 1 :=
  by
    intro i hl hu
    rw [show i=189 by omega]
    exact finish part16a189s

theorem part16a190s0000 : Part 16 190 [false,false,false,false] :=
  @free_part 190 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0000)

theorem part16a190s1000 : Part 16 190 [true,false,false,false] :=
  @free_part 190 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1000)

theorem part16a190s000 : Part 16 190 [false,false,false] :=
  @combine 16 190 [false,false,false] (by decide) part16a190s0000 part16a190s1000

theorem part16a190s0100 : Part 16 190 [false,true,false,false] :=
  @free_part 190 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0100)

theorem part16a190s1100 : Part 16 190 [true,true,false,false] :=
  @free_part 190 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1100)

theorem part16a190s100 : Part 16 190 [true,false,false] :=
  @combine 16 190 [true,false,false] (by decide) part16a190s0100 part16a190s1100

theorem part16a190s00 : Part 16 190 [false,false] :=
  @combine 16 190 [false,false] (by decide) part16a190s000 part16a190s100

theorem part16a190s0010 : Part 16 190 [false,false,true,false] :=
  @free_part 190 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0010)

theorem part16a190s1010 : Part 16 190 [true,false,true,false] :=
  @free_part 190 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1010)

theorem part16a190s010 : Part 16 190 [false,true,false] :=
  @combine 16 190 [false,true,false] (by decide) part16a190s0010 part16a190s1010

theorem part16a190s0110 : Part 16 190 [false,true,true,false] :=
  @free_part 190 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0110)

theorem part16a190s1110 : Part 16 190 [true,true,true,false] :=
  @free_part 190 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1110)

theorem part16a190s110 : Part 16 190 [true,true,false] :=
  @combine 16 190 [true,true,false] (by decide) part16a190s0110 part16a190s1110

theorem part16a190s10 : Part 16 190 [true,false] :=
  @combine 16 190 [true,false] (by decide) part16a190s010 part16a190s110

theorem part16a190s0 : Part 16 190 [false] :=
  @combine 16 190 [false] (by decide) part16a190s00 part16a190s10

theorem part16a190s0001 : Part 16 190 [false,false,false,true] :=
  @free_part 190 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0001)

theorem part16a190s1001 : Part 16 190 [true,false,false,true] :=
  @free_part 190 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1001)

theorem part16a190s001 : Part 16 190 [false,false,true] :=
  @combine 16 190 [false,false,true] (by decide) part16a190s0001 part16a190s1001

theorem part16a190s0101 : Part 16 190 [false,true,false,true] :=
  @free_part 190 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0101)

theorem part16a190s1101 : Part 16 190 [true,true,false,true] :=
  @free_part 190 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1101)

theorem part16a190s101 : Part 16 190 [true,false,true] :=
  @combine 16 190 [true,false,true] (by decide) part16a190s0101 part16a190s1101

theorem part16a190s01 : Part 16 190 [false,true] :=
  @combine 16 190 [false,true] (by decide) part16a190s001 part16a190s101

theorem part16a190s0011 : Part 16 190 [false,false,true,true] :=
  @free_part 190 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0011)

theorem part16a190s1011 : Part 16 190 [true,false,true,true] :=
  @free_part 190 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1011)

theorem part16a190s011 : Part 16 190 [false,true,true] :=
  @combine 16 190 [false,true,true] (by decide) part16a190s0011 part16a190s1011

theorem part16a190s0111 : Part 16 190 [false,true,true,true] :=
  @free_part 190 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s0111)

theorem part16a190s1111 : Part 16 190 [true,true,true,true] :=
  @free_part 190 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a190s1111)

theorem part16a190s111 : Part 16 190 [true,true,true] :=
  @combine 16 190 [true,true,true] (by decide) part16a190s0111 part16a190s1111

theorem part16a190s11 : Part 16 190 [true,true] :=
  @combine 16 190 [true,true] (by decide) part16a190s011 part16a190s111

theorem part16a190s1 : Part 16 190 [true] :=
  @combine 16 190 [true] (by decide) part16a190s01 part16a190s11

theorem part16a190s : Part 16 190 [] :=
  @combine 16 190 [] (by decide) part16a190s0 part16a190s1

theorem row16a190n1 : Block 16 190 1 :=
  by
    intro i hl hu
    rw [show i=190 by omega]
    exact finish part16a190s

theorem row16a189n2 : Block 16 189 2 :=
  @merge 16 189 1 1 row16a189n1 row16a190n1

theorem row16a187n4 : Block 16 187 4 :=
  @merge 16 187 2 2 row16a187n2 row16a189n2

theorem part16a191s0000 : Part 16 191 [false,false,false,false] :=
  @free_part 191 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0000)

theorem part16a191s1000 : Part 16 191 [true,false,false,false] :=
  @free_part 191 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1000)

theorem part16a191s000 : Part 16 191 [false,false,false] :=
  @combine 16 191 [false,false,false] (by decide) part16a191s0000 part16a191s1000

theorem part16a191s0100 : Part 16 191 [false,true,false,false] :=
  @free_part 191 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0100)

theorem part16a191s1100 : Part 16 191 [true,true,false,false] :=
  @free_part 191 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1100)

theorem part16a191s100 : Part 16 191 [true,false,false] :=
  @combine 16 191 [true,false,false] (by decide) part16a191s0100 part16a191s1100

theorem part16a191s00 : Part 16 191 [false,false] :=
  @combine 16 191 [false,false] (by decide) part16a191s000 part16a191s100

theorem part16a191s0010 : Part 16 191 [false,false,true,false] :=
  @free_part 191 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0010)

theorem part16a191s1010 : Part 16 191 [true,false,true,false] :=
  @free_part 191 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1010)

theorem part16a191s010 : Part 16 191 [false,true,false] :=
  @combine 16 191 [false,true,false] (by decide) part16a191s0010 part16a191s1010

theorem part16a191s0110 : Part 16 191 [false,true,true,false] :=
  @free_part 191 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0110)

theorem part16a191s1110 : Part 16 191 [true,true,true,false] :=
  @free_part 191 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1110)

theorem part16a191s110 : Part 16 191 [true,true,false] :=
  @combine 16 191 [true,true,false] (by decide) part16a191s0110 part16a191s1110

theorem part16a191s10 : Part 16 191 [true,false] :=
  @combine 16 191 [true,false] (by decide) part16a191s010 part16a191s110

theorem part16a191s0 : Part 16 191 [false] :=
  @combine 16 191 [false] (by decide) part16a191s00 part16a191s10

theorem part16a191s0001 : Part 16 191 [false,false,false,true] :=
  @free_part 191 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0001)

theorem part16a191s1001 : Part 16 191 [true,false,false,true] :=
  @free_part 191 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1001)

theorem part16a191s001 : Part 16 191 [false,false,true] :=
  @combine 16 191 [false,false,true] (by decide) part16a191s0001 part16a191s1001

theorem part16a191s0101 : Part 16 191 [false,true,false,true] :=
  @free_part 191 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0101)

theorem part16a191s1101 : Part 16 191 [true,true,false,true] :=
  @free_part 191 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1101)

theorem part16a191s101 : Part 16 191 [true,false,true] :=
  @combine 16 191 [true,false,true] (by decide) part16a191s0101 part16a191s1101

theorem part16a191s01 : Part 16 191 [false,true] :=
  @combine 16 191 [false,true] (by decide) part16a191s001 part16a191s101

theorem part16a191s0011 : Part 16 191 [false,false,true,true] :=
  @free_part 191 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0011)

theorem part16a191s1011 : Part 16 191 [true,false,true,true] :=
  @free_part 191 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1011)

theorem part16a191s011 : Part 16 191 [false,true,true] :=
  @combine 16 191 [false,true,true] (by decide) part16a191s0011 part16a191s1011

theorem part16a191s0111 : Part 16 191 [false,true,true,true] :=
  @free_part 191 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s0111)

theorem part16a191s1111 : Part 16 191 [true,true,true,true] :=
  @free_part 191 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a191s1111)

theorem part16a191s111 : Part 16 191 [true,true,true] :=
  @combine 16 191 [true,true,true] (by decide) part16a191s0111 part16a191s1111

theorem part16a191s11 : Part 16 191 [true,true] :=
  @combine 16 191 [true,true] (by decide) part16a191s011 part16a191s111

theorem part16a191s1 : Part 16 191 [true] :=
  @combine 16 191 [true] (by decide) part16a191s01 part16a191s11

theorem part16a191s : Part 16 191 [] :=
  @combine 16 191 [] (by decide) part16a191s0 part16a191s1

theorem row16a191n1 : Block 16 191 1 :=
  by
    intro i hl hu
    rw [show i=191 by omega]
    exact finish part16a191s

theorem part16a192s0000 : Part 16 192 [false,false,false,false] :=
  @free_part 192 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0000)

theorem part16a192s1000 : Part 16 192 [true,false,false,false] :=
  @free_part 192 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1000)

theorem part16a192s000 : Part 16 192 [false,false,false] :=
  @combine 16 192 [false,false,false] (by decide) part16a192s0000 part16a192s1000

theorem part16a192s0100 : Part 16 192 [false,true,false,false] :=
  @free_part 192 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0100)

theorem part16a192s1100 : Part 16 192 [true,true,false,false] :=
  @free_part 192 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1100)

theorem part16a192s100 : Part 16 192 [true,false,false] :=
  @combine 16 192 [true,false,false] (by decide) part16a192s0100 part16a192s1100

theorem part16a192s00 : Part 16 192 [false,false] :=
  @combine 16 192 [false,false] (by decide) part16a192s000 part16a192s100

theorem part16a192s0010 : Part 16 192 [false,false,true,false] :=
  @free_part 192 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0010)

theorem part16a192s1010 : Part 16 192 [true,false,true,false] :=
  @free_part 192 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1010)

theorem part16a192s010 : Part 16 192 [false,true,false] :=
  @combine 16 192 [false,true,false] (by decide) part16a192s0010 part16a192s1010

theorem part16a192s0110 : Part 16 192 [false,true,true,false] :=
  @free_part 192 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0110)

theorem part16a192s1110 : Part 16 192 [true,true,true,false] :=
  @free_part 192 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1110)

theorem part16a192s110 : Part 16 192 [true,true,false] :=
  @combine 16 192 [true,true,false] (by decide) part16a192s0110 part16a192s1110

theorem part16a192s10 : Part 16 192 [true,false] :=
  @combine 16 192 [true,false] (by decide) part16a192s010 part16a192s110

theorem part16a192s0 : Part 16 192 [false] :=
  @combine 16 192 [false] (by decide) part16a192s00 part16a192s10

theorem part16a192s0001 : Part 16 192 [false,false,false,true] :=
  @free_part 192 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0001)

theorem part16a192s1001 : Part 16 192 [true,false,false,true] :=
  @free_part 192 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1001)

theorem part16a192s001 : Part 16 192 [false,false,true] :=
  @combine 16 192 [false,false,true] (by decide) part16a192s0001 part16a192s1001

theorem part16a192s0101 : Part 16 192 [false,true,false,true] :=
  @free_part 192 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0101)

theorem part16a192s1101 : Part 16 192 [true,true,false,true] :=
  @free_part 192 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1101)

theorem part16a192s101 : Part 16 192 [true,false,true] :=
  @combine 16 192 [true,false,true] (by decide) part16a192s0101 part16a192s1101

theorem part16a192s01 : Part 16 192 [false,true] :=
  @combine 16 192 [false,true] (by decide) part16a192s001 part16a192s101

theorem part16a192s0011 : Part 16 192 [false,false,true,true] :=
  @free_part 192 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0011)

theorem part16a192s1011 : Part 16 192 [true,false,true,true] :=
  @free_part 192 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1011)

theorem part16a192s011 : Part 16 192 [false,true,true] :=
  @combine 16 192 [false,true,true] (by decide) part16a192s0011 part16a192s1011

theorem part16a192s0111 : Part 16 192 [false,true,true,true] :=
  @free_part 192 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s0111)

theorem part16a192s1111 : Part 16 192 [true,true,true,true] :=
  @free_part 192 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a192s1111)

theorem part16a192s111 : Part 16 192 [true,true,true] :=
  @combine 16 192 [true,true,true] (by decide) part16a192s0111 part16a192s1111

theorem part16a192s11 : Part 16 192 [true,true] :=
  @combine 16 192 [true,true] (by decide) part16a192s011 part16a192s111

theorem part16a192s1 : Part 16 192 [true] :=
  @combine 16 192 [true] (by decide) part16a192s01 part16a192s11

theorem part16a192s : Part 16 192 [] :=
  @combine 16 192 [] (by decide) part16a192s0 part16a192s1

theorem row16a192n1 : Block 16 192 1 :=
  by
    intro i hl hu
    rw [show i=192 by omega]
    exact finish part16a192s

theorem row16a191n2 : Block 16 191 2 :=
  @merge 16 191 1 1 row16a191n1 row16a192n1

theorem part16a193s0000 : Part 16 193 [false,false,false,false] :=
  @free_part 193 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0000)

theorem part16a193s1000 : Part 16 193 [true,false,false,false] :=
  @free_part 193 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1000)

theorem part16a193s000 : Part 16 193 [false,false,false] :=
  @combine 16 193 [false,false,false] (by decide) part16a193s0000 part16a193s1000

theorem part16a193s0100 : Part 16 193 [false,true,false,false] :=
  @free_part 193 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0100)

theorem part16a193s1100 : Part 16 193 [true,true,false,false] :=
  @free_part 193 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1100)

theorem part16a193s100 : Part 16 193 [true,false,false] :=
  @combine 16 193 [true,false,false] (by decide) part16a193s0100 part16a193s1100

theorem part16a193s00 : Part 16 193 [false,false] :=
  @combine 16 193 [false,false] (by decide) part16a193s000 part16a193s100

theorem part16a193s0010 : Part 16 193 [false,false,true,false] :=
  @free_part 193 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0010)

theorem part16a193s1010 : Part 16 193 [true,false,true,false] :=
  @free_part 193 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1010)

theorem part16a193s010 : Part 16 193 [false,true,false] :=
  @combine 16 193 [false,true,false] (by decide) part16a193s0010 part16a193s1010

theorem part16a193s0110 : Part 16 193 [false,true,true,false] :=
  @free_part 193 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0110)

theorem part16a193s1110 : Part 16 193 [true,true,true,false] :=
  @free_part 193 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1110)

theorem part16a193s110 : Part 16 193 [true,true,false] :=
  @combine 16 193 [true,true,false] (by decide) part16a193s0110 part16a193s1110

theorem part16a193s10 : Part 16 193 [true,false] :=
  @combine 16 193 [true,false] (by decide) part16a193s010 part16a193s110

theorem part16a193s0 : Part 16 193 [false] :=
  @combine 16 193 [false] (by decide) part16a193s00 part16a193s10

theorem part16a193s0001 : Part 16 193 [false,false,false,true] :=
  @free_part 193 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0001)

theorem part16a193s1001 : Part 16 193 [true,false,false,true] :=
  @free_part 193 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1001)

theorem part16a193s001 : Part 16 193 [false,false,true] :=
  @combine 16 193 [false,false,true] (by decide) part16a193s0001 part16a193s1001

theorem part16a193s0101 : Part 16 193 [false,true,false,true] :=
  @free_part 193 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0101)

theorem part16a193s1101 : Part 16 193 [true,true,false,true] :=
  @free_part 193 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1101)

theorem part16a193s101 : Part 16 193 [true,false,true] :=
  @combine 16 193 [true,false,true] (by decide) part16a193s0101 part16a193s1101

theorem part16a193s01 : Part 16 193 [false,true] :=
  @combine 16 193 [false,true] (by decide) part16a193s001 part16a193s101

theorem part16a193s0011 : Part 16 193 [false,false,true,true] :=
  @free_part 193 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0011)

theorem part16a193s1011 : Part 16 193 [true,false,true,true] :=
  @free_part 193 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1011)

theorem part16a193s011 : Part 16 193 [false,true,true] :=
  @combine 16 193 [false,true,true] (by decide) part16a193s0011 part16a193s1011

theorem part16a193s0111 : Part 16 193 [false,true,true,true] :=
  @free_part 193 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s0111)

theorem part16a193s1111 : Part 16 193 [true,true,true,true] :=
  @free_part 193 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a193s1111)

theorem part16a193s111 : Part 16 193 [true,true,true] :=
  @combine 16 193 [true,true,true] (by decide) part16a193s0111 part16a193s1111

theorem part16a193s11 : Part 16 193 [true,true] :=
  @combine 16 193 [true,true] (by decide) part16a193s011 part16a193s111

theorem part16a193s1 : Part 16 193 [true] :=
  @combine 16 193 [true] (by decide) part16a193s01 part16a193s11

theorem part16a193s : Part 16 193 [] :=
  @combine 16 193 [] (by decide) part16a193s0 part16a193s1

theorem row16a193n1 : Block 16 193 1 :=
  by
    intro i hl hu
    rw [show i=193 by omega]
    exact finish part16a193s

theorem part16a194s0000 : Part 16 194 [false,false,false,false] :=
  @free_part 194 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0000)

theorem part16a194s1000 : Part 16 194 [true,false,false,false] :=
  @free_part 194 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1000)

theorem part16a194s000 : Part 16 194 [false,false,false] :=
  @combine 16 194 [false,false,false] (by decide) part16a194s0000 part16a194s1000

theorem part16a194s0100 : Part 16 194 [false,true,false,false] :=
  @free_part 194 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0100)

theorem part16a194s1100 : Part 16 194 [true,true,false,false] :=
  @free_part 194 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1100)

theorem part16a194s100 : Part 16 194 [true,false,false] :=
  @combine 16 194 [true,false,false] (by decide) part16a194s0100 part16a194s1100

theorem part16a194s00 : Part 16 194 [false,false] :=
  @combine 16 194 [false,false] (by decide) part16a194s000 part16a194s100

theorem part16a194s0010 : Part 16 194 [false,false,true,false] :=
  @free_part 194 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0010)

theorem part16a194s1010 : Part 16 194 [true,false,true,false] :=
  @free_part 194 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1010)

theorem part16a194s010 : Part 16 194 [false,true,false] :=
  @combine 16 194 [false,true,false] (by decide) part16a194s0010 part16a194s1010

theorem part16a194s0110 : Part 16 194 [false,true,true,false] :=
  @free_part 194 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0110)

theorem part16a194s1110 : Part 16 194 [true,true,true,false] :=
  @free_part 194 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1110)

theorem part16a194s110 : Part 16 194 [true,true,false] :=
  @combine 16 194 [true,true,false] (by decide) part16a194s0110 part16a194s1110

theorem part16a194s10 : Part 16 194 [true,false] :=
  @combine 16 194 [true,false] (by decide) part16a194s010 part16a194s110

theorem part16a194s0 : Part 16 194 [false] :=
  @combine 16 194 [false] (by decide) part16a194s00 part16a194s10

theorem part16a194s0001 : Part 16 194 [false,false,false,true] :=
  @free_part 194 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0001)

theorem part16a194s1001 : Part 16 194 [true,false,false,true] :=
  @free_part 194 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1001)

theorem part16a194s001 : Part 16 194 [false,false,true] :=
  @combine 16 194 [false,false,true] (by decide) part16a194s0001 part16a194s1001

theorem part16a194s0101 : Part 16 194 [false,true,false,true] :=
  @free_part 194 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0101)

theorem part16a194s1101 : Part 16 194 [true,true,false,true] :=
  @free_part 194 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1101)

theorem part16a194s101 : Part 16 194 [true,false,true] :=
  @combine 16 194 [true,false,true] (by decide) part16a194s0101 part16a194s1101

theorem part16a194s01 : Part 16 194 [false,true] :=
  @combine 16 194 [false,true] (by decide) part16a194s001 part16a194s101

theorem part16a194s0011 : Part 16 194 [false,false,true,true] :=
  @free_part 194 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0011)

theorem part16a194s1011 : Part 16 194 [true,false,true,true] :=
  @free_part 194 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1011)

theorem part16a194s011 : Part 16 194 [false,true,true] :=
  @combine 16 194 [false,true,true] (by decide) part16a194s0011 part16a194s1011

theorem part16a194s0111 : Part 16 194 [false,true,true,true] :=
  @free_part 194 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s0111)

theorem part16a194s1111 : Part 16 194 [true,true,true,true] :=
  @free_part 194 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a194s1111)

theorem part16a194s111 : Part 16 194 [true,true,true] :=
  @combine 16 194 [true,true,true] (by decide) part16a194s0111 part16a194s1111

theorem part16a194s11 : Part 16 194 [true,true] :=
  @combine 16 194 [true,true] (by decide) part16a194s011 part16a194s111

theorem part16a194s1 : Part 16 194 [true] :=
  @combine 16 194 [true] (by decide) part16a194s01 part16a194s11

theorem part16a194s : Part 16 194 [] :=
  @combine 16 194 [] (by decide) part16a194s0 part16a194s1

theorem row16a194n1 : Block 16 194 1 :=
  by
    intro i hl hu
    rw [show i=194 by omega]
    exact finish part16a194s

theorem part16a195s0000 : Part 16 195 [false,false,false,false] :=
  @free_part 195 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0000)

theorem part16a195s1000 : Part 16 195 [true,false,false,false] :=
  @free_part 195 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1000)

theorem part16a195s000 : Part 16 195 [false,false,false] :=
  @combine 16 195 [false,false,false] (by decide) part16a195s0000 part16a195s1000

theorem part16a195s0100 : Part 16 195 [false,true,false,false] :=
  @free_part 195 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0100)

theorem part16a195s1100 : Part 16 195 [true,true,false,false] :=
  @free_part 195 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1100)

theorem part16a195s100 : Part 16 195 [true,false,false] :=
  @combine 16 195 [true,false,false] (by decide) part16a195s0100 part16a195s1100

theorem part16a195s00 : Part 16 195 [false,false] :=
  @combine 16 195 [false,false] (by decide) part16a195s000 part16a195s100

theorem part16a195s0010 : Part 16 195 [false,false,true,false] :=
  @free_part 195 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0010)

theorem part16a195s1010 : Part 16 195 [true,false,true,false] :=
  @free_part 195 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1010)

theorem part16a195s010 : Part 16 195 [false,true,false] :=
  @combine 16 195 [false,true,false] (by decide) part16a195s0010 part16a195s1010

theorem part16a195s0110 : Part 16 195 [false,true,true,false] :=
  @free_part 195 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0110)

theorem part16a195s1110 : Part 16 195 [true,true,true,false] :=
  @free_part 195 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1110)

theorem part16a195s110 : Part 16 195 [true,true,false] :=
  @combine 16 195 [true,true,false] (by decide) part16a195s0110 part16a195s1110

theorem part16a195s10 : Part 16 195 [true,false] :=
  @combine 16 195 [true,false] (by decide) part16a195s010 part16a195s110

theorem part16a195s0 : Part 16 195 [false] :=
  @combine 16 195 [false] (by decide) part16a195s00 part16a195s10

theorem part16a195s0001 : Part 16 195 [false,false,false,true] :=
  @free_part 195 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0001)

theorem part16a195s1001 : Part 16 195 [true,false,false,true] :=
  @free_part 195 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1001)

theorem part16a195s001 : Part 16 195 [false,false,true] :=
  @combine 16 195 [false,false,true] (by decide) part16a195s0001 part16a195s1001

theorem part16a195s0101 : Part 16 195 [false,true,false,true] :=
  @free_part 195 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0101)

theorem part16a195s1101 : Part 16 195 [true,true,false,true] :=
  @free_part 195 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1101)

theorem part16a195s101 : Part 16 195 [true,false,true] :=
  @combine 16 195 [true,false,true] (by decide) part16a195s0101 part16a195s1101

theorem part16a195s01 : Part 16 195 [false,true] :=
  @combine 16 195 [false,true] (by decide) part16a195s001 part16a195s101

theorem part16a195s0011 : Part 16 195 [false,false,true,true] :=
  @free_part 195 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0011)

theorem part16a195s1011 : Part 16 195 [true,false,true,true] :=
  @free_part 195 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1011)

theorem part16a195s011 : Part 16 195 [false,true,true] :=
  @combine 16 195 [false,true,true] (by decide) part16a195s0011 part16a195s1011

theorem part16a195s0111 : Part 16 195 [false,true,true,true] :=
  @free_part 195 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s0111)

theorem part16a195s1111 : Part 16 195 [true,true,true,true] :=
  @free_part 195 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a195s1111)

theorem part16a195s111 : Part 16 195 [true,true,true] :=
  @combine 16 195 [true,true,true] (by decide) part16a195s0111 part16a195s1111

theorem part16a195s11 : Part 16 195 [true,true] :=
  @combine 16 195 [true,true] (by decide) part16a195s011 part16a195s111

theorem part16a195s1 : Part 16 195 [true] :=
  @combine 16 195 [true] (by decide) part16a195s01 part16a195s11

theorem part16a195s : Part 16 195 [] :=
  @combine 16 195 [] (by decide) part16a195s0 part16a195s1

theorem row16a195n1 : Block 16 195 1 :=
  by
    intro i hl hu
    rw [show i=195 by omega]
    exact finish part16a195s

theorem row16a194n2 : Block 16 194 2 :=
  @merge 16 194 1 1 row16a194n1 row16a195n1

theorem row16a193n3 : Block 16 193 3 :=
  @merge 16 193 1 2 row16a193n1 row16a194n2

theorem row16a191n5 : Block 16 191 5 :=
  @merge 16 191 2 3 row16a191n2 row16a193n3

theorem row16a187n9 : Block 16 187 9 :=
  @merge 16 187 4 5 row16a187n4 row16a191n5

theorem part16a196s0000 : Part 16 196 [false,false,false,false] :=
  @free_part 196 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0000)

theorem part16a196s1000 : Part 16 196 [true,false,false,false] :=
  @free_part 196 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1000)

theorem part16a196s000 : Part 16 196 [false,false,false] :=
  @combine 16 196 [false,false,false] (by decide) part16a196s0000 part16a196s1000

theorem part16a196s0100 : Part 16 196 [false,true,false,false] :=
  @free_part 196 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0100)

theorem part16a196s1100 : Part 16 196 [true,true,false,false] :=
  @free_part 196 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1100)

theorem part16a196s100 : Part 16 196 [true,false,false] :=
  @combine 16 196 [true,false,false] (by decide) part16a196s0100 part16a196s1100

theorem part16a196s00 : Part 16 196 [false,false] :=
  @combine 16 196 [false,false] (by decide) part16a196s000 part16a196s100

theorem part16a196s0010 : Part 16 196 [false,false,true,false] :=
  @free_part 196 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0010)

theorem part16a196s1010 : Part 16 196 [true,false,true,false] :=
  @free_part 196 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1010)

theorem part16a196s010 : Part 16 196 [false,true,false] :=
  @combine 16 196 [false,true,false] (by decide) part16a196s0010 part16a196s1010

theorem part16a196s0110 : Part 16 196 [false,true,true,false] :=
  @free_part 196 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0110)

theorem part16a196s1110 : Part 16 196 [true,true,true,false] :=
  @free_part 196 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1110)

theorem part16a196s110 : Part 16 196 [true,true,false] :=
  @combine 16 196 [true,true,false] (by decide) part16a196s0110 part16a196s1110

theorem part16a196s10 : Part 16 196 [true,false] :=
  @combine 16 196 [true,false] (by decide) part16a196s010 part16a196s110

theorem part16a196s0 : Part 16 196 [false] :=
  @combine 16 196 [false] (by decide) part16a196s00 part16a196s10

theorem part16a196s0001 : Part 16 196 [false,false,false,true] :=
  @free_part 196 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0001)

theorem part16a196s1001 : Part 16 196 [true,false,false,true] :=
  @free_part 196 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1001)

theorem part16a196s001 : Part 16 196 [false,false,true] :=
  @combine 16 196 [false,false,true] (by decide) part16a196s0001 part16a196s1001

theorem part16a196s0101 : Part 16 196 [false,true,false,true] :=
  @free_part 196 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0101)

theorem part16a196s1101 : Part 16 196 [true,true,false,true] :=
  @free_part 196 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1101)

theorem part16a196s101 : Part 16 196 [true,false,true] :=
  @combine 16 196 [true,false,true] (by decide) part16a196s0101 part16a196s1101

theorem part16a196s01 : Part 16 196 [false,true] :=
  @combine 16 196 [false,true] (by decide) part16a196s001 part16a196s101

theorem part16a196s0011 : Part 16 196 [false,false,true,true] :=
  @free_part 196 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0011)

theorem part16a196s1011 : Part 16 196 [true,false,true,true] :=
  @free_part 196 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1011)

theorem part16a196s011 : Part 16 196 [false,true,true] :=
  @combine 16 196 [false,true,true] (by decide) part16a196s0011 part16a196s1011

theorem part16a196s0111 : Part 16 196 [false,true,true,true] :=
  @free_part 196 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s0111)

theorem part16a196s1111 : Part 16 196 [true,true,true,true] :=
  @free_part 196 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a196s1111)

theorem part16a196s111 : Part 16 196 [true,true,true] :=
  @combine 16 196 [true,true,true] (by decide) part16a196s0111 part16a196s1111

theorem part16a196s11 : Part 16 196 [true,true] :=
  @combine 16 196 [true,true] (by decide) part16a196s011 part16a196s111

theorem part16a196s1 : Part 16 196 [true] :=
  @combine 16 196 [true] (by decide) part16a196s01 part16a196s11

theorem part16a196s : Part 16 196 [] :=
  @combine 16 196 [] (by decide) part16a196s0 part16a196s1

theorem row16a196n1 : Block 16 196 1 :=
  by
    intro i hl hu
    rw [show i=196 by omega]
    exact finish part16a196s

theorem part16a197s0000 : Part 16 197 [false,false,false,false] :=
  @free_part 197 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0000)

theorem part16a197s1000 : Part 16 197 [true,false,false,false] :=
  @free_part 197 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1000)

theorem part16a197s000 : Part 16 197 [false,false,false] :=
  @combine 16 197 [false,false,false] (by decide) part16a197s0000 part16a197s1000

theorem part16a197s0100 : Part 16 197 [false,true,false,false] :=
  @free_part 197 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0100)

theorem part16a197s1100 : Part 16 197 [true,true,false,false] :=
  @free_part 197 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1100)

theorem part16a197s100 : Part 16 197 [true,false,false] :=
  @combine 16 197 [true,false,false] (by decide) part16a197s0100 part16a197s1100

theorem part16a197s00 : Part 16 197 [false,false] :=
  @combine 16 197 [false,false] (by decide) part16a197s000 part16a197s100

theorem part16a197s0010 : Part 16 197 [false,false,true,false] :=
  @free_part 197 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0010)

theorem part16a197s1010 : Part 16 197 [true,false,true,false] :=
  @free_part 197 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1010)

theorem part16a197s010 : Part 16 197 [false,true,false] :=
  @combine 16 197 [false,true,false] (by decide) part16a197s0010 part16a197s1010

theorem part16a197s0110 : Part 16 197 [false,true,true,false] :=
  @free_part 197 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0110)

theorem part16a197s1110 : Part 16 197 [true,true,true,false] :=
  @free_part 197 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1110)

theorem part16a197s110 : Part 16 197 [true,true,false] :=
  @combine 16 197 [true,true,false] (by decide) part16a197s0110 part16a197s1110

theorem part16a197s10 : Part 16 197 [true,false] :=
  @combine 16 197 [true,false] (by decide) part16a197s010 part16a197s110

theorem part16a197s0 : Part 16 197 [false] :=
  @combine 16 197 [false] (by decide) part16a197s00 part16a197s10

theorem part16a197s0001 : Part 16 197 [false,false,false,true] :=
  @free_part 197 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0001)

theorem part16a197s1001 : Part 16 197 [true,false,false,true] :=
  @free_part 197 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1001)

theorem part16a197s001 : Part 16 197 [false,false,true] :=
  @combine 16 197 [false,false,true] (by decide) part16a197s0001 part16a197s1001

theorem part16a197s0101 : Part 16 197 [false,true,false,true] :=
  @free_part 197 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0101)

theorem part16a197s1101 : Part 16 197 [true,true,false,true] :=
  @free_part 197 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1101)

theorem part16a197s101 : Part 16 197 [true,false,true] :=
  @combine 16 197 [true,false,true] (by decide) part16a197s0101 part16a197s1101

theorem part16a197s01 : Part 16 197 [false,true] :=
  @combine 16 197 [false,true] (by decide) part16a197s001 part16a197s101

theorem part16a197s0011 : Part 16 197 [false,false,true,true] :=
  @free_part 197 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0011)

theorem part16a197s1011 : Part 16 197 [true,false,true,true] :=
  @free_part 197 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1011)

theorem part16a197s011 : Part 16 197 [false,true,true] :=
  @combine 16 197 [false,true,true] (by decide) part16a197s0011 part16a197s1011

theorem part16a197s0111 : Part 16 197 [false,true,true,true] :=
  @free_part 197 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s0111)

theorem part16a197s1111 : Part 16 197 [true,true,true,true] :=
  @free_part 197 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a197s1111)

theorem part16a197s111 : Part 16 197 [true,true,true] :=
  @combine 16 197 [true,true,true] (by decide) part16a197s0111 part16a197s1111

theorem part16a197s11 : Part 16 197 [true,true] :=
  @combine 16 197 [true,true] (by decide) part16a197s011 part16a197s111

theorem part16a197s1 : Part 16 197 [true] :=
  @combine 16 197 [true] (by decide) part16a197s01 part16a197s11

theorem part16a197s : Part 16 197 [] :=
  @combine 16 197 [] (by decide) part16a197s0 part16a197s1

theorem row16a197n1 : Block 16 197 1 :=
  by
    intro i hl hu
    rw [show i=197 by omega]
    exact finish part16a197s

theorem row16a196n2 : Block 16 196 2 :=
  @merge 16 196 1 1 row16a196n1 row16a197n1

theorem part16a198s0000 : Part 16 198 [false,false,false,false] :=
  @free_part 198 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0000)

theorem part16a198s1000 : Part 16 198 [true,false,false,false] :=
  @free_part 198 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1000)

theorem part16a198s000 : Part 16 198 [false,false,false] :=
  @combine 16 198 [false,false,false] (by decide) part16a198s0000 part16a198s1000

theorem part16a198s0100 : Part 16 198 [false,true,false,false] :=
  @free_part 198 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0100)

theorem part16a198s1100 : Part 16 198 [true,true,false,false] :=
  @free_part 198 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1100)

theorem part16a198s100 : Part 16 198 [true,false,false] :=
  @combine 16 198 [true,false,false] (by decide) part16a198s0100 part16a198s1100

theorem part16a198s00 : Part 16 198 [false,false] :=
  @combine 16 198 [false,false] (by decide) part16a198s000 part16a198s100

theorem part16a198s0010 : Part 16 198 [false,false,true,false] :=
  @free_part 198 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0010)

theorem part16a198s1010 : Part 16 198 [true,false,true,false] :=
  @free_part 198 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1010)

theorem part16a198s010 : Part 16 198 [false,true,false] :=
  @combine 16 198 [false,true,false] (by decide) part16a198s0010 part16a198s1010

theorem part16a198s0110 : Part 16 198 [false,true,true,false] :=
  @free_part 198 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0110)

theorem part16a198s1110 : Part 16 198 [true,true,true,false] :=
  @free_part 198 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1110)

theorem part16a198s110 : Part 16 198 [true,true,false] :=
  @combine 16 198 [true,true,false] (by decide) part16a198s0110 part16a198s1110

theorem part16a198s10 : Part 16 198 [true,false] :=
  @combine 16 198 [true,false] (by decide) part16a198s010 part16a198s110

theorem part16a198s0 : Part 16 198 [false] :=
  @combine 16 198 [false] (by decide) part16a198s00 part16a198s10

theorem part16a198s0001 : Part 16 198 [false,false,false,true] :=
  @free_part 198 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0001)

theorem part16a198s1001 : Part 16 198 [true,false,false,true] :=
  @free_part 198 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1001)

theorem part16a198s001 : Part 16 198 [false,false,true] :=
  @combine 16 198 [false,false,true] (by decide) part16a198s0001 part16a198s1001

theorem part16a198s0101 : Part 16 198 [false,true,false,true] :=
  @free_part 198 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0101)

theorem part16a198s1101 : Part 16 198 [true,true,false,true] :=
  @free_part 198 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1101)

theorem part16a198s101 : Part 16 198 [true,false,true] :=
  @combine 16 198 [true,false,true] (by decide) part16a198s0101 part16a198s1101

theorem part16a198s01 : Part 16 198 [false,true] :=
  @combine 16 198 [false,true] (by decide) part16a198s001 part16a198s101

theorem part16a198s0011 : Part 16 198 [false,false,true,true] :=
  @free_part 198 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0011)

theorem part16a198s1011 : Part 16 198 [true,false,true,true] :=
  @free_part 198 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1011)

theorem part16a198s011 : Part 16 198 [false,true,true] :=
  @combine 16 198 [false,true,true] (by decide) part16a198s0011 part16a198s1011

theorem part16a198s0111 : Part 16 198 [false,true,true,true] :=
  @free_part 198 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s0111)

theorem part16a198s1111 : Part 16 198 [true,true,true,true] :=
  @free_part 198 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a198s1111)

theorem part16a198s111 : Part 16 198 [true,true,true] :=
  @combine 16 198 [true,true,true] (by decide) part16a198s0111 part16a198s1111

theorem part16a198s11 : Part 16 198 [true,true] :=
  @combine 16 198 [true,true] (by decide) part16a198s011 part16a198s111

theorem part16a198s1 : Part 16 198 [true] :=
  @combine 16 198 [true] (by decide) part16a198s01 part16a198s11

theorem part16a198s : Part 16 198 [] :=
  @combine 16 198 [] (by decide) part16a198s0 part16a198s1

theorem row16a198n1 : Block 16 198 1 :=
  by
    intro i hl hu
    rw [show i=198 by omega]
    exact finish part16a198s

theorem part16a199s0000 : Part 16 199 [false,false,false,false] :=
  @free_part 199 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0000)

theorem part16a199s1000 : Part 16 199 [true,false,false,false] :=
  @free_part 199 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1000)

theorem part16a199s000 : Part 16 199 [false,false,false] :=
  @combine 16 199 [false,false,false] (by decide) part16a199s0000 part16a199s1000

theorem part16a199s0100 : Part 16 199 [false,true,false,false] :=
  @free_part 199 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0100)

theorem part16a199s1100 : Part 16 199 [true,true,false,false] :=
  @free_part 199 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1100)

theorem part16a199s100 : Part 16 199 [true,false,false] :=
  @combine 16 199 [true,false,false] (by decide) part16a199s0100 part16a199s1100

theorem part16a199s00 : Part 16 199 [false,false] :=
  @combine 16 199 [false,false] (by decide) part16a199s000 part16a199s100

theorem part16a199s0010 : Part 16 199 [false,false,true,false] :=
  @free_part 199 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0010)

theorem part16a199s1010 : Part 16 199 [true,false,true,false] :=
  @free_part 199 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1010)

theorem part16a199s010 : Part 16 199 [false,true,false] :=
  @combine 16 199 [false,true,false] (by decide) part16a199s0010 part16a199s1010

theorem part16a199s0110 : Part 16 199 [false,true,true,false] :=
  @free_part 199 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0110)

theorem part16a199s1110 : Part 16 199 [true,true,true,false] :=
  @free_part 199 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1110)

theorem part16a199s110 : Part 16 199 [true,true,false] :=
  @combine 16 199 [true,true,false] (by decide) part16a199s0110 part16a199s1110

theorem part16a199s10 : Part 16 199 [true,false] :=
  @combine 16 199 [true,false] (by decide) part16a199s010 part16a199s110

theorem part16a199s0 : Part 16 199 [false] :=
  @combine 16 199 [false] (by decide) part16a199s00 part16a199s10

theorem part16a199s0001 : Part 16 199 [false,false,false,true] :=
  @free_part 199 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0001)

theorem part16a199s1001 : Part 16 199 [true,false,false,true] :=
  @free_part 199 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1001)

theorem part16a199s001 : Part 16 199 [false,false,true] :=
  @combine 16 199 [false,false,true] (by decide) part16a199s0001 part16a199s1001

theorem part16a199s0101 : Part 16 199 [false,true,false,true] :=
  @free_part 199 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0101)

theorem part16a199s1101 : Part 16 199 [true,true,false,true] :=
  @free_part 199 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1101)

theorem part16a199s101 : Part 16 199 [true,false,true] :=
  @combine 16 199 [true,false,true] (by decide) part16a199s0101 part16a199s1101

theorem part16a199s01 : Part 16 199 [false,true] :=
  @combine 16 199 [false,true] (by decide) part16a199s001 part16a199s101

theorem part16a199s0011 : Part 16 199 [false,false,true,true] :=
  @free_part 199 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0011)

theorem part16a199s1011 : Part 16 199 [true,false,true,true] :=
  @free_part 199 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1011)

theorem part16a199s011 : Part 16 199 [false,true,true] :=
  @combine 16 199 [false,true,true] (by decide) part16a199s0011 part16a199s1011

theorem part16a199s0111 : Part 16 199 [false,true,true,true] :=
  @free_part 199 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s0111)

theorem part16a199s1111 : Part 16 199 [true,true,true,true] :=
  @free_part 199 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a199s1111)

theorem part16a199s111 : Part 16 199 [true,true,true] :=
  @combine 16 199 [true,true,true] (by decide) part16a199s0111 part16a199s1111

theorem part16a199s11 : Part 16 199 [true,true] :=
  @combine 16 199 [true,true] (by decide) part16a199s011 part16a199s111

theorem part16a199s1 : Part 16 199 [true] :=
  @combine 16 199 [true] (by decide) part16a199s01 part16a199s11

theorem part16a199s : Part 16 199 [] :=
  @combine 16 199 [] (by decide) part16a199s0 part16a199s1

theorem row16a199n1 : Block 16 199 1 :=
  by
    intro i hl hu
    rw [show i=199 by omega]
    exact finish part16a199s

theorem row16a198n2 : Block 16 198 2 :=
  @merge 16 198 1 1 row16a198n1 row16a199n1

theorem row16a196n4 : Block 16 196 4 :=
  @merge 16 196 2 2 row16a196n2 row16a198n2

theorem part16a200s0000 : Part 16 200 [false,false,false,false] :=
  @free_part 200 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0000)

theorem part16a200s1000 : Part 16 200 [true,false,false,false] :=
  @free_part 200 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1000)

theorem part16a200s000 : Part 16 200 [false,false,false] :=
  @combine 16 200 [false,false,false] (by decide) part16a200s0000 part16a200s1000

theorem part16a200s0100 : Part 16 200 [false,true,false,false] :=
  @free_part 200 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0100)

theorem part16a200s1100 : Part 16 200 [true,true,false,false] :=
  @free_part 200 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1100)

theorem part16a200s100 : Part 16 200 [true,false,false] :=
  @combine 16 200 [true,false,false] (by decide) part16a200s0100 part16a200s1100

theorem part16a200s00 : Part 16 200 [false,false] :=
  @combine 16 200 [false,false] (by decide) part16a200s000 part16a200s100

theorem part16a200s0010 : Part 16 200 [false,false,true,false] :=
  @free_part 200 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0010)

theorem part16a200s1010 : Part 16 200 [true,false,true,false] :=
  @free_part 200 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1010)

theorem part16a200s010 : Part 16 200 [false,true,false] :=
  @combine 16 200 [false,true,false] (by decide) part16a200s0010 part16a200s1010

theorem part16a200s0110 : Part 16 200 [false,true,true,false] :=
  @free_part 200 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0110)

theorem part16a200s1110 : Part 16 200 [true,true,true,false] :=
  @free_part 200 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1110)

theorem part16a200s110 : Part 16 200 [true,true,false] :=
  @combine 16 200 [true,true,false] (by decide) part16a200s0110 part16a200s1110

theorem part16a200s10 : Part 16 200 [true,false] :=
  @combine 16 200 [true,false] (by decide) part16a200s010 part16a200s110

theorem part16a200s0 : Part 16 200 [false] :=
  @combine 16 200 [false] (by decide) part16a200s00 part16a200s10

theorem part16a200s0001 : Part 16 200 [false,false,false,true] :=
  @free_part 200 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0001)

theorem part16a200s1001 : Part 16 200 [true,false,false,true] :=
  @free_part 200 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1001)

theorem part16a200s001 : Part 16 200 [false,false,true] :=
  @combine 16 200 [false,false,true] (by decide) part16a200s0001 part16a200s1001

theorem part16a200s0101 : Part 16 200 [false,true,false,true] :=
  @free_part 200 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0101)

theorem part16a200s1101 : Part 16 200 [true,true,false,true] :=
  @free_part 200 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1101)

theorem part16a200s101 : Part 16 200 [true,false,true] :=
  @combine 16 200 [true,false,true] (by decide) part16a200s0101 part16a200s1101

theorem part16a200s01 : Part 16 200 [false,true] :=
  @combine 16 200 [false,true] (by decide) part16a200s001 part16a200s101

theorem part16a200s0011 : Part 16 200 [false,false,true,true] :=
  @free_part 200 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0011)

theorem part16a200s1011 : Part 16 200 [true,false,true,true] :=
  @free_part 200 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1011)

theorem part16a200s011 : Part 16 200 [false,true,true] :=
  @combine 16 200 [false,true,true] (by decide) part16a200s0011 part16a200s1011

theorem part16a200s0111 : Part 16 200 [false,true,true,true] :=
  @free_part 200 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s0111)

theorem part16a200s1111 : Part 16 200 [true,true,true,true] :=
  @free_part 200 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a200s1111)

theorem part16a200s111 : Part 16 200 [true,true,true] :=
  @combine 16 200 [true,true,true] (by decide) part16a200s0111 part16a200s1111

theorem part16a200s11 : Part 16 200 [true,true] :=
  @combine 16 200 [true,true] (by decide) part16a200s011 part16a200s111

theorem part16a200s1 : Part 16 200 [true] :=
  @combine 16 200 [true] (by decide) part16a200s01 part16a200s11

theorem part16a200s : Part 16 200 [] :=
  @combine 16 200 [] (by decide) part16a200s0 part16a200s1

theorem row16a200n1 : Block 16 200 1 :=
  by
    intro i hl hu
    rw [show i=200 by omega]
    exact finish part16a200s

theorem part16a201s0000 : Part 16 201 [false,false,false,false] :=
  @free_part 201 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0000)

theorem part16a201s1000 : Part 16 201 [true,false,false,false] :=
  @free_part 201 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1000)

theorem part16a201s000 : Part 16 201 [false,false,false] :=
  @combine 16 201 [false,false,false] (by decide) part16a201s0000 part16a201s1000

theorem part16a201s0100 : Part 16 201 [false,true,false,false] :=
  @free_part 201 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0100)

theorem part16a201s1100 : Part 16 201 [true,true,false,false] :=
  @free_part 201 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1100)

theorem part16a201s100 : Part 16 201 [true,false,false] :=
  @combine 16 201 [true,false,false] (by decide) part16a201s0100 part16a201s1100

theorem part16a201s00 : Part 16 201 [false,false] :=
  @combine 16 201 [false,false] (by decide) part16a201s000 part16a201s100

theorem part16a201s0010 : Part 16 201 [false,false,true,false] :=
  @free_part 201 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0010)

theorem part16a201s1010 : Part 16 201 [true,false,true,false] :=
  @free_part 201 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1010)

theorem part16a201s010 : Part 16 201 [false,true,false] :=
  @combine 16 201 [false,true,false] (by decide) part16a201s0010 part16a201s1010

theorem part16a201s0110 : Part 16 201 [false,true,true,false] :=
  @free_part 201 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0110)

theorem part16a201s1110 : Part 16 201 [true,true,true,false] :=
  @free_part 201 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1110)

theorem part16a201s110 : Part 16 201 [true,true,false] :=
  @combine 16 201 [true,true,false] (by decide) part16a201s0110 part16a201s1110

theorem part16a201s10 : Part 16 201 [true,false] :=
  @combine 16 201 [true,false] (by decide) part16a201s010 part16a201s110

theorem part16a201s0 : Part 16 201 [false] :=
  @combine 16 201 [false] (by decide) part16a201s00 part16a201s10

theorem part16a201s0001 : Part 16 201 [false,false,false,true] :=
  @free_part 201 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0001)

theorem part16a201s1001 : Part 16 201 [true,false,false,true] :=
  @free_part 201 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1001)

theorem part16a201s001 : Part 16 201 [false,false,true] :=
  @combine 16 201 [false,false,true] (by decide) part16a201s0001 part16a201s1001

theorem part16a201s0101 : Part 16 201 [false,true,false,true] :=
  @free_part 201 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0101)

theorem part16a201s1101 : Part 16 201 [true,true,false,true] :=
  @free_part 201 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1101)

theorem part16a201s101 : Part 16 201 [true,false,true] :=
  @combine 16 201 [true,false,true] (by decide) part16a201s0101 part16a201s1101

theorem part16a201s01 : Part 16 201 [false,true] :=
  @combine 16 201 [false,true] (by decide) part16a201s001 part16a201s101

theorem part16a201s0011 : Part 16 201 [false,false,true,true] :=
  @free_part 201 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0011)

theorem part16a201s1011 : Part 16 201 [true,false,true,true] :=
  @free_part 201 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1011)

theorem part16a201s011 : Part 16 201 [false,true,true] :=
  @combine 16 201 [false,true,true] (by decide) part16a201s0011 part16a201s1011

theorem part16a201s0111 : Part 16 201 [false,true,true,true] :=
  @free_part 201 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s0111)

theorem part16a201s1111 : Part 16 201 [true,true,true,true] :=
  @free_part 201 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a201s1111)

theorem part16a201s111 : Part 16 201 [true,true,true] :=
  @combine 16 201 [true,true,true] (by decide) part16a201s0111 part16a201s1111

theorem part16a201s11 : Part 16 201 [true,true] :=
  @combine 16 201 [true,true] (by decide) part16a201s011 part16a201s111

theorem part16a201s1 : Part 16 201 [true] :=
  @combine 16 201 [true] (by decide) part16a201s01 part16a201s11

theorem part16a201s : Part 16 201 [] :=
  @combine 16 201 [] (by decide) part16a201s0 part16a201s1

theorem row16a201n1 : Block 16 201 1 :=
  by
    intro i hl hu
    rw [show i=201 by omega]
    exact finish part16a201s

theorem row16a200n2 : Block 16 200 2 :=
  @merge 16 200 1 1 row16a200n1 row16a201n1

theorem part16a202s0000 : Part 16 202 [false,false,false,false] :=
  @free_part 202 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0000)

theorem part16a202s1000 : Part 16 202 [true,false,false,false] :=
  @free_part 202 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1000)

theorem part16a202s000 : Part 16 202 [false,false,false] :=
  @combine 16 202 [false,false,false] (by decide) part16a202s0000 part16a202s1000

theorem part16a202s0100 : Part 16 202 [false,true,false,false] :=
  @free_part 202 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0100)

theorem part16a202s1100 : Part 16 202 [true,true,false,false] :=
  @free_part 202 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1100)

theorem part16a202s100 : Part 16 202 [true,false,false] :=
  @combine 16 202 [true,false,false] (by decide) part16a202s0100 part16a202s1100

theorem part16a202s00 : Part 16 202 [false,false] :=
  @combine 16 202 [false,false] (by decide) part16a202s000 part16a202s100

theorem part16a202s0010 : Part 16 202 [false,false,true,false] :=
  @free_part 202 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0010)

theorem part16a202s1010 : Part 16 202 [true,false,true,false] :=
  @free_part 202 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1010)

theorem part16a202s010 : Part 16 202 [false,true,false] :=
  @combine 16 202 [false,true,false] (by decide) part16a202s0010 part16a202s1010

theorem part16a202s0110 : Part 16 202 [false,true,true,false] :=
  @free_part 202 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0110)

theorem part16a202s1110 : Part 16 202 [true,true,true,false] :=
  @free_part 202 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1110)

theorem part16a202s110 : Part 16 202 [true,true,false] :=
  @combine 16 202 [true,true,false] (by decide) part16a202s0110 part16a202s1110

theorem part16a202s10 : Part 16 202 [true,false] :=
  @combine 16 202 [true,false] (by decide) part16a202s010 part16a202s110

theorem part16a202s0 : Part 16 202 [false] :=
  @combine 16 202 [false] (by decide) part16a202s00 part16a202s10

theorem part16a202s0001 : Part 16 202 [false,false,false,true] :=
  @free_part 202 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0001)

theorem part16a202s1001 : Part 16 202 [true,false,false,true] :=
  @free_part 202 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1001)

theorem part16a202s001 : Part 16 202 [false,false,true] :=
  @combine 16 202 [false,false,true] (by decide) part16a202s0001 part16a202s1001

theorem part16a202s0101 : Part 16 202 [false,true,false,true] :=
  @free_part 202 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0101)

theorem part16a202s1101 : Part 16 202 [true,true,false,true] :=
  @free_part 202 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1101)

theorem part16a202s101 : Part 16 202 [true,false,true] :=
  @combine 16 202 [true,false,true] (by decide) part16a202s0101 part16a202s1101

theorem part16a202s01 : Part 16 202 [false,true] :=
  @combine 16 202 [false,true] (by decide) part16a202s001 part16a202s101

theorem part16a202s0011 : Part 16 202 [false,false,true,true] :=
  @free_part 202 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0011)

theorem part16a202s1011 : Part 16 202 [true,false,true,true] :=
  @free_part 202 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1011)

theorem part16a202s011 : Part 16 202 [false,true,true] :=
  @combine 16 202 [false,true,true] (by decide) part16a202s0011 part16a202s1011

theorem part16a202s0111 : Part 16 202 [false,true,true,true] :=
  @free_part 202 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s0111)

theorem part16a202s1111 : Part 16 202 [true,true,true,true] :=
  @free_part 202 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a202s1111)

theorem part16a202s111 : Part 16 202 [true,true,true] :=
  @combine 16 202 [true,true,true] (by decide) part16a202s0111 part16a202s1111

theorem part16a202s11 : Part 16 202 [true,true] :=
  @combine 16 202 [true,true] (by decide) part16a202s011 part16a202s111

theorem part16a202s1 : Part 16 202 [true] :=
  @combine 16 202 [true] (by decide) part16a202s01 part16a202s11

theorem part16a202s : Part 16 202 [] :=
  @combine 16 202 [] (by decide) part16a202s0 part16a202s1

theorem row16a202n1 : Block 16 202 1 :=
  by
    intro i hl hu
    rw [show i=202 by omega]
    exact finish part16a202s

theorem part16a203s0000 : Part 16 203 [false,false,false,false] :=
  @free_part 203 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0000)

theorem part16a203s1000 : Part 16 203 [true,false,false,false] :=
  @free_part 203 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1000)

theorem part16a203s000 : Part 16 203 [false,false,false] :=
  @combine 16 203 [false,false,false] (by decide) part16a203s0000 part16a203s1000

theorem part16a203s0100 : Part 16 203 [false,true,false,false] :=
  @free_part 203 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0100)

theorem part16a203s1100 : Part 16 203 [true,true,false,false] :=
  @free_part 203 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1100)

theorem part16a203s100 : Part 16 203 [true,false,false] :=
  @combine 16 203 [true,false,false] (by decide) part16a203s0100 part16a203s1100

theorem part16a203s00 : Part 16 203 [false,false] :=
  @combine 16 203 [false,false] (by decide) part16a203s000 part16a203s100

theorem part16a203s0010 : Part 16 203 [false,false,true,false] :=
  @free_part 203 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0010)

theorem part16a203s1010 : Part 16 203 [true,false,true,false] :=
  @free_part 203 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1010)

theorem part16a203s010 : Part 16 203 [false,true,false] :=
  @combine 16 203 [false,true,false] (by decide) part16a203s0010 part16a203s1010

theorem part16a203s0110 : Part 16 203 [false,true,true,false] :=
  @free_part 203 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0110)

theorem part16a203s1110 : Part 16 203 [true,true,true,false] :=
  @free_part 203 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1110)

theorem part16a203s110 : Part 16 203 [true,true,false] :=
  @combine 16 203 [true,true,false] (by decide) part16a203s0110 part16a203s1110

theorem part16a203s10 : Part 16 203 [true,false] :=
  @combine 16 203 [true,false] (by decide) part16a203s010 part16a203s110

theorem part16a203s0 : Part 16 203 [false] :=
  @combine 16 203 [false] (by decide) part16a203s00 part16a203s10

theorem part16a203s0001 : Part 16 203 [false,false,false,true] :=
  @free_part 203 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0001)

theorem part16a203s1001 : Part 16 203 [true,false,false,true] :=
  @free_part 203 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1001)

theorem part16a203s001 : Part 16 203 [false,false,true] :=
  @combine 16 203 [false,false,true] (by decide) part16a203s0001 part16a203s1001

theorem part16a203s0101 : Part 16 203 [false,true,false,true] :=
  @free_part 203 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0101)

theorem part16a203s1101 : Part 16 203 [true,true,false,true] :=
  @free_part 203 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1101)

theorem part16a203s101 : Part 16 203 [true,false,true] :=
  @combine 16 203 [true,false,true] (by decide) part16a203s0101 part16a203s1101

theorem part16a203s01 : Part 16 203 [false,true] :=
  @combine 16 203 [false,true] (by decide) part16a203s001 part16a203s101

theorem part16a203s0011 : Part 16 203 [false,false,true,true] :=
  @free_part 203 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0011)

theorem part16a203s1011 : Part 16 203 [true,false,true,true] :=
  @free_part 203 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1011)

theorem part16a203s011 : Part 16 203 [false,true,true] :=
  @combine 16 203 [false,true,true] (by decide) part16a203s0011 part16a203s1011

theorem part16a203s0111 : Part 16 203 [false,true,true,true] :=
  @free_part 203 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s0111)

theorem part16a203s1111 : Part 16 203 [true,true,true,true] :=
  @free_part 203 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a203s1111)

theorem part16a203s111 : Part 16 203 [true,true,true] :=
  @combine 16 203 [true,true,true] (by decide) part16a203s0111 part16a203s1111

theorem part16a203s11 : Part 16 203 [true,true] :=
  @combine 16 203 [true,true] (by decide) part16a203s011 part16a203s111

theorem part16a203s1 : Part 16 203 [true] :=
  @combine 16 203 [true] (by decide) part16a203s01 part16a203s11

theorem part16a203s : Part 16 203 [] :=
  @combine 16 203 [] (by decide) part16a203s0 part16a203s1

theorem row16a203n1 : Block 16 203 1 :=
  by
    intro i hl hu
    rw [show i=203 by omega]
    exact finish part16a203s

theorem part16a204s0000 : Part 16 204 [false,false,false,false] :=
  @free_part 204 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0000)

theorem part16a204s1000 : Part 16 204 [true,false,false,false] :=
  @free_part 204 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1000)

theorem part16a204s000 : Part 16 204 [false,false,false] :=
  @combine 16 204 [false,false,false] (by decide) part16a204s0000 part16a204s1000

theorem part16a204s0100 : Part 16 204 [false,true,false,false] :=
  @free_part 204 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0100)

theorem part16a204s1100 : Part 16 204 [true,true,false,false] :=
  @free_part 204 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1100)

theorem part16a204s100 : Part 16 204 [true,false,false] :=
  @combine 16 204 [true,false,false] (by decide) part16a204s0100 part16a204s1100

theorem part16a204s00 : Part 16 204 [false,false] :=
  @combine 16 204 [false,false] (by decide) part16a204s000 part16a204s100

theorem part16a204s0010 : Part 16 204 [false,false,true,false] :=
  @free_part 204 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0010)

theorem part16a204s1010 : Part 16 204 [true,false,true,false] :=
  @free_part 204 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1010)

theorem part16a204s010 : Part 16 204 [false,true,false] :=
  @combine 16 204 [false,true,false] (by decide) part16a204s0010 part16a204s1010

theorem part16a204s0110 : Part 16 204 [false,true,true,false] :=
  @free_part 204 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0110)

theorem part16a204s1110 : Part 16 204 [true,true,true,false] :=
  @free_part 204 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1110)

theorem part16a204s110 : Part 16 204 [true,true,false] :=
  @combine 16 204 [true,true,false] (by decide) part16a204s0110 part16a204s1110

theorem part16a204s10 : Part 16 204 [true,false] :=
  @combine 16 204 [true,false] (by decide) part16a204s010 part16a204s110

theorem part16a204s0 : Part 16 204 [false] :=
  @combine 16 204 [false] (by decide) part16a204s00 part16a204s10

theorem part16a204s0001 : Part 16 204 [false,false,false,true] :=
  @free_part 204 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0001)

theorem part16a204s1001 : Part 16 204 [true,false,false,true] :=
  @free_part 204 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1001)

theorem part16a204s001 : Part 16 204 [false,false,true] :=
  @combine 16 204 [false,false,true] (by decide) part16a204s0001 part16a204s1001

theorem part16a204s0101 : Part 16 204 [false,true,false,true] :=
  @free_part 204 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0101)

theorem part16a204s1101 : Part 16 204 [true,true,false,true] :=
  @free_part 204 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1101)

theorem part16a204s101 : Part 16 204 [true,false,true] :=
  @combine 16 204 [true,false,true] (by decide) part16a204s0101 part16a204s1101

theorem part16a204s01 : Part 16 204 [false,true] :=
  @combine 16 204 [false,true] (by decide) part16a204s001 part16a204s101

theorem part16a204s0011 : Part 16 204 [false,false,true,true] :=
  @free_part 204 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0011)

theorem part16a204s1011 : Part 16 204 [true,false,true,true] :=
  @free_part 204 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1011)

theorem part16a204s011 : Part 16 204 [false,true,true] :=
  @combine 16 204 [false,true,true] (by decide) part16a204s0011 part16a204s1011

theorem part16a204s0111 : Part 16 204 [false,true,true,true] :=
  @free_part 204 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s0111)

theorem part16a204s1111 : Part 16 204 [true,true,true,true] :=
  @free_part 204 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a204s1111)

theorem part16a204s111 : Part 16 204 [true,true,true] :=
  @combine 16 204 [true,true,true] (by decide) part16a204s0111 part16a204s1111

theorem part16a204s11 : Part 16 204 [true,true] :=
  @combine 16 204 [true,true] (by decide) part16a204s011 part16a204s111

theorem part16a204s1 : Part 16 204 [true] :=
  @combine 16 204 [true] (by decide) part16a204s01 part16a204s11

theorem part16a204s : Part 16 204 [] :=
  @combine 16 204 [] (by decide) part16a204s0 part16a204s1

theorem row16a204n1 : Block 16 204 1 :=
  by
    intro i hl hu
    rw [show i=204 by omega]
    exact finish part16a204s

theorem row16a203n2 : Block 16 203 2 :=
  @merge 16 203 1 1 row16a203n1 row16a204n1

theorem row16a202n3 : Block 16 202 3 :=
  @merge 16 202 1 2 row16a202n1 row16a203n2

theorem row16a200n5 : Block 16 200 5 :=
  @merge 16 200 2 3 row16a200n2 row16a202n3

theorem row16a196n9 : Block 16 196 9 :=
  @merge 16 196 4 5 row16a196n4 row16a200n5

theorem part16a205s0000 : Part 16 205 [false,false,false,false] :=
  @free_part 205 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0000)

theorem part16a205s1000 : Part 16 205 [true,false,false,false] :=
  @free_part 205 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1000)

theorem part16a205s000 : Part 16 205 [false,false,false] :=
  @combine 16 205 [false,false,false] (by decide) part16a205s0000 part16a205s1000

theorem part16a205s0100 : Part 16 205 [false,true,false,false] :=
  @free_part 205 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0100)

theorem part16a205s1100 : Part 16 205 [true,true,false,false] :=
  @free_part 205 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1100)

theorem part16a205s100 : Part 16 205 [true,false,false] :=
  @combine 16 205 [true,false,false] (by decide) part16a205s0100 part16a205s1100

theorem part16a205s00 : Part 16 205 [false,false] :=
  @combine 16 205 [false,false] (by decide) part16a205s000 part16a205s100

theorem part16a205s0010 : Part 16 205 [false,false,true,false] :=
  @free_part 205 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0010)

theorem part16a205s1010 : Part 16 205 [true,false,true,false] :=
  @free_part 205 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1010)

theorem part16a205s010 : Part 16 205 [false,true,false] :=
  @combine 16 205 [false,true,false] (by decide) part16a205s0010 part16a205s1010

theorem part16a205s0110 : Part 16 205 [false,true,true,false] :=
  @free_part 205 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0110)

theorem part16a205s1110 : Part 16 205 [true,true,true,false] :=
  @free_part 205 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1110)

theorem part16a205s110 : Part 16 205 [true,true,false] :=
  @combine 16 205 [true,true,false] (by decide) part16a205s0110 part16a205s1110

theorem part16a205s10 : Part 16 205 [true,false] :=
  @combine 16 205 [true,false] (by decide) part16a205s010 part16a205s110

theorem part16a205s0 : Part 16 205 [false] :=
  @combine 16 205 [false] (by decide) part16a205s00 part16a205s10

theorem part16a205s0001 : Part 16 205 [false,false,false,true] :=
  @free_part 205 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0001)

theorem part16a205s1001 : Part 16 205 [true,false,false,true] :=
  @free_part 205 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1001)

theorem part16a205s001 : Part 16 205 [false,false,true] :=
  @combine 16 205 [false,false,true] (by decide) part16a205s0001 part16a205s1001

theorem part16a205s0101 : Part 16 205 [false,true,false,true] :=
  @free_part 205 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0101)

theorem part16a205s1101 : Part 16 205 [true,true,false,true] :=
  @free_part 205 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1101)

theorem part16a205s101 : Part 16 205 [true,false,true] :=
  @combine 16 205 [true,false,true] (by decide) part16a205s0101 part16a205s1101

theorem part16a205s01 : Part 16 205 [false,true] :=
  @combine 16 205 [false,true] (by decide) part16a205s001 part16a205s101

theorem part16a205s0011 : Part 16 205 [false,false,true,true] :=
  @free_part 205 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0011)

theorem part16a205s1011 : Part 16 205 [true,false,true,true] :=
  @free_part 205 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1011)

theorem part16a205s011 : Part 16 205 [false,true,true] :=
  @combine 16 205 [false,true,true] (by decide) part16a205s0011 part16a205s1011

theorem part16a205s0111 : Part 16 205 [false,true,true,true] :=
  @free_part 205 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s0111)

theorem part16a205s1111 : Part 16 205 [true,true,true,true] :=
  @free_part 205 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a205s1111)

theorem part16a205s111 : Part 16 205 [true,true,true] :=
  @combine 16 205 [true,true,true] (by decide) part16a205s0111 part16a205s1111

theorem part16a205s11 : Part 16 205 [true,true] :=
  @combine 16 205 [true,true] (by decide) part16a205s011 part16a205s111

theorem part16a205s1 : Part 16 205 [true] :=
  @combine 16 205 [true] (by decide) part16a205s01 part16a205s11

theorem part16a205s : Part 16 205 [] :=
  @combine 16 205 [] (by decide) part16a205s0 part16a205s1

theorem row16a205n1 : Block 16 205 1 :=
  by
    intro i hl hu
    rw [show i=205 by omega]
    exact finish part16a205s

theorem part16a206s0000 : Part 16 206 [false,false,false,false] :=
  @free_part 206 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0000)

theorem part16a206s1000 : Part 16 206 [true,false,false,false] :=
  @free_part 206 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1000)

theorem part16a206s000 : Part 16 206 [false,false,false] :=
  @combine 16 206 [false,false,false] (by decide) part16a206s0000 part16a206s1000

theorem part16a206s0100 : Part 16 206 [false,true,false,false] :=
  @free_part 206 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0100)

theorem part16a206s1100 : Part 16 206 [true,true,false,false] :=
  @free_part 206 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1100)

theorem part16a206s100 : Part 16 206 [true,false,false] :=
  @combine 16 206 [true,false,false] (by decide) part16a206s0100 part16a206s1100

theorem part16a206s00 : Part 16 206 [false,false] :=
  @combine 16 206 [false,false] (by decide) part16a206s000 part16a206s100

theorem part16a206s0010 : Part 16 206 [false,false,true,false] :=
  @free_part 206 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0010)

theorem part16a206s1010 : Part 16 206 [true,false,true,false] :=
  @free_part 206 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1010)

theorem part16a206s010 : Part 16 206 [false,true,false] :=
  @combine 16 206 [false,true,false] (by decide) part16a206s0010 part16a206s1010

theorem part16a206s0110 : Part 16 206 [false,true,true,false] :=
  @free_part 206 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0110)

theorem part16a206s1110 : Part 16 206 [true,true,true,false] :=
  @free_part 206 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1110)

theorem part16a206s110 : Part 16 206 [true,true,false] :=
  @combine 16 206 [true,true,false] (by decide) part16a206s0110 part16a206s1110

theorem part16a206s10 : Part 16 206 [true,false] :=
  @combine 16 206 [true,false] (by decide) part16a206s010 part16a206s110

theorem part16a206s0 : Part 16 206 [false] :=
  @combine 16 206 [false] (by decide) part16a206s00 part16a206s10

theorem part16a206s0001 : Part 16 206 [false,false,false,true] :=
  @free_part 206 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0001)

theorem part16a206s1001 : Part 16 206 [true,false,false,true] :=
  @free_part 206 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1001)

theorem part16a206s001 : Part 16 206 [false,false,true] :=
  @combine 16 206 [false,false,true] (by decide) part16a206s0001 part16a206s1001

theorem part16a206s0101 : Part 16 206 [false,true,false,true] :=
  @free_part 206 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0101)

theorem part16a206s1101 : Part 16 206 [true,true,false,true] :=
  @free_part 206 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1101)

theorem part16a206s101 : Part 16 206 [true,false,true] :=
  @combine 16 206 [true,false,true] (by decide) part16a206s0101 part16a206s1101

theorem part16a206s01 : Part 16 206 [false,true] :=
  @combine 16 206 [false,true] (by decide) part16a206s001 part16a206s101

theorem part16a206s0011 : Part 16 206 [false,false,true,true] :=
  @free_part 206 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0011)

theorem part16a206s1011 : Part 16 206 [true,false,true,true] :=
  @free_part 206 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1011)

theorem part16a206s011 : Part 16 206 [false,true,true] :=
  @combine 16 206 [false,true,true] (by decide) part16a206s0011 part16a206s1011

theorem part16a206s0111 : Part 16 206 [false,true,true,true] :=
  @free_part 206 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s0111)

theorem part16a206s1111 : Part 16 206 [true,true,true,true] :=
  @free_part 206 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a206s1111)

theorem part16a206s111 : Part 16 206 [true,true,true] :=
  @combine 16 206 [true,true,true] (by decide) part16a206s0111 part16a206s1111

theorem part16a206s11 : Part 16 206 [true,true] :=
  @combine 16 206 [true,true] (by decide) part16a206s011 part16a206s111

theorem part16a206s1 : Part 16 206 [true] :=
  @combine 16 206 [true] (by decide) part16a206s01 part16a206s11

theorem part16a206s : Part 16 206 [] :=
  @combine 16 206 [] (by decide) part16a206s0 part16a206s1

theorem row16a206n1 : Block 16 206 1 :=
  by
    intro i hl hu
    rw [show i=206 by omega]
    exact finish part16a206s

theorem row16a205n2 : Block 16 205 2 :=
  @merge 16 205 1 1 row16a205n1 row16a206n1

theorem part16a207s0000 : Part 16 207 [false,false,false,false] :=
  @free_part 207 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0000)

theorem part16a207s1000 : Part 16 207 [true,false,false,false] :=
  @free_part 207 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1000)

theorem part16a207s000 : Part 16 207 [false,false,false] :=
  @combine 16 207 [false,false,false] (by decide) part16a207s0000 part16a207s1000

theorem part16a207s0100 : Part 16 207 [false,true,false,false] :=
  @free_part 207 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0100)

theorem part16a207s1100 : Part 16 207 [true,true,false,false] :=
  @free_part 207 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1100)

theorem part16a207s100 : Part 16 207 [true,false,false] :=
  @combine 16 207 [true,false,false] (by decide) part16a207s0100 part16a207s1100

theorem part16a207s00 : Part 16 207 [false,false] :=
  @combine 16 207 [false,false] (by decide) part16a207s000 part16a207s100

theorem part16a207s0010 : Part 16 207 [false,false,true,false] :=
  @free_part 207 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0010)

theorem part16a207s1010 : Part 16 207 [true,false,true,false] :=
  @free_part 207 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1010)

theorem part16a207s010 : Part 16 207 [false,true,false] :=
  @combine 16 207 [false,true,false] (by decide) part16a207s0010 part16a207s1010

theorem part16a207s0110 : Part 16 207 [false,true,true,false] :=
  @free_part 207 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0110)

theorem part16a207s1110 : Part 16 207 [true,true,true,false] :=
  @free_part 207 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1110)

theorem part16a207s110 : Part 16 207 [true,true,false] :=
  @combine 16 207 [true,true,false] (by decide) part16a207s0110 part16a207s1110

theorem part16a207s10 : Part 16 207 [true,false] :=
  @combine 16 207 [true,false] (by decide) part16a207s010 part16a207s110

theorem part16a207s0 : Part 16 207 [false] :=
  @combine 16 207 [false] (by decide) part16a207s00 part16a207s10

theorem part16a207s0001 : Part 16 207 [false,false,false,true] :=
  @free_part 207 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0001)

theorem part16a207s1001 : Part 16 207 [true,false,false,true] :=
  @free_part 207 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1001)

theorem part16a207s001 : Part 16 207 [false,false,true] :=
  @combine 16 207 [false,false,true] (by decide) part16a207s0001 part16a207s1001

theorem part16a207s0101 : Part 16 207 [false,true,false,true] :=
  @free_part 207 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0101)

theorem part16a207s1101 : Part 16 207 [true,true,false,true] :=
  @free_part 207 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1101)

theorem part16a207s101 : Part 16 207 [true,false,true] :=
  @combine 16 207 [true,false,true] (by decide) part16a207s0101 part16a207s1101

theorem part16a207s01 : Part 16 207 [false,true] :=
  @combine 16 207 [false,true] (by decide) part16a207s001 part16a207s101

theorem part16a207s0011 : Part 16 207 [false,false,true,true] :=
  @free_part 207 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0011)

theorem part16a207s1011 : Part 16 207 [true,false,true,true] :=
  @free_part 207 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1011)

theorem part16a207s011 : Part 16 207 [false,true,true] :=
  @combine 16 207 [false,true,true] (by decide) part16a207s0011 part16a207s1011

theorem part16a207s0111 : Part 16 207 [false,true,true,true] :=
  @free_part 207 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s0111)

theorem part16a207s1111 : Part 16 207 [true,true,true,true] :=
  @free_part 207 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a207s1111)

theorem part16a207s111 : Part 16 207 [true,true,true] :=
  @combine 16 207 [true,true,true] (by decide) part16a207s0111 part16a207s1111

theorem part16a207s11 : Part 16 207 [true,true] :=
  @combine 16 207 [true,true] (by decide) part16a207s011 part16a207s111

theorem part16a207s1 : Part 16 207 [true] :=
  @combine 16 207 [true] (by decide) part16a207s01 part16a207s11

theorem part16a207s : Part 16 207 [] :=
  @combine 16 207 [] (by decide) part16a207s0 part16a207s1

theorem row16a207n1 : Block 16 207 1 :=
  by
    intro i hl hu
    rw [show i=207 by omega]
    exact finish part16a207s

theorem part16a208s0000 : Part 16 208 [false,false,false,false] :=
  @free_part 208 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0000)

theorem part16a208s1000 : Part 16 208 [true,false,false,false] :=
  @free_part 208 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1000)

theorem part16a208s000 : Part 16 208 [false,false,false] :=
  @combine 16 208 [false,false,false] (by decide) part16a208s0000 part16a208s1000

theorem part16a208s0100 : Part 16 208 [false,true,false,false] :=
  @free_part 208 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0100)

theorem part16a208s1100 : Part 16 208 [true,true,false,false] :=
  @free_part 208 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1100)

theorem part16a208s100 : Part 16 208 [true,false,false] :=
  @combine 16 208 [true,false,false] (by decide) part16a208s0100 part16a208s1100

theorem part16a208s00 : Part 16 208 [false,false] :=
  @combine 16 208 [false,false] (by decide) part16a208s000 part16a208s100

theorem part16a208s0010 : Part 16 208 [false,false,true,false] :=
  @free_part 208 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0010)

theorem part16a208s1010 : Part 16 208 [true,false,true,false] :=
  @free_part 208 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1010)

theorem part16a208s010 : Part 16 208 [false,true,false] :=
  @combine 16 208 [false,true,false] (by decide) part16a208s0010 part16a208s1010

theorem part16a208s0110 : Part 16 208 [false,true,true,false] :=
  @free_part 208 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0110)

theorem part16a208s1110 : Part 16 208 [true,true,true,false] :=
  @free_part 208 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1110)

theorem part16a208s110 : Part 16 208 [true,true,false] :=
  @combine 16 208 [true,true,false] (by decide) part16a208s0110 part16a208s1110

theorem part16a208s10 : Part 16 208 [true,false] :=
  @combine 16 208 [true,false] (by decide) part16a208s010 part16a208s110

theorem part16a208s0 : Part 16 208 [false] :=
  @combine 16 208 [false] (by decide) part16a208s00 part16a208s10

theorem part16a208s0001 : Part 16 208 [false,false,false,true] :=
  @free_part 208 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0001)

theorem part16a208s1001 : Part 16 208 [true,false,false,true] :=
  @free_part 208 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1001)

theorem part16a208s001 : Part 16 208 [false,false,true] :=
  @combine 16 208 [false,false,true] (by decide) part16a208s0001 part16a208s1001

theorem part16a208s0101 : Part 16 208 [false,true,false,true] :=
  @free_part 208 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0101)

theorem part16a208s1101 : Part 16 208 [true,true,false,true] :=
  @free_part 208 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1101)

theorem part16a208s101 : Part 16 208 [true,false,true] :=
  @combine 16 208 [true,false,true] (by decide) part16a208s0101 part16a208s1101

theorem part16a208s01 : Part 16 208 [false,true] :=
  @combine 16 208 [false,true] (by decide) part16a208s001 part16a208s101

theorem part16a208s0011 : Part 16 208 [false,false,true,true] :=
  @free_part 208 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0011)

theorem part16a208s1011 : Part 16 208 [true,false,true,true] :=
  @free_part 208 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1011)

theorem part16a208s011 : Part 16 208 [false,true,true] :=
  @combine 16 208 [false,true,true] (by decide) part16a208s0011 part16a208s1011

theorem part16a208s0111 : Part 16 208 [false,true,true,true] :=
  @free_part 208 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s0111)

theorem part16a208s1111 : Part 16 208 [true,true,true,true] :=
  @free_part 208 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a208s1111)

theorem part16a208s111 : Part 16 208 [true,true,true] :=
  @combine 16 208 [true,true,true] (by decide) part16a208s0111 part16a208s1111

theorem part16a208s11 : Part 16 208 [true,true] :=
  @combine 16 208 [true,true] (by decide) part16a208s011 part16a208s111

theorem part16a208s1 : Part 16 208 [true] :=
  @combine 16 208 [true] (by decide) part16a208s01 part16a208s11

theorem part16a208s : Part 16 208 [] :=
  @combine 16 208 [] (by decide) part16a208s0 part16a208s1

theorem row16a208n1 : Block 16 208 1 :=
  by
    intro i hl hu
    rw [show i=208 by omega]
    exact finish part16a208s

theorem row16a207n2 : Block 16 207 2 :=
  @merge 16 207 1 1 row16a207n1 row16a208n1

theorem row16a205n4 : Block 16 205 4 :=
  @merge 16 205 2 2 row16a205n2 row16a207n2

theorem part16a209s0000 : Part 16 209 [false,false,false,false] :=
  @free_part 209 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0000)

theorem part16a209s1000 : Part 16 209 [true,false,false,false] :=
  @free_part 209 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1000)

theorem part16a209s000 : Part 16 209 [false,false,false] :=
  @combine 16 209 [false,false,false] (by decide) part16a209s0000 part16a209s1000

theorem part16a209s0100 : Part 16 209 [false,true,false,false] :=
  @free_part 209 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0100)

theorem part16a209s1100 : Part 16 209 [true,true,false,false] :=
  @free_part 209 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1100)

theorem part16a209s100 : Part 16 209 [true,false,false] :=
  @combine 16 209 [true,false,false] (by decide) part16a209s0100 part16a209s1100

theorem part16a209s00 : Part 16 209 [false,false] :=
  @combine 16 209 [false,false] (by decide) part16a209s000 part16a209s100

theorem part16a209s0010 : Part 16 209 [false,false,true,false] :=
  @free_part 209 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0010)

theorem part16a209s1010 : Part 16 209 [true,false,true,false] :=
  @free_part 209 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1010)

theorem part16a209s010 : Part 16 209 [false,true,false] :=
  @combine 16 209 [false,true,false] (by decide) part16a209s0010 part16a209s1010

theorem part16a209s0110 : Part 16 209 [false,true,true,false] :=
  @free_part 209 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0110)

theorem part16a209s1110 : Part 16 209 [true,true,true,false] :=
  @free_part 209 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1110)

theorem part16a209s110 : Part 16 209 [true,true,false] :=
  @combine 16 209 [true,true,false] (by decide) part16a209s0110 part16a209s1110

theorem part16a209s10 : Part 16 209 [true,false] :=
  @combine 16 209 [true,false] (by decide) part16a209s010 part16a209s110

theorem part16a209s0 : Part 16 209 [false] :=
  @combine 16 209 [false] (by decide) part16a209s00 part16a209s10

theorem part16a209s0001 : Part 16 209 [false,false,false,true] :=
  @free_part 209 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0001)

theorem part16a209s1001 : Part 16 209 [true,false,false,true] :=
  @free_part 209 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1001)

theorem part16a209s001 : Part 16 209 [false,false,true] :=
  @combine 16 209 [false,false,true] (by decide) part16a209s0001 part16a209s1001

theorem part16a209s0101 : Part 16 209 [false,true,false,true] :=
  @free_part 209 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0101)

theorem part16a209s1101 : Part 16 209 [true,true,false,true] :=
  @free_part 209 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1101)

theorem part16a209s101 : Part 16 209 [true,false,true] :=
  @combine 16 209 [true,false,true] (by decide) part16a209s0101 part16a209s1101

theorem part16a209s01 : Part 16 209 [false,true] :=
  @combine 16 209 [false,true] (by decide) part16a209s001 part16a209s101

theorem part16a209s0011 : Part 16 209 [false,false,true,true] :=
  @free_part 209 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0011)

theorem part16a209s1011 : Part 16 209 [true,false,true,true] :=
  @free_part 209 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1011)

theorem part16a209s011 : Part 16 209 [false,true,true] :=
  @combine 16 209 [false,true,true] (by decide) part16a209s0011 part16a209s1011

theorem part16a209s0111 : Part 16 209 [false,true,true,true] :=
  @free_part 209 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s0111)

theorem part16a209s1111 : Part 16 209 [true,true,true,true] :=
  @free_part 209 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a209s1111)

theorem part16a209s111 : Part 16 209 [true,true,true] :=
  @combine 16 209 [true,true,true] (by decide) part16a209s0111 part16a209s1111

theorem part16a209s11 : Part 16 209 [true,true] :=
  @combine 16 209 [true,true] (by decide) part16a209s011 part16a209s111

theorem part16a209s1 : Part 16 209 [true] :=
  @combine 16 209 [true] (by decide) part16a209s01 part16a209s11

theorem part16a209s : Part 16 209 [] :=
  @combine 16 209 [] (by decide) part16a209s0 part16a209s1

theorem row16a209n1 : Block 16 209 1 :=
  by
    intro i hl hu
    rw [show i=209 by omega]
    exact finish part16a209s

theorem part16a210s0000 : Part 16 210 [false,false,false,false] :=
  @free_part 210 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0000)

theorem part16a210s1000 : Part 16 210 [true,false,false,false] :=
  @free_part 210 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1000)

theorem part16a210s000 : Part 16 210 [false,false,false] :=
  @combine 16 210 [false,false,false] (by decide) part16a210s0000 part16a210s1000

theorem part16a210s0100 : Part 16 210 [false,true,false,false] :=
  @free_part 210 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0100)

theorem part16a210s1100 : Part 16 210 [true,true,false,false] :=
  @free_part 210 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1100)

theorem part16a210s100 : Part 16 210 [true,false,false] :=
  @combine 16 210 [true,false,false] (by decide) part16a210s0100 part16a210s1100

theorem part16a210s00 : Part 16 210 [false,false] :=
  @combine 16 210 [false,false] (by decide) part16a210s000 part16a210s100

theorem part16a210s0010 : Part 16 210 [false,false,true,false] :=
  @free_part 210 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0010)

theorem part16a210s1010 : Part 16 210 [true,false,true,false] :=
  @free_part 210 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1010)

theorem part16a210s010 : Part 16 210 [false,true,false] :=
  @combine 16 210 [false,true,false] (by decide) part16a210s0010 part16a210s1010

theorem part16a210s0110 : Part 16 210 [false,true,true,false] :=
  @free_part 210 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0110)

theorem part16a210s1110 : Part 16 210 [true,true,true,false] :=
  @free_part 210 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1110)

theorem part16a210s110 : Part 16 210 [true,true,false] :=
  @combine 16 210 [true,true,false] (by decide) part16a210s0110 part16a210s1110

theorem part16a210s10 : Part 16 210 [true,false] :=
  @combine 16 210 [true,false] (by decide) part16a210s010 part16a210s110

theorem part16a210s0 : Part 16 210 [false] :=
  @combine 16 210 [false] (by decide) part16a210s00 part16a210s10

theorem part16a210s0001 : Part 16 210 [false,false,false,true] :=
  @free_part 210 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0001)

theorem part16a210s1001 : Part 16 210 [true,false,false,true] :=
  @free_part 210 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1001)

theorem part16a210s001 : Part 16 210 [false,false,true] :=
  @combine 16 210 [false,false,true] (by decide) part16a210s0001 part16a210s1001

theorem part16a210s0101 : Part 16 210 [false,true,false,true] :=
  @free_part 210 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0101)

theorem part16a210s1101 : Part 16 210 [true,true,false,true] :=
  @free_part 210 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1101)

theorem part16a210s101 : Part 16 210 [true,false,true] :=
  @combine 16 210 [true,false,true] (by decide) part16a210s0101 part16a210s1101

theorem part16a210s01 : Part 16 210 [false,true] :=
  @combine 16 210 [false,true] (by decide) part16a210s001 part16a210s101

theorem part16a210s0011 : Part 16 210 [false,false,true,true] :=
  @free_part 210 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0011)

theorem part16a210s1011 : Part 16 210 [true,false,true,true] :=
  @free_part 210 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1011)

theorem part16a210s011 : Part 16 210 [false,true,true] :=
  @combine 16 210 [false,true,true] (by decide) part16a210s0011 part16a210s1011

theorem part16a210s0111 : Part 16 210 [false,true,true,true] :=
  @free_part 210 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s0111)

theorem part16a210s1111 : Part 16 210 [true,true,true,true] :=
  @free_part 210 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a210s1111)

theorem part16a210s111 : Part 16 210 [true,true,true] :=
  @combine 16 210 [true,true,true] (by decide) part16a210s0111 part16a210s1111

theorem part16a210s11 : Part 16 210 [true,true] :=
  @combine 16 210 [true,true] (by decide) part16a210s011 part16a210s111

theorem part16a210s1 : Part 16 210 [true] :=
  @combine 16 210 [true] (by decide) part16a210s01 part16a210s11

theorem part16a210s : Part 16 210 [] :=
  @combine 16 210 [] (by decide) part16a210s0 part16a210s1

theorem row16a210n1 : Block 16 210 1 :=
  by
    intro i hl hu
    rw [show i=210 by omega]
    exact finish part16a210s

theorem row16a209n2 : Block 16 209 2 :=
  @merge 16 209 1 1 row16a209n1 row16a210n1

theorem part16a211s0000 : Part 16 211 [false,false,false,false] :=
  @free_part 211 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0000)

theorem part16a211s1000 : Part 16 211 [true,false,false,false] :=
  @free_part 211 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1000)

theorem part16a211s000 : Part 16 211 [false,false,false] :=
  @combine 16 211 [false,false,false] (by decide) part16a211s0000 part16a211s1000

theorem part16a211s0100 : Part 16 211 [false,true,false,false] :=
  @free_part 211 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0100)

theorem part16a211s1100 : Part 16 211 [true,true,false,false] :=
  @free_part 211 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1100)

theorem part16a211s100 : Part 16 211 [true,false,false] :=
  @combine 16 211 [true,false,false] (by decide) part16a211s0100 part16a211s1100

theorem part16a211s00 : Part 16 211 [false,false] :=
  @combine 16 211 [false,false] (by decide) part16a211s000 part16a211s100

theorem part16a211s0010 : Part 16 211 [false,false,true,false] :=
  @free_part 211 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0010)

theorem part16a211s1010 : Part 16 211 [true,false,true,false] :=
  @free_part 211 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1010)

theorem part16a211s010 : Part 16 211 [false,true,false] :=
  @combine 16 211 [false,true,false] (by decide) part16a211s0010 part16a211s1010

theorem part16a211s0110 : Part 16 211 [false,true,true,false] :=
  @free_part 211 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0110)

theorem part16a211s1110 : Part 16 211 [true,true,true,false] :=
  @free_part 211 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1110)

theorem part16a211s110 : Part 16 211 [true,true,false] :=
  @combine 16 211 [true,true,false] (by decide) part16a211s0110 part16a211s1110

theorem part16a211s10 : Part 16 211 [true,false] :=
  @combine 16 211 [true,false] (by decide) part16a211s010 part16a211s110

theorem part16a211s0 : Part 16 211 [false] :=
  @combine 16 211 [false] (by decide) part16a211s00 part16a211s10

theorem part16a211s0001 : Part 16 211 [false,false,false,true] :=
  @free_part 211 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0001)

theorem part16a211s1001 : Part 16 211 [true,false,false,true] :=
  @free_part 211 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1001)

theorem part16a211s001 : Part 16 211 [false,false,true] :=
  @combine 16 211 [false,false,true] (by decide) part16a211s0001 part16a211s1001

theorem part16a211s0101 : Part 16 211 [false,true,false,true] :=
  @free_part 211 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0101)

theorem part16a211s1101 : Part 16 211 [true,true,false,true] :=
  @free_part 211 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1101)

theorem part16a211s101 : Part 16 211 [true,false,true] :=
  @combine 16 211 [true,false,true] (by decide) part16a211s0101 part16a211s1101

theorem part16a211s01 : Part 16 211 [false,true] :=
  @combine 16 211 [false,true] (by decide) part16a211s001 part16a211s101

theorem part16a211s0011 : Part 16 211 [false,false,true,true] :=
  @free_part 211 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0011)

theorem part16a211s1011 : Part 16 211 [true,false,true,true] :=
  @free_part 211 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1011)

theorem part16a211s011 : Part 16 211 [false,true,true] :=
  @combine 16 211 [false,true,true] (by decide) part16a211s0011 part16a211s1011

theorem part16a211s0111 : Part 16 211 [false,true,true,true] :=
  @free_part 211 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s0111)

theorem part16a211s1111 : Part 16 211 [true,true,true,true] :=
  @free_part 211 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a211s1111)

theorem part16a211s111 : Part 16 211 [true,true,true] :=
  @combine 16 211 [true,true,true] (by decide) part16a211s0111 part16a211s1111

theorem part16a211s11 : Part 16 211 [true,true] :=
  @combine 16 211 [true,true] (by decide) part16a211s011 part16a211s111

theorem part16a211s1 : Part 16 211 [true] :=
  @combine 16 211 [true] (by decide) part16a211s01 part16a211s11

theorem part16a211s : Part 16 211 [] :=
  @combine 16 211 [] (by decide) part16a211s0 part16a211s1

theorem row16a211n1 : Block 16 211 1 :=
  by
    intro i hl hu
    rw [show i=211 by omega]
    exact finish part16a211s

theorem part16a212s0000 : Part 16 212 [false,false,false,false] :=
  @free_part 212 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0000)

theorem part16a212s1000 : Part 16 212 [true,false,false,false] :=
  @free_part 212 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1000)

theorem part16a212s000 : Part 16 212 [false,false,false] :=
  @combine 16 212 [false,false,false] (by decide) part16a212s0000 part16a212s1000

theorem part16a212s0100 : Part 16 212 [false,true,false,false] :=
  @free_part 212 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0100)

theorem part16a212s1100 : Part 16 212 [true,true,false,false] :=
  @free_part 212 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1100)

theorem part16a212s100 : Part 16 212 [true,false,false] :=
  @combine 16 212 [true,false,false] (by decide) part16a212s0100 part16a212s1100

theorem part16a212s00 : Part 16 212 [false,false] :=
  @combine 16 212 [false,false] (by decide) part16a212s000 part16a212s100

theorem part16a212s0010 : Part 16 212 [false,false,true,false] :=
  @free_part 212 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0010)

theorem part16a212s1010 : Part 16 212 [true,false,true,false] :=
  @free_part 212 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1010)

theorem part16a212s010 : Part 16 212 [false,true,false] :=
  @combine 16 212 [false,true,false] (by decide) part16a212s0010 part16a212s1010

theorem part16a212s0110 : Part 16 212 [false,true,true,false] :=
  @free_part 212 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0110)

theorem part16a212s1110 : Part 16 212 [true,true,true,false] :=
  @free_part 212 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1110)

theorem part16a212s110 : Part 16 212 [true,true,false] :=
  @combine 16 212 [true,true,false] (by decide) part16a212s0110 part16a212s1110

theorem part16a212s10 : Part 16 212 [true,false] :=
  @combine 16 212 [true,false] (by decide) part16a212s010 part16a212s110

theorem part16a212s0 : Part 16 212 [false] :=
  @combine 16 212 [false] (by decide) part16a212s00 part16a212s10

theorem part16a212s0001 : Part 16 212 [false,false,false,true] :=
  @free_part 212 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0001)

theorem part16a212s1001 : Part 16 212 [true,false,false,true] :=
  @free_part 212 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1001)

theorem part16a212s001 : Part 16 212 [false,false,true] :=
  @combine 16 212 [false,false,true] (by decide) part16a212s0001 part16a212s1001

theorem part16a212s0101 : Part 16 212 [false,true,false,true] :=
  @free_part 212 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0101)

theorem part16a212s1101 : Part 16 212 [true,true,false,true] :=
  @free_part 212 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1101)

theorem part16a212s101 : Part 16 212 [true,false,true] :=
  @combine 16 212 [true,false,true] (by decide) part16a212s0101 part16a212s1101

theorem part16a212s01 : Part 16 212 [false,true] :=
  @combine 16 212 [false,true] (by decide) part16a212s001 part16a212s101

theorem part16a212s0011 : Part 16 212 [false,false,true,true] :=
  @free_part 212 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0011)

theorem part16a212s1011 : Part 16 212 [true,false,true,true] :=
  @free_part 212 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1011)

theorem part16a212s011 : Part 16 212 [false,true,true] :=
  @combine 16 212 [false,true,true] (by decide) part16a212s0011 part16a212s1011

theorem part16a212s0111 : Part 16 212 [false,true,true,true] :=
  @free_part 212 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s0111)

theorem part16a212s1111 : Part 16 212 [true,true,true,true] :=
  @free_part 212 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a212s1111)

theorem part16a212s111 : Part 16 212 [true,true,true] :=
  @combine 16 212 [true,true,true] (by decide) part16a212s0111 part16a212s1111

theorem part16a212s11 : Part 16 212 [true,true] :=
  @combine 16 212 [true,true] (by decide) part16a212s011 part16a212s111

theorem part16a212s1 : Part 16 212 [true] :=
  @combine 16 212 [true] (by decide) part16a212s01 part16a212s11

theorem part16a212s : Part 16 212 [] :=
  @combine 16 212 [] (by decide) part16a212s0 part16a212s1

theorem row16a212n1 : Block 16 212 1 :=
  by
    intro i hl hu
    rw [show i=212 by omega]
    exact finish part16a212s

theorem part16a213s0000 : Part 16 213 [false,false,false,false] :=
  @free_part 213 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0000)

theorem part16a213s1000 : Part 16 213 [true,false,false,false] :=
  @free_part 213 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1000)

theorem part16a213s000 : Part 16 213 [false,false,false] :=
  @combine 16 213 [false,false,false] (by decide) part16a213s0000 part16a213s1000

theorem part16a213s0100 : Part 16 213 [false,true,false,false] :=
  @free_part 213 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0100)

theorem part16a213s1100 : Part 16 213 [true,true,false,false] :=
  @free_part 213 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1100)

theorem part16a213s100 : Part 16 213 [true,false,false] :=
  @combine 16 213 [true,false,false] (by decide) part16a213s0100 part16a213s1100

theorem part16a213s00 : Part 16 213 [false,false] :=
  @combine 16 213 [false,false] (by decide) part16a213s000 part16a213s100

theorem part16a213s0010 : Part 16 213 [false,false,true,false] :=
  @free_part 213 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0010)

theorem part16a213s1010 : Part 16 213 [true,false,true,false] :=
  @free_part 213 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1010)

theorem part16a213s010 : Part 16 213 [false,true,false] :=
  @combine 16 213 [false,true,false] (by decide) part16a213s0010 part16a213s1010

theorem part16a213s0110 : Part 16 213 [false,true,true,false] :=
  @free_part 213 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0110)

theorem part16a213s1110 : Part 16 213 [true,true,true,false] :=
  @free_part 213 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1110)

theorem part16a213s110 : Part 16 213 [true,true,false] :=
  @combine 16 213 [true,true,false] (by decide) part16a213s0110 part16a213s1110

theorem part16a213s10 : Part 16 213 [true,false] :=
  @combine 16 213 [true,false] (by decide) part16a213s010 part16a213s110

theorem part16a213s0 : Part 16 213 [false] :=
  @combine 16 213 [false] (by decide) part16a213s00 part16a213s10

theorem part16a213s0001 : Part 16 213 [false,false,false,true] :=
  @free_part 213 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0001)

theorem part16a213s1001 : Part 16 213 [true,false,false,true] :=
  @free_part 213 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1001)

theorem part16a213s001 : Part 16 213 [false,false,true] :=
  @combine 16 213 [false,false,true] (by decide) part16a213s0001 part16a213s1001

theorem part16a213s0101 : Part 16 213 [false,true,false,true] :=
  @free_part 213 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0101)

theorem part16a213s1101 : Part 16 213 [true,true,false,true] :=
  @free_part 213 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1101)

theorem part16a213s101 : Part 16 213 [true,false,true] :=
  @combine 16 213 [true,false,true] (by decide) part16a213s0101 part16a213s1101

theorem part16a213s01 : Part 16 213 [false,true] :=
  @combine 16 213 [false,true] (by decide) part16a213s001 part16a213s101

theorem part16a213s0011 : Part 16 213 [false,false,true,true] :=
  @free_part 213 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0011)

theorem part16a213s1011 : Part 16 213 [true,false,true,true] :=
  @free_part 213 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1011)

theorem part16a213s011 : Part 16 213 [false,true,true] :=
  @combine 16 213 [false,true,true] (by decide) part16a213s0011 part16a213s1011

theorem part16a213s0111 : Part 16 213 [false,true,true,true] :=
  @free_part 213 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s0111)

theorem part16a213s1111 : Part 16 213 [true,true,true,true] :=
  @free_part 213 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a213s1111)

theorem part16a213s111 : Part 16 213 [true,true,true] :=
  @combine 16 213 [true,true,true] (by decide) part16a213s0111 part16a213s1111

theorem part16a213s11 : Part 16 213 [true,true] :=
  @combine 16 213 [true,true] (by decide) part16a213s011 part16a213s111

theorem part16a213s1 : Part 16 213 [true] :=
  @combine 16 213 [true] (by decide) part16a213s01 part16a213s11

theorem part16a213s : Part 16 213 [] :=
  @combine 16 213 [] (by decide) part16a213s0 part16a213s1

theorem row16a213n1 : Block 16 213 1 :=
  by
    intro i hl hu
    rw [show i=213 by omega]
    exact finish part16a213s

theorem row16a212n2 : Block 16 212 2 :=
  @merge 16 212 1 1 row16a212n1 row16a213n1

theorem row16a211n3 : Block 16 211 3 :=
  @merge 16 211 1 2 row16a211n1 row16a212n2

theorem row16a209n5 : Block 16 209 5 :=
  @merge 16 209 2 3 row16a209n2 row16a211n3

theorem row16a205n9 : Block 16 205 9 :=
  @merge 16 205 4 5 row16a205n4 row16a209n5

theorem part16a214s0000 : Part 16 214 [false,false,false,false] :=
  @free_part 214 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0000)

theorem part16a214s1000 : Part 16 214 [true,false,false,false] :=
  @free_part 214 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1000)

theorem part16a214s000 : Part 16 214 [false,false,false] :=
  @combine 16 214 [false,false,false] (by decide) part16a214s0000 part16a214s1000

theorem part16a214s0100 : Part 16 214 [false,true,false,false] :=
  @free_part 214 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0100)

theorem part16a214s1100 : Part 16 214 [true,true,false,false] :=
  @free_part 214 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1100)

theorem part16a214s100 : Part 16 214 [true,false,false] :=
  @combine 16 214 [true,false,false] (by decide) part16a214s0100 part16a214s1100

theorem part16a214s00 : Part 16 214 [false,false] :=
  @combine 16 214 [false,false] (by decide) part16a214s000 part16a214s100

theorem part16a214s0010 : Part 16 214 [false,false,true,false] :=
  @free_part 214 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0010)

theorem part16a214s1010 : Part 16 214 [true,false,true,false] :=
  @free_part 214 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1010)

theorem part16a214s010 : Part 16 214 [false,true,false] :=
  @combine 16 214 [false,true,false] (by decide) part16a214s0010 part16a214s1010

theorem part16a214s0110 : Part 16 214 [false,true,true,false] :=
  @free_part 214 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0110)

theorem part16a214s1110 : Part 16 214 [true,true,true,false] :=
  @free_part 214 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1110)

theorem part16a214s110 : Part 16 214 [true,true,false] :=
  @combine 16 214 [true,true,false] (by decide) part16a214s0110 part16a214s1110

theorem part16a214s10 : Part 16 214 [true,false] :=
  @combine 16 214 [true,false] (by decide) part16a214s010 part16a214s110

theorem part16a214s0 : Part 16 214 [false] :=
  @combine 16 214 [false] (by decide) part16a214s00 part16a214s10

theorem part16a214s0001 : Part 16 214 [false,false,false,true] :=
  @free_part 214 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0001)

theorem part16a214s1001 : Part 16 214 [true,false,false,true] :=
  @free_part 214 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1001)

theorem part16a214s001 : Part 16 214 [false,false,true] :=
  @combine 16 214 [false,false,true] (by decide) part16a214s0001 part16a214s1001

theorem part16a214s0101 : Part 16 214 [false,true,false,true] :=
  @free_part 214 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0101)

theorem part16a214s1101 : Part 16 214 [true,true,false,true] :=
  @free_part 214 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1101)

theorem part16a214s101 : Part 16 214 [true,false,true] :=
  @combine 16 214 [true,false,true] (by decide) part16a214s0101 part16a214s1101

theorem part16a214s01 : Part 16 214 [false,true] :=
  @combine 16 214 [false,true] (by decide) part16a214s001 part16a214s101

theorem part16a214s0011 : Part 16 214 [false,false,true,true] :=
  @free_part 214 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0011)

theorem part16a214s1011 : Part 16 214 [true,false,true,true] :=
  @free_part 214 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1011)

theorem part16a214s011 : Part 16 214 [false,true,true] :=
  @combine 16 214 [false,true,true] (by decide) part16a214s0011 part16a214s1011

theorem part16a214s0111 : Part 16 214 [false,true,true,true] :=
  @free_part 214 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s0111)

theorem part16a214s1111 : Part 16 214 [true,true,true,true] :=
  @free_part 214 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a214s1111)

theorem part16a214s111 : Part 16 214 [true,true,true] :=
  @combine 16 214 [true,true,true] (by decide) part16a214s0111 part16a214s1111

theorem part16a214s11 : Part 16 214 [true,true] :=
  @combine 16 214 [true,true] (by decide) part16a214s011 part16a214s111

theorem part16a214s1 : Part 16 214 [true] :=
  @combine 16 214 [true] (by decide) part16a214s01 part16a214s11

theorem part16a214s : Part 16 214 [] :=
  @combine 16 214 [] (by decide) part16a214s0 part16a214s1

theorem row16a214n1 : Block 16 214 1 :=
  by
    intro i hl hu
    rw [show i=214 by omega]
    exact finish part16a214s

theorem part16a215s0000 : Part 16 215 [false,false,false,false] :=
  @free_part 215 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0000)

theorem part16a215s1000 : Part 16 215 [true,false,false,false] :=
  @free_part 215 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1000)

theorem part16a215s000 : Part 16 215 [false,false,false] :=
  @combine 16 215 [false,false,false] (by decide) part16a215s0000 part16a215s1000

theorem part16a215s0100 : Part 16 215 [false,true,false,false] :=
  @free_part 215 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0100)

theorem part16a215s1100 : Part 16 215 [true,true,false,false] :=
  @free_part 215 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1100)

theorem part16a215s100 : Part 16 215 [true,false,false] :=
  @combine 16 215 [true,false,false] (by decide) part16a215s0100 part16a215s1100

theorem part16a215s00 : Part 16 215 [false,false] :=
  @combine 16 215 [false,false] (by decide) part16a215s000 part16a215s100

theorem part16a215s0010 : Part 16 215 [false,false,true,false] :=
  @free_part 215 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0010)

theorem part16a215s1010 : Part 16 215 [true,false,true,false] :=
  @free_part 215 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1010)

theorem part16a215s010 : Part 16 215 [false,true,false] :=
  @combine 16 215 [false,true,false] (by decide) part16a215s0010 part16a215s1010

theorem part16a215s0110 : Part 16 215 [false,true,true,false] :=
  @free_part 215 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0110)

theorem part16a215s1110 : Part 16 215 [true,true,true,false] :=
  @free_part 215 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1110)

theorem part16a215s110 : Part 16 215 [true,true,false] :=
  @combine 16 215 [true,true,false] (by decide) part16a215s0110 part16a215s1110

theorem part16a215s10 : Part 16 215 [true,false] :=
  @combine 16 215 [true,false] (by decide) part16a215s010 part16a215s110

theorem part16a215s0 : Part 16 215 [false] :=
  @combine 16 215 [false] (by decide) part16a215s00 part16a215s10

theorem part16a215s0001 : Part 16 215 [false,false,false,true] :=
  @free_part 215 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0001)

theorem part16a215s1001 : Part 16 215 [true,false,false,true] :=
  @free_part 215 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1001)

theorem part16a215s001 : Part 16 215 [false,false,true] :=
  @combine 16 215 [false,false,true] (by decide) part16a215s0001 part16a215s1001

theorem part16a215s0101 : Part 16 215 [false,true,false,true] :=
  @free_part 215 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0101)

theorem part16a215s1101 : Part 16 215 [true,true,false,true] :=
  @free_part 215 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1101)

theorem part16a215s101 : Part 16 215 [true,false,true] :=
  @combine 16 215 [true,false,true] (by decide) part16a215s0101 part16a215s1101

theorem part16a215s01 : Part 16 215 [false,true] :=
  @combine 16 215 [false,true] (by decide) part16a215s001 part16a215s101

theorem part16a215s0011 : Part 16 215 [false,false,true,true] :=
  @free_part 215 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0011)

theorem part16a215s1011 : Part 16 215 [true,false,true,true] :=
  @free_part 215 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1011)

theorem part16a215s011 : Part 16 215 [false,true,true] :=
  @combine 16 215 [false,true,true] (by decide) part16a215s0011 part16a215s1011

theorem part16a215s0111 : Part 16 215 [false,true,true,true] :=
  @free_part 215 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s0111)

theorem part16a215s1111 : Part 16 215 [true,true,true,true] :=
  @free_part 215 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a215s1111)

theorem part16a215s111 : Part 16 215 [true,true,true] :=
  @combine 16 215 [true,true,true] (by decide) part16a215s0111 part16a215s1111

theorem part16a215s11 : Part 16 215 [true,true] :=
  @combine 16 215 [true,true] (by decide) part16a215s011 part16a215s111

theorem part16a215s1 : Part 16 215 [true] :=
  @combine 16 215 [true] (by decide) part16a215s01 part16a215s11

theorem part16a215s : Part 16 215 [] :=
  @combine 16 215 [] (by decide) part16a215s0 part16a215s1

theorem row16a215n1 : Block 16 215 1 :=
  by
    intro i hl hu
    rw [show i=215 by omega]
    exact finish part16a215s

theorem row16a214n2 : Block 16 214 2 :=
  @merge 16 214 1 1 row16a214n1 row16a215n1

theorem part16a216s0000 : Part 16 216 [false,false,false,false] :=
  @free_part 216 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0000)

theorem part16a216s1000 : Part 16 216 [true,false,false,false] :=
  @free_part 216 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1000)

theorem part16a216s000 : Part 16 216 [false,false,false] :=
  @combine 16 216 [false,false,false] (by decide) part16a216s0000 part16a216s1000

theorem part16a216s0100 : Part 16 216 [false,true,false,false] :=
  @free_part 216 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0100)

theorem part16a216s1100 : Part 16 216 [true,true,false,false] :=
  @free_part 216 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1100)

theorem part16a216s100 : Part 16 216 [true,false,false] :=
  @combine 16 216 [true,false,false] (by decide) part16a216s0100 part16a216s1100

theorem part16a216s00 : Part 16 216 [false,false] :=
  @combine 16 216 [false,false] (by decide) part16a216s000 part16a216s100

theorem part16a216s0010 : Part 16 216 [false,false,true,false] :=
  @free_part 216 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0010)

theorem part16a216s1010 : Part 16 216 [true,false,true,false] :=
  @free_part 216 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1010)

theorem part16a216s010 : Part 16 216 [false,true,false] :=
  @combine 16 216 [false,true,false] (by decide) part16a216s0010 part16a216s1010

theorem part16a216s0110 : Part 16 216 [false,true,true,false] :=
  @free_part 216 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0110)

theorem part16a216s1110 : Part 16 216 [true,true,true,false] :=
  @free_part 216 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1110)

theorem part16a216s110 : Part 16 216 [true,true,false] :=
  @combine 16 216 [true,true,false] (by decide) part16a216s0110 part16a216s1110

theorem part16a216s10 : Part 16 216 [true,false] :=
  @combine 16 216 [true,false] (by decide) part16a216s010 part16a216s110

theorem part16a216s0 : Part 16 216 [false] :=
  @combine 16 216 [false] (by decide) part16a216s00 part16a216s10

theorem part16a216s0001 : Part 16 216 [false,false,false,true] :=
  @free_part 216 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0001)

theorem part16a216s1001 : Part 16 216 [true,false,false,true] :=
  @free_part 216 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1001)

theorem part16a216s001 : Part 16 216 [false,false,true] :=
  @combine 16 216 [false,false,true] (by decide) part16a216s0001 part16a216s1001

theorem part16a216s0101 : Part 16 216 [false,true,false,true] :=
  @free_part 216 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0101)

theorem part16a216s1101 : Part 16 216 [true,true,false,true] :=
  @free_part 216 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1101)

theorem part16a216s101 : Part 16 216 [true,false,true] :=
  @combine 16 216 [true,false,true] (by decide) part16a216s0101 part16a216s1101

theorem part16a216s01 : Part 16 216 [false,true] :=
  @combine 16 216 [false,true] (by decide) part16a216s001 part16a216s101

theorem part16a216s0011 : Part 16 216 [false,false,true,true] :=
  @free_part 216 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0011)

theorem part16a216s1011 : Part 16 216 [true,false,true,true] :=
  @free_part 216 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1011)

theorem part16a216s011 : Part 16 216 [false,true,true] :=
  @combine 16 216 [false,true,true] (by decide) part16a216s0011 part16a216s1011

theorem part16a216s0111 : Part 16 216 [false,true,true,true] :=
  @free_part 216 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s0111)

theorem part16a216s1111 : Part 16 216 [true,true,true,true] :=
  @free_part 216 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a216s1111)

theorem part16a216s111 : Part 16 216 [true,true,true] :=
  @combine 16 216 [true,true,true] (by decide) part16a216s0111 part16a216s1111

theorem part16a216s11 : Part 16 216 [true,true] :=
  @combine 16 216 [true,true] (by decide) part16a216s011 part16a216s111

theorem part16a216s1 : Part 16 216 [true] :=
  @combine 16 216 [true] (by decide) part16a216s01 part16a216s11

theorem part16a216s : Part 16 216 [] :=
  @combine 16 216 [] (by decide) part16a216s0 part16a216s1

theorem row16a216n1 : Block 16 216 1 :=
  by
    intro i hl hu
    rw [show i=216 by omega]
    exact finish part16a216s

theorem part16a217s0000 : Part 16 217 [false,false,false,false] :=
  @free_part 217 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0000)

theorem part16a217s1000 : Part 16 217 [true,false,false,false] :=
  @free_part 217 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1000)

theorem part16a217s000 : Part 16 217 [false,false,false] :=
  @combine 16 217 [false,false,false] (by decide) part16a217s0000 part16a217s1000

theorem part16a217s0100 : Part 16 217 [false,true,false,false] :=
  @free_part 217 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0100)

theorem part16a217s1100 : Part 16 217 [true,true,false,false] :=
  @free_part 217 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1100)

theorem part16a217s100 : Part 16 217 [true,false,false] :=
  @combine 16 217 [true,false,false] (by decide) part16a217s0100 part16a217s1100

theorem part16a217s00 : Part 16 217 [false,false] :=
  @combine 16 217 [false,false] (by decide) part16a217s000 part16a217s100

theorem part16a217s0010 : Part 16 217 [false,false,true,false] :=
  @free_part 217 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0010)

theorem part16a217s1010 : Part 16 217 [true,false,true,false] :=
  @free_part 217 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1010)

theorem part16a217s010 : Part 16 217 [false,true,false] :=
  @combine 16 217 [false,true,false] (by decide) part16a217s0010 part16a217s1010

theorem part16a217s0110 : Part 16 217 [false,true,true,false] :=
  @free_part 217 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0110)

theorem part16a217s1110 : Part 16 217 [true,true,true,false] :=
  @free_part 217 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1110)

theorem part16a217s110 : Part 16 217 [true,true,false] :=
  @combine 16 217 [true,true,false] (by decide) part16a217s0110 part16a217s1110

theorem part16a217s10 : Part 16 217 [true,false] :=
  @combine 16 217 [true,false] (by decide) part16a217s010 part16a217s110

theorem part16a217s0 : Part 16 217 [false] :=
  @combine 16 217 [false] (by decide) part16a217s00 part16a217s10

theorem part16a217s0001 : Part 16 217 [false,false,false,true] :=
  @free_part 217 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0001)

theorem part16a217s1001 : Part 16 217 [true,false,false,true] :=
  @free_part 217 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1001)

theorem part16a217s001 : Part 16 217 [false,false,true] :=
  @combine 16 217 [false,false,true] (by decide) part16a217s0001 part16a217s1001

theorem part16a217s0101 : Part 16 217 [false,true,false,true] :=
  @free_part 217 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0101)

theorem part16a217s1101 : Part 16 217 [true,true,false,true] :=
  @free_part 217 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1101)

theorem part16a217s101 : Part 16 217 [true,false,true] :=
  @combine 16 217 [true,false,true] (by decide) part16a217s0101 part16a217s1101

theorem part16a217s01 : Part 16 217 [false,true] :=
  @combine 16 217 [false,true] (by decide) part16a217s001 part16a217s101

theorem part16a217s0011 : Part 16 217 [false,false,true,true] :=
  @free_part 217 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0011)

theorem part16a217s1011 : Part 16 217 [true,false,true,true] :=
  @free_part 217 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1011)

theorem part16a217s011 : Part 16 217 [false,true,true] :=
  @combine 16 217 [false,true,true] (by decide) part16a217s0011 part16a217s1011

theorem part16a217s0111 : Part 16 217 [false,true,true,true] :=
  @free_part 217 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s0111)

theorem part16a217s1111 : Part 16 217 [true,true,true,true] :=
  @free_part 217 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a217s1111)

theorem part16a217s111 : Part 16 217 [true,true,true] :=
  @combine 16 217 [true,true,true] (by decide) part16a217s0111 part16a217s1111

theorem part16a217s11 : Part 16 217 [true,true] :=
  @combine 16 217 [true,true] (by decide) part16a217s011 part16a217s111

theorem part16a217s1 : Part 16 217 [true] :=
  @combine 16 217 [true] (by decide) part16a217s01 part16a217s11

theorem part16a217s : Part 16 217 [] :=
  @combine 16 217 [] (by decide) part16a217s0 part16a217s1

theorem row16a217n1 : Block 16 217 1 :=
  by
    intro i hl hu
    rw [show i=217 by omega]
    exact finish part16a217s

theorem row16a216n2 : Block 16 216 2 :=
  @merge 16 216 1 1 row16a216n1 row16a217n1

theorem row16a214n4 : Block 16 214 4 :=
  @merge 16 214 2 2 row16a214n2 row16a216n2

theorem part16a218s0000 : Part 16 218 [false,false,false,false] :=
  @free_part 218 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0000)

theorem part16a218s1000 : Part 16 218 [true,false,false,false] :=
  @free_part 218 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1000)

theorem part16a218s000 : Part 16 218 [false,false,false] :=
  @combine 16 218 [false,false,false] (by decide) part16a218s0000 part16a218s1000

theorem part16a218s0100 : Part 16 218 [false,true,false,false] :=
  @free_part 218 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0100)

theorem part16a218s1100 : Part 16 218 [true,true,false,false] :=
  @free_part 218 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1100)

theorem part16a218s100 : Part 16 218 [true,false,false] :=
  @combine 16 218 [true,false,false] (by decide) part16a218s0100 part16a218s1100

theorem part16a218s00 : Part 16 218 [false,false] :=
  @combine 16 218 [false,false] (by decide) part16a218s000 part16a218s100

theorem part16a218s0010 : Part 16 218 [false,false,true,false] :=
  @free_part 218 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0010)

theorem part16a218s1010 : Part 16 218 [true,false,true,false] :=
  @free_part 218 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1010)

theorem part16a218s010 : Part 16 218 [false,true,false] :=
  @combine 16 218 [false,true,false] (by decide) part16a218s0010 part16a218s1010

theorem part16a218s0110 : Part 16 218 [false,true,true,false] :=
  @free_part 218 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0110)

theorem part16a218s1110 : Part 16 218 [true,true,true,false] :=
  @free_part 218 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1110)

theorem part16a218s110 : Part 16 218 [true,true,false] :=
  @combine 16 218 [true,true,false] (by decide) part16a218s0110 part16a218s1110

theorem part16a218s10 : Part 16 218 [true,false] :=
  @combine 16 218 [true,false] (by decide) part16a218s010 part16a218s110

theorem part16a218s0 : Part 16 218 [false] :=
  @combine 16 218 [false] (by decide) part16a218s00 part16a218s10

theorem part16a218s0001 : Part 16 218 [false,false,false,true] :=
  @free_part 218 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0001)

theorem part16a218s1001 : Part 16 218 [true,false,false,true] :=
  @free_part 218 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1001)

theorem part16a218s001 : Part 16 218 [false,false,true] :=
  @combine 16 218 [false,false,true] (by decide) part16a218s0001 part16a218s1001

theorem part16a218s0101 : Part 16 218 [false,true,false,true] :=
  @free_part 218 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0101)

theorem part16a218s1101 : Part 16 218 [true,true,false,true] :=
  @free_part 218 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1101)

theorem part16a218s101 : Part 16 218 [true,false,true] :=
  @combine 16 218 [true,false,true] (by decide) part16a218s0101 part16a218s1101

theorem part16a218s01 : Part 16 218 [false,true] :=
  @combine 16 218 [false,true] (by decide) part16a218s001 part16a218s101

theorem part16a218s0011 : Part 16 218 [false,false,true,true] :=
  @free_part 218 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0011)

theorem part16a218s1011 : Part 16 218 [true,false,true,true] :=
  @free_part 218 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1011)

theorem part16a218s011 : Part 16 218 [false,true,true] :=
  @combine 16 218 [false,true,true] (by decide) part16a218s0011 part16a218s1011

theorem part16a218s0111 : Part 16 218 [false,true,true,true] :=
  @free_part 218 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s0111)

theorem part16a218s1111 : Part 16 218 [true,true,true,true] :=
  @free_part 218 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a218s1111)

theorem part16a218s111 : Part 16 218 [true,true,true] :=
  @combine 16 218 [true,true,true] (by decide) part16a218s0111 part16a218s1111

theorem part16a218s11 : Part 16 218 [true,true] :=
  @combine 16 218 [true,true] (by decide) part16a218s011 part16a218s111

theorem part16a218s1 : Part 16 218 [true] :=
  @combine 16 218 [true] (by decide) part16a218s01 part16a218s11

theorem part16a218s : Part 16 218 [] :=
  @combine 16 218 [] (by decide) part16a218s0 part16a218s1

theorem row16a218n1 : Block 16 218 1 :=
  by
    intro i hl hu
    rw [show i=218 by omega]
    exact finish part16a218s

theorem part16a219s0000 : Part 16 219 [false,false,false,false] :=
  @free_part 219 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0000)

theorem part16a219s1000 : Part 16 219 [true,false,false,false] :=
  @free_part 219 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1000)

theorem part16a219s000 : Part 16 219 [false,false,false] :=
  @combine 16 219 [false,false,false] (by decide) part16a219s0000 part16a219s1000

theorem part16a219s0100 : Part 16 219 [false,true,false,false] :=
  @free_part 219 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0100)

theorem part16a219s1100 : Part 16 219 [true,true,false,false] :=
  @free_part 219 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1100)

theorem part16a219s100 : Part 16 219 [true,false,false] :=
  @combine 16 219 [true,false,false] (by decide) part16a219s0100 part16a219s1100

theorem part16a219s00 : Part 16 219 [false,false] :=
  @combine 16 219 [false,false] (by decide) part16a219s000 part16a219s100

theorem part16a219s0010 : Part 16 219 [false,false,true,false] :=
  @free_part 219 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0010)

theorem part16a219s1010 : Part 16 219 [true,false,true,false] :=
  @free_part 219 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1010)

theorem part16a219s010 : Part 16 219 [false,true,false] :=
  @combine 16 219 [false,true,false] (by decide) part16a219s0010 part16a219s1010

theorem part16a219s0110 : Part 16 219 [false,true,true,false] :=
  @free_part 219 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0110)

theorem part16a219s1110 : Part 16 219 [true,true,true,false] :=
  @free_part 219 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1110)

theorem part16a219s110 : Part 16 219 [true,true,false] :=
  @combine 16 219 [true,true,false] (by decide) part16a219s0110 part16a219s1110

theorem part16a219s10 : Part 16 219 [true,false] :=
  @combine 16 219 [true,false] (by decide) part16a219s010 part16a219s110

theorem part16a219s0 : Part 16 219 [false] :=
  @combine 16 219 [false] (by decide) part16a219s00 part16a219s10

theorem part16a219s0001 : Part 16 219 [false,false,false,true] :=
  @free_part 219 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0001)

theorem part16a219s1001 : Part 16 219 [true,false,false,true] :=
  @free_part 219 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1001)

theorem part16a219s001 : Part 16 219 [false,false,true] :=
  @combine 16 219 [false,false,true] (by decide) part16a219s0001 part16a219s1001

theorem part16a219s0101 : Part 16 219 [false,true,false,true] :=
  @free_part 219 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0101)

theorem part16a219s1101 : Part 16 219 [true,true,false,true] :=
  @free_part 219 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1101)

theorem part16a219s101 : Part 16 219 [true,false,true] :=
  @combine 16 219 [true,false,true] (by decide) part16a219s0101 part16a219s1101

theorem part16a219s01 : Part 16 219 [false,true] :=
  @combine 16 219 [false,true] (by decide) part16a219s001 part16a219s101

theorem part16a219s0011 : Part 16 219 [false,false,true,true] :=
  @free_part 219 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0011)

theorem part16a219s1011 : Part 16 219 [true,false,true,true] :=
  @free_part 219 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1011)

theorem part16a219s011 : Part 16 219 [false,true,true] :=
  @combine 16 219 [false,true,true] (by decide) part16a219s0011 part16a219s1011

theorem part16a219s0111 : Part 16 219 [false,true,true,true] :=
  @free_part 219 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s0111)

theorem part16a219s1111 : Part 16 219 [true,true,true,true] :=
  @free_part 219 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a219s1111)

theorem part16a219s111 : Part 16 219 [true,true,true] :=
  @combine 16 219 [true,true,true] (by decide) part16a219s0111 part16a219s1111

theorem part16a219s11 : Part 16 219 [true,true] :=
  @combine 16 219 [true,true] (by decide) part16a219s011 part16a219s111

theorem part16a219s1 : Part 16 219 [true] :=
  @combine 16 219 [true] (by decide) part16a219s01 part16a219s11

theorem part16a219s : Part 16 219 [] :=
  @combine 16 219 [] (by decide) part16a219s0 part16a219s1

theorem row16a219n1 : Block 16 219 1 :=
  by
    intro i hl hu
    rw [show i=219 by omega]
    exact finish part16a219s

theorem row16a218n2 : Block 16 218 2 :=
  @merge 16 218 1 1 row16a218n1 row16a219n1

theorem part16a220s0000 : Part 16 220 [false,false,false,false] :=
  @free_part 220 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0000)

theorem part16a220s1000 : Part 16 220 [true,false,false,false] :=
  @free_part 220 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1000)

theorem part16a220s000 : Part 16 220 [false,false,false] :=
  @combine 16 220 [false,false,false] (by decide) part16a220s0000 part16a220s1000

theorem part16a220s0100 : Part 16 220 [false,true,false,false] :=
  @free_part 220 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0100)

theorem part16a220s1100 : Part 16 220 [true,true,false,false] :=
  @free_part 220 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1100)

theorem part16a220s100 : Part 16 220 [true,false,false] :=
  @combine 16 220 [true,false,false] (by decide) part16a220s0100 part16a220s1100

theorem part16a220s00 : Part 16 220 [false,false] :=
  @combine 16 220 [false,false] (by decide) part16a220s000 part16a220s100

theorem part16a220s0010 : Part 16 220 [false,false,true,false] :=
  @free_part 220 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0010)

theorem part16a220s1010 : Part 16 220 [true,false,true,false] :=
  @free_part 220 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1010)

theorem part16a220s010 : Part 16 220 [false,true,false] :=
  @combine 16 220 [false,true,false] (by decide) part16a220s0010 part16a220s1010

theorem part16a220s0110 : Part 16 220 [false,true,true,false] :=
  @free_part 220 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0110)

theorem part16a220s1110 : Part 16 220 [true,true,true,false] :=
  @free_part 220 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1110)

theorem part16a220s110 : Part 16 220 [true,true,false] :=
  @combine 16 220 [true,true,false] (by decide) part16a220s0110 part16a220s1110

theorem part16a220s10 : Part 16 220 [true,false] :=
  @combine 16 220 [true,false] (by decide) part16a220s010 part16a220s110

theorem part16a220s0 : Part 16 220 [false] :=
  @combine 16 220 [false] (by decide) part16a220s00 part16a220s10

theorem part16a220s0001 : Part 16 220 [false,false,false,true] :=
  @free_part 220 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0001)

theorem part16a220s1001 : Part 16 220 [true,false,false,true] :=
  @free_part 220 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1001)

theorem part16a220s001 : Part 16 220 [false,false,true] :=
  @combine 16 220 [false,false,true] (by decide) part16a220s0001 part16a220s1001

theorem part16a220s0101 : Part 16 220 [false,true,false,true] :=
  @free_part 220 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0101)

theorem part16a220s1101 : Part 16 220 [true,true,false,true] :=
  @free_part 220 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1101)

theorem part16a220s101 : Part 16 220 [true,false,true] :=
  @combine 16 220 [true,false,true] (by decide) part16a220s0101 part16a220s1101

theorem part16a220s01 : Part 16 220 [false,true] :=
  @combine 16 220 [false,true] (by decide) part16a220s001 part16a220s101

theorem part16a220s0011 : Part 16 220 [false,false,true,true] :=
  @free_part 220 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0011)

theorem part16a220s1011 : Part 16 220 [true,false,true,true] :=
  @free_part 220 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1011)

theorem part16a220s011 : Part 16 220 [false,true,true] :=
  @combine 16 220 [false,true,true] (by decide) part16a220s0011 part16a220s1011

theorem part16a220s0111 : Part 16 220 [false,true,true,true] :=
  @free_part 220 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s0111)

theorem part16a220s1111 : Part 16 220 [true,true,true,true] :=
  @free_part 220 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a220s1111)

theorem part16a220s111 : Part 16 220 [true,true,true] :=
  @combine 16 220 [true,true,true] (by decide) part16a220s0111 part16a220s1111

theorem part16a220s11 : Part 16 220 [true,true] :=
  @combine 16 220 [true,true] (by decide) part16a220s011 part16a220s111

theorem part16a220s1 : Part 16 220 [true] :=
  @combine 16 220 [true] (by decide) part16a220s01 part16a220s11

theorem part16a220s : Part 16 220 [] :=
  @combine 16 220 [] (by decide) part16a220s0 part16a220s1

theorem row16a220n1 : Block 16 220 1 :=
  by
    intro i hl hu
    rw [show i=220 by omega]
    exact finish part16a220s

theorem part16a221s0000 : Part 16 221 [false,false,false,false] :=
  @free_part 221 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0000)

theorem part16a221s1000 : Part 16 221 [true,false,false,false] :=
  @free_part 221 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1000)

theorem part16a221s000 : Part 16 221 [false,false,false] :=
  @combine 16 221 [false,false,false] (by decide) part16a221s0000 part16a221s1000

theorem part16a221s0100 : Part 16 221 [false,true,false,false] :=
  @free_part 221 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0100)

theorem part16a221s1100 : Part 16 221 [true,true,false,false] :=
  @free_part 221 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1100)

theorem part16a221s100 : Part 16 221 [true,false,false] :=
  @combine 16 221 [true,false,false] (by decide) part16a221s0100 part16a221s1100

theorem part16a221s00 : Part 16 221 [false,false] :=
  @combine 16 221 [false,false] (by decide) part16a221s000 part16a221s100

theorem part16a221s0010 : Part 16 221 [false,false,true,false] :=
  @free_part 221 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0010)

theorem part16a221s1010 : Part 16 221 [true,false,true,false] :=
  @free_part 221 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1010)

theorem part16a221s010 : Part 16 221 [false,true,false] :=
  @combine 16 221 [false,true,false] (by decide) part16a221s0010 part16a221s1010

theorem part16a221s0110 : Part 16 221 [false,true,true,false] :=
  @free_part 221 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0110)

theorem part16a221s1110 : Part 16 221 [true,true,true,false] :=
  @free_part 221 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1110)

theorem part16a221s110 : Part 16 221 [true,true,false] :=
  @combine 16 221 [true,true,false] (by decide) part16a221s0110 part16a221s1110

theorem part16a221s10 : Part 16 221 [true,false] :=
  @combine 16 221 [true,false] (by decide) part16a221s010 part16a221s110

theorem part16a221s0 : Part 16 221 [false] :=
  @combine 16 221 [false] (by decide) part16a221s00 part16a221s10

theorem part16a221s0001 : Part 16 221 [false,false,false,true] :=
  @free_part 221 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0001)

theorem part16a221s1001 : Part 16 221 [true,false,false,true] :=
  @free_part 221 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1001)

theorem part16a221s001 : Part 16 221 [false,false,true] :=
  @combine 16 221 [false,false,true] (by decide) part16a221s0001 part16a221s1001

theorem part16a221s1101 : Part 16 221 [true,true,false,true] :=
  @free_part 221 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1101)

theorem part16a221s101 : Part 16 221 [true,false,true] :=
  @combine 16 221 [true,false,true] (by decide) BatchSmall.pilot part16a221s1101

theorem part16a221s01 : Part 16 221 [false,true] :=
  @combine 16 221 [false,true] (by decide) part16a221s001 part16a221s101

theorem part16a221s0011 : Part 16 221 [false,false,true,true] :=
  @free_part 221 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0011)

theorem part16a221s1011 : Part 16 221 [true,false,true,true] :=
  @free_part 221 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1011)

theorem part16a221s011 : Part 16 221 [false,true,true] :=
  @combine 16 221 [false,true,true] (by decide) part16a221s0011 part16a221s1011

theorem part16a221s0111 : Part 16 221 [false,true,true,true] :=
  @free_part 221 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s0111)

theorem part16a221s1111 : Part 16 221 [true,true,true,true] :=
  @free_part 221 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a221s1111)

theorem part16a221s111 : Part 16 221 [true,true,true] :=
  @combine 16 221 [true,true,true] (by decide) part16a221s0111 part16a221s1111

theorem part16a221s11 : Part 16 221 [true,true] :=
  @combine 16 221 [true,true] (by decide) part16a221s011 part16a221s111

theorem part16a221s1 : Part 16 221 [true] :=
  @combine 16 221 [true] (by decide) part16a221s01 part16a221s11

theorem part16a221s : Part 16 221 [] :=
  @combine 16 221 [] (by decide) part16a221s0 part16a221s1

theorem row16a221n1 : Block 16 221 1 :=
  by
    intro i hl hu
    rw [show i=221 by omega]
    exact finish part16a221s

theorem part16a222s0000 : Part 16 222 [false,false,false,false] :=
  @free_part 222 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0000)

theorem part16a222s1000 : Part 16 222 [true,false,false,false] :=
  @free_part 222 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1000)

theorem part16a222s000 : Part 16 222 [false,false,false] :=
  @combine 16 222 [false,false,false] (by decide) part16a222s0000 part16a222s1000

theorem part16a222s0100 : Part 16 222 [false,true,false,false] :=
  @free_part 222 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0100)

theorem part16a222s1100 : Part 16 222 [true,true,false,false] :=
  @free_part 222 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1100)

theorem part16a222s100 : Part 16 222 [true,false,false] :=
  @combine 16 222 [true,false,false] (by decide) part16a222s0100 part16a222s1100

theorem part16a222s00 : Part 16 222 [false,false] :=
  @combine 16 222 [false,false] (by decide) part16a222s000 part16a222s100

theorem part16a222s0010 : Part 16 222 [false,false,true,false] :=
  @free_part 222 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0010)

theorem part16a222s1010 : Part 16 222 [true,false,true,false] :=
  @free_part 222 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1010)

theorem part16a222s010 : Part 16 222 [false,true,false] :=
  @combine 16 222 [false,true,false] (by decide) part16a222s0010 part16a222s1010

theorem part16a222s0110 : Part 16 222 [false,true,true,false] :=
  @free_part 222 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0110)

theorem part16a222s1110 : Part 16 222 [true,true,true,false] :=
  @free_part 222 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1110)

theorem part16a222s110 : Part 16 222 [true,true,false] :=
  @combine 16 222 [true,true,false] (by decide) part16a222s0110 part16a222s1110

theorem part16a222s10 : Part 16 222 [true,false] :=
  @combine 16 222 [true,false] (by decide) part16a222s010 part16a222s110

theorem part16a222s0 : Part 16 222 [false] :=
  @combine 16 222 [false] (by decide) part16a222s00 part16a222s10

theorem part16a222s0001 : Part 16 222 [false,false,false,true] :=
  @free_part 222 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0001)

theorem part16a222s1001 : Part 16 222 [true,false,false,true] :=
  @free_part 222 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1001)

theorem part16a222s001 : Part 16 222 [false,false,true] :=
  @combine 16 222 [false,false,true] (by decide) part16a222s0001 part16a222s1001

theorem part16a222s0101 : Part 16 222 [false,true,false,true] :=
  @free_part 222 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0101)

theorem part16a222s1101 : Part 16 222 [true,true,false,true] :=
  @free_part 222 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1101)

theorem part16a222s101 : Part 16 222 [true,false,true] :=
  @combine 16 222 [true,false,true] (by decide) part16a222s0101 part16a222s1101

theorem part16a222s01 : Part 16 222 [false,true] :=
  @combine 16 222 [false,true] (by decide) part16a222s001 part16a222s101

theorem part16a222s0011 : Part 16 222 [false,false,true,true] :=
  @free_part 222 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0011)

theorem part16a222s1011 : Part 16 222 [true,false,true,true] :=
  @free_part 222 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1011)

theorem part16a222s011 : Part 16 222 [false,true,true] :=
  @combine 16 222 [false,true,true] (by decide) part16a222s0011 part16a222s1011

theorem part16a222s0111 : Part 16 222 [false,true,true,true] :=
  @free_part 222 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s0111)

theorem part16a222s1111 : Part 16 222 [true,true,true,true] :=
  @free_part 222 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a222s1111)

theorem part16a222s111 : Part 16 222 [true,true,true] :=
  @combine 16 222 [true,true,true] (by decide) part16a222s0111 part16a222s1111

theorem part16a222s11 : Part 16 222 [true,true] :=
  @combine 16 222 [true,true] (by decide) part16a222s011 part16a222s111

theorem part16a222s1 : Part 16 222 [true] :=
  @combine 16 222 [true] (by decide) part16a222s01 part16a222s11

theorem part16a222s : Part 16 222 [] :=
  @combine 16 222 [] (by decide) part16a222s0 part16a222s1

theorem row16a222n1 : Block 16 222 1 :=
  by
    intro i hl hu
    rw [show i=222 by omega]
    exact finish part16a222s

theorem row16a221n2 : Block 16 221 2 :=
  @merge 16 221 1 1 row16a221n1 row16a222n1

theorem row16a220n3 : Block 16 220 3 :=
  @merge 16 220 1 2 row16a220n1 row16a221n2

theorem row16a218n5 : Block 16 218 5 :=
  @merge 16 218 2 3 row16a218n2 row16a220n3

theorem row16a214n9 : Block 16 214 9 :=
  @merge 16 214 4 5 row16a214n4 row16a218n5

theorem part16a223s0000 : Part 16 223 [false,false,false,false] :=
  @free_part 223 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0000)

theorem part16a223s1000 : Part 16 223 [true,false,false,false] :=
  @free_part 223 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1000)

theorem part16a223s000 : Part 16 223 [false,false,false] :=
  @combine 16 223 [false,false,false] (by decide) part16a223s0000 part16a223s1000

theorem part16a223s0100 : Part 16 223 [false,true,false,false] :=
  @free_part 223 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0100)

theorem part16a223s1100 : Part 16 223 [true,true,false,false] :=
  @free_part 223 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1100)

theorem part16a223s100 : Part 16 223 [true,false,false] :=
  @combine 16 223 [true,false,false] (by decide) part16a223s0100 part16a223s1100

theorem part16a223s00 : Part 16 223 [false,false] :=
  @combine 16 223 [false,false] (by decide) part16a223s000 part16a223s100

theorem part16a223s0010 : Part 16 223 [false,false,true,false] :=
  @free_part 223 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0010)

theorem part16a223s1010 : Part 16 223 [true,false,true,false] :=
  @free_part 223 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1010)

theorem part16a223s010 : Part 16 223 [false,true,false] :=
  @combine 16 223 [false,true,false] (by decide) part16a223s0010 part16a223s1010

theorem part16a223s0110 : Part 16 223 [false,true,true,false] :=
  @free_part 223 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0110)

theorem part16a223s1110 : Part 16 223 [true,true,true,false] :=
  @free_part 223 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1110)

theorem part16a223s110 : Part 16 223 [true,true,false] :=
  @combine 16 223 [true,true,false] (by decide) part16a223s0110 part16a223s1110

theorem part16a223s10 : Part 16 223 [true,false] :=
  @combine 16 223 [true,false] (by decide) part16a223s010 part16a223s110

theorem part16a223s0 : Part 16 223 [false] :=
  @combine 16 223 [false] (by decide) part16a223s00 part16a223s10

theorem part16a223s0001 : Part 16 223 [false,false,false,true] :=
  @free_part 223 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0001)

theorem part16a223s1001 : Part 16 223 [true,false,false,true] :=
  @free_part 223 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1001)

theorem part16a223s001 : Part 16 223 [false,false,true] :=
  @combine 16 223 [false,false,true] (by decide) part16a223s0001 part16a223s1001

theorem part16a223s0101 : Part 16 223 [false,true,false,true] :=
  @free_part 223 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0101)

theorem part16a223s1101 : Part 16 223 [true,true,false,true] :=
  @free_part 223 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1101)

theorem part16a223s101 : Part 16 223 [true,false,true] :=
  @combine 16 223 [true,false,true] (by decide) part16a223s0101 part16a223s1101

theorem part16a223s01 : Part 16 223 [false,true] :=
  @combine 16 223 [false,true] (by decide) part16a223s001 part16a223s101

theorem part16a223s0011 : Part 16 223 [false,false,true,true] :=
  @free_part 223 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0011)

theorem part16a223s1011 : Part 16 223 [true,false,true,true] :=
  @free_part 223 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1011)

theorem part16a223s011 : Part 16 223 [false,true,true] :=
  @combine 16 223 [false,true,true] (by decide) part16a223s0011 part16a223s1011

theorem part16a223s0111 : Part 16 223 [false,true,true,true] :=
  @free_part 223 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s0111)

theorem part16a223s1111 : Part 16 223 [true,true,true,true] :=
  @free_part 223 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a223s1111)

theorem part16a223s111 : Part 16 223 [true,true,true] :=
  @combine 16 223 [true,true,true] (by decide) part16a223s0111 part16a223s1111

theorem part16a223s11 : Part 16 223 [true,true] :=
  @combine 16 223 [true,true] (by decide) part16a223s011 part16a223s111

theorem part16a223s1 : Part 16 223 [true] :=
  @combine 16 223 [true] (by decide) part16a223s01 part16a223s11

theorem part16a223s : Part 16 223 [] :=
  @combine 16 223 [] (by decide) part16a223s0 part16a223s1

theorem row16a223n1 : Block 16 223 1 :=
  by
    intro i hl hu
    rw [show i=223 by omega]
    exact finish part16a223s

theorem part16a224s0000 : Part 16 224 [false,false,false,false] :=
  @free_part 224 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0000)

theorem part16a224s1000 : Part 16 224 [true,false,false,false] :=
  @free_part 224 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1000)

theorem part16a224s000 : Part 16 224 [false,false,false] :=
  @combine 16 224 [false,false,false] (by decide) part16a224s0000 part16a224s1000

theorem part16a224s0100 : Part 16 224 [false,true,false,false] :=
  @free_part 224 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0100)

theorem part16a224s1100 : Part 16 224 [true,true,false,false] :=
  @free_part 224 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1100)

theorem part16a224s100 : Part 16 224 [true,false,false] :=
  @combine 16 224 [true,false,false] (by decide) part16a224s0100 part16a224s1100

theorem part16a224s00 : Part 16 224 [false,false] :=
  @combine 16 224 [false,false] (by decide) part16a224s000 part16a224s100

theorem part16a224s0010 : Part 16 224 [false,false,true,false] :=
  @free_part 224 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0010)

theorem part16a224s1010 : Part 16 224 [true,false,true,false] :=
  @free_part 224 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1010)

theorem part16a224s010 : Part 16 224 [false,true,false] :=
  @combine 16 224 [false,true,false] (by decide) part16a224s0010 part16a224s1010

theorem part16a224s0110 : Part 16 224 [false,true,true,false] :=
  @free_part 224 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0110)

theorem part16a224s1110 : Part 16 224 [true,true,true,false] :=
  @free_part 224 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1110)

theorem part16a224s110 : Part 16 224 [true,true,false] :=
  @combine 16 224 [true,true,false] (by decide) part16a224s0110 part16a224s1110

theorem part16a224s10 : Part 16 224 [true,false] :=
  @combine 16 224 [true,false] (by decide) part16a224s010 part16a224s110

theorem part16a224s0 : Part 16 224 [false] :=
  @combine 16 224 [false] (by decide) part16a224s00 part16a224s10

theorem part16a224s0001 : Part 16 224 [false,false,false,true] :=
  @free_part 224 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0001)

theorem part16a224s1001 : Part 16 224 [true,false,false,true] :=
  @free_part 224 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1001)

theorem part16a224s001 : Part 16 224 [false,false,true] :=
  @combine 16 224 [false,false,true] (by decide) part16a224s0001 part16a224s1001

theorem part16a224s0101 : Part 16 224 [false,true,false,true] :=
  @free_part 224 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0101)

theorem part16a224s1101 : Part 16 224 [true,true,false,true] :=
  @free_part 224 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1101)

theorem part16a224s101 : Part 16 224 [true,false,true] :=
  @combine 16 224 [true,false,true] (by decide) part16a224s0101 part16a224s1101

theorem part16a224s01 : Part 16 224 [false,true] :=
  @combine 16 224 [false,true] (by decide) part16a224s001 part16a224s101

theorem part16a224s0011 : Part 16 224 [false,false,true,true] :=
  @free_part 224 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0011)

theorem part16a224s1011 : Part 16 224 [true,false,true,true] :=
  @free_part 224 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1011)

theorem part16a224s011 : Part 16 224 [false,true,true] :=
  @combine 16 224 [false,true,true] (by decide) part16a224s0011 part16a224s1011

theorem part16a224s0111 : Part 16 224 [false,true,true,true] :=
  @free_part 224 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s0111)

theorem part16a224s1111 : Part 16 224 [true,true,true,true] :=
  @free_part 224 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a224s1111)

theorem part16a224s111 : Part 16 224 [true,true,true] :=
  @combine 16 224 [true,true,true] (by decide) part16a224s0111 part16a224s1111

theorem part16a224s11 : Part 16 224 [true,true] :=
  @combine 16 224 [true,true] (by decide) part16a224s011 part16a224s111

theorem part16a224s1 : Part 16 224 [true] :=
  @combine 16 224 [true] (by decide) part16a224s01 part16a224s11

theorem part16a224s : Part 16 224 [] :=
  @combine 16 224 [] (by decide) part16a224s0 part16a224s1

theorem row16a224n1 : Block 16 224 1 :=
  by
    intro i hl hu
    rw [show i=224 by omega]
    exact finish part16a224s

theorem row16a223n2 : Block 16 223 2 :=
  @merge 16 223 1 1 row16a223n1 row16a224n1

theorem row16a187n18 : Block 16 187 18 :=
  @merge 16 187 9 9 row16a187n9 row16a196n9

theorem row16a178n27 : Block 16 178 27 :=
  @merge 16 178 9 18 row16a178n9 row16a187n18

theorem row16a214n11 : Block 16 214 11 :=
  @merge 16 214 9 2 row16a214n9 row16a223n2

theorem row16a205n20 : Block 16 205 20 :=
  @merge 16 205 9 11 row16a205n9 row16a214n11

theorem row16a178n47 : Block 16 178 47 :=
  @merge 16 178 27 20 row16a178n27 row16a205n20

end PathPeriods.SearchBatch
