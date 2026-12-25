module

public import PathPeriods.LightProof
public import PathPeriods.DataM16A115N9
public import PathPeriods.DataM16A124N9
public import PathPeriods.DataM16A133N9
public import PathPeriods.DataM16A142N9
public import PathPeriods.DataM16A151N9
public import PathPeriods.DataM16A160N9
public import PathPeriods.DataM16A169N9

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem part16a115s000 : Part 16 115 [false,false,false] :=
  @free_part 115 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a115s000)

theorem part16a115s100 : Part 16 115 [true,false,false] :=
  @free_part 115 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a115s100)

theorem part16a115s00 : Part 16 115 [false,false] :=
  @combine 16 115 [false,false] (by decide) part16a115s000 part16a115s100

theorem part16a115s010 : Part 16 115 [false,true,false] :=
  @free_part 115 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a115s010)

theorem part16a115s110 : Part 16 115 [true,true,false] :=
  @free_part 115 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a115s110)

theorem part16a115s10 : Part 16 115 [true,false] :=
  @combine 16 115 [true,false] (by decide) part16a115s010 part16a115s110

theorem part16a115s0 : Part 16 115 [false] :=
  @combine 16 115 [false] (by decide) part16a115s00 part16a115s10

theorem part16a115s001 : Part 16 115 [false,false,true] :=
  @free_part 115 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a115s001)

theorem part16a115s101 : Part 16 115 [true,false,true] :=
  @free_part 115 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a115s101)

theorem part16a115s01 : Part 16 115 [false,true] :=
  @combine 16 115 [false,true] (by decide) part16a115s001 part16a115s101

theorem part16a115s011 : Part 16 115 [false,true,true] :=
  @free_part 115 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a115s011)

theorem part16a115s111 : Part 16 115 [true,true,true] :=
  @free_part 115 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a115s111)

theorem part16a115s11 : Part 16 115 [true,true] :=
  @combine 16 115 [true,true] (by decide) part16a115s011 part16a115s111

theorem part16a115s1 : Part 16 115 [true] :=
  @combine 16 115 [true] (by decide) part16a115s01 part16a115s11

theorem part16a115s : Part 16 115 [] :=
  @combine 16 115 [] (by decide) part16a115s0 part16a115s1

theorem row16a115n1 : Block 16 115 1 :=
  by
    intro i hl hu
    rw [show i=115 by omega]
    exact finish part16a115s

theorem part16a116s000 : Part 16 116 [false,false,false] :=
  @free_part 116 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a116s000)

theorem part16a116s100 : Part 16 116 [true,false,false] :=
  @free_part 116 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a116s100)

theorem part16a116s00 : Part 16 116 [false,false] :=
  @combine 16 116 [false,false] (by decide) part16a116s000 part16a116s100

theorem part16a116s010 : Part 16 116 [false,true,false] :=
  @free_part 116 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a116s010)

theorem part16a116s110 : Part 16 116 [true,true,false] :=
  @free_part 116 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a116s110)

theorem part16a116s10 : Part 16 116 [true,false] :=
  @combine 16 116 [true,false] (by decide) part16a116s010 part16a116s110

theorem part16a116s0 : Part 16 116 [false] :=
  @combine 16 116 [false] (by decide) part16a116s00 part16a116s10

theorem part16a116s001 : Part 16 116 [false,false,true] :=
  @free_part 116 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a116s001)

theorem part16a116s101 : Part 16 116 [true,false,true] :=
  @free_part 116 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a116s101)

theorem part16a116s01 : Part 16 116 [false,true] :=
  @combine 16 116 [false,true] (by decide) part16a116s001 part16a116s101

theorem part16a116s011 : Part 16 116 [false,true,true] :=
  @free_part 116 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a116s011)

theorem part16a116s111 : Part 16 116 [true,true,true] :=
  @free_part 116 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a116s111)

theorem part16a116s11 : Part 16 116 [true,true] :=
  @combine 16 116 [true,true] (by decide) part16a116s011 part16a116s111

theorem part16a116s1 : Part 16 116 [true] :=
  @combine 16 116 [true] (by decide) part16a116s01 part16a116s11

theorem part16a116s : Part 16 116 [] :=
  @combine 16 116 [] (by decide) part16a116s0 part16a116s1

theorem row16a116n1 : Block 16 116 1 :=
  by
    intro i hl hu
    rw [show i=116 by omega]
    exact finish part16a116s

theorem row16a115n2 : Block 16 115 2 :=
  @merge 16 115 1 1 row16a115n1 row16a116n1

theorem part16a117s000 : Part 16 117 [false,false,false] :=
  @free_part 117 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a117s000)

theorem part16a117s100 : Part 16 117 [true,false,false] :=
  @free_part 117 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a117s100)

theorem part16a117s00 : Part 16 117 [false,false] :=
  @combine 16 117 [false,false] (by decide) part16a117s000 part16a117s100

theorem part16a117s010 : Part 16 117 [false,true,false] :=
  @free_part 117 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a117s010)

theorem part16a117s110 : Part 16 117 [true,true,false] :=
  @free_part 117 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a117s110)

theorem part16a117s10 : Part 16 117 [true,false] :=
  @combine 16 117 [true,false] (by decide) part16a117s010 part16a117s110

theorem part16a117s0 : Part 16 117 [false] :=
  @combine 16 117 [false] (by decide) part16a117s00 part16a117s10

theorem part16a117s001 : Part 16 117 [false,false,true] :=
  @free_part 117 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a117s001)

theorem part16a117s101 : Part 16 117 [true,false,true] :=
  @free_part 117 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a117s101)

theorem part16a117s01 : Part 16 117 [false,true] :=
  @combine 16 117 [false,true] (by decide) part16a117s001 part16a117s101

theorem part16a117s011 : Part 16 117 [false,true,true] :=
  @free_part 117 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a117s011)

theorem part16a117s111 : Part 16 117 [true,true,true] :=
  @free_part 117 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a117s111)

theorem part16a117s11 : Part 16 117 [true,true] :=
  @combine 16 117 [true,true] (by decide) part16a117s011 part16a117s111

theorem part16a117s1 : Part 16 117 [true] :=
  @combine 16 117 [true] (by decide) part16a117s01 part16a117s11

theorem part16a117s : Part 16 117 [] :=
  @combine 16 117 [] (by decide) part16a117s0 part16a117s1

theorem row16a117n1 : Block 16 117 1 :=
  by
    intro i hl hu
    rw [show i=117 by omega]
    exact finish part16a117s

theorem part16a118s000 : Part 16 118 [false,false,false] :=
  @free_part 118 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a118s000)

theorem part16a118s100 : Part 16 118 [true,false,false] :=
  @free_part 118 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a118s100)

theorem part16a118s00 : Part 16 118 [false,false] :=
  @combine 16 118 [false,false] (by decide) part16a118s000 part16a118s100

theorem part16a118s010 : Part 16 118 [false,true,false] :=
  @free_part 118 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a118s010)

theorem part16a118s110 : Part 16 118 [true,true,false] :=
  @free_part 118 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a118s110)

theorem part16a118s10 : Part 16 118 [true,false] :=
  @combine 16 118 [true,false] (by decide) part16a118s010 part16a118s110

theorem part16a118s0 : Part 16 118 [false] :=
  @combine 16 118 [false] (by decide) part16a118s00 part16a118s10

theorem part16a118s001 : Part 16 118 [false,false,true] :=
  @free_part 118 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a118s001)

theorem part16a118s101 : Part 16 118 [true,false,true] :=
  @free_part 118 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a118s101)

theorem part16a118s01 : Part 16 118 [false,true] :=
  @combine 16 118 [false,true] (by decide) part16a118s001 part16a118s101

theorem part16a118s011 : Part 16 118 [false,true,true] :=
  @free_part 118 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a118s011)

theorem part16a118s111 : Part 16 118 [true,true,true] :=
  @free_part 118 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a118s111)

theorem part16a118s11 : Part 16 118 [true,true] :=
  @combine 16 118 [true,true] (by decide) part16a118s011 part16a118s111

theorem part16a118s1 : Part 16 118 [true] :=
  @combine 16 118 [true] (by decide) part16a118s01 part16a118s11

theorem part16a118s : Part 16 118 [] :=
  @combine 16 118 [] (by decide) part16a118s0 part16a118s1

theorem row16a118n1 : Block 16 118 1 :=
  by
    intro i hl hu
    rw [show i=118 by omega]
    exact finish part16a118s

theorem row16a117n2 : Block 16 117 2 :=
  @merge 16 117 1 1 row16a117n1 row16a118n1

theorem row16a115n4 : Block 16 115 4 :=
  @merge 16 115 2 2 row16a115n2 row16a117n2

theorem part16a119s000 : Part 16 119 [false,false,false] :=
  @free_part 119 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a119s000)

theorem part16a119s100 : Part 16 119 [true,false,false] :=
  @free_part 119 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a119s100)

theorem part16a119s00 : Part 16 119 [false,false] :=
  @combine 16 119 [false,false] (by decide) part16a119s000 part16a119s100

theorem part16a119s010 : Part 16 119 [false,true,false] :=
  @free_part 119 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a119s010)

theorem part16a119s110 : Part 16 119 [true,true,false] :=
  @free_part 119 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a119s110)

theorem part16a119s10 : Part 16 119 [true,false] :=
  @combine 16 119 [true,false] (by decide) part16a119s010 part16a119s110

theorem part16a119s0 : Part 16 119 [false] :=
  @combine 16 119 [false] (by decide) part16a119s00 part16a119s10

theorem part16a119s001 : Part 16 119 [false,false,true] :=
  @free_part 119 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a119s001)

theorem part16a119s101 : Part 16 119 [true,false,true] :=
  @free_part 119 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a119s101)

theorem part16a119s01 : Part 16 119 [false,true] :=
  @combine 16 119 [false,true] (by decide) part16a119s001 part16a119s101

theorem part16a119s011 : Part 16 119 [false,true,true] :=
  @free_part 119 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a119s011)

theorem part16a119s111 : Part 16 119 [true,true,true] :=
  @free_part 119 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a119s111)

theorem part16a119s11 : Part 16 119 [true,true] :=
  @combine 16 119 [true,true] (by decide) part16a119s011 part16a119s111

theorem part16a119s1 : Part 16 119 [true] :=
  @combine 16 119 [true] (by decide) part16a119s01 part16a119s11

theorem part16a119s : Part 16 119 [] :=
  @combine 16 119 [] (by decide) part16a119s0 part16a119s1

theorem row16a119n1 : Block 16 119 1 :=
  by
    intro i hl hu
    rw [show i=119 by omega]
    exact finish part16a119s

theorem part16a120s000 : Part 16 120 [false,false,false] :=
  @free_part 120 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a120s000)

theorem part16a120s100 : Part 16 120 [true,false,false] :=
  @free_part 120 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a120s100)

theorem part16a120s00 : Part 16 120 [false,false] :=
  @combine 16 120 [false,false] (by decide) part16a120s000 part16a120s100

theorem part16a120s010 : Part 16 120 [false,true,false] :=
  @free_part 120 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a120s010)

theorem part16a120s110 : Part 16 120 [true,true,false] :=
  @free_part 120 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a120s110)

theorem part16a120s10 : Part 16 120 [true,false] :=
  @combine 16 120 [true,false] (by decide) part16a120s010 part16a120s110

theorem part16a120s0 : Part 16 120 [false] :=
  @combine 16 120 [false] (by decide) part16a120s00 part16a120s10

theorem part16a120s001 : Part 16 120 [false,false,true] :=
  @free_part 120 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a120s001)

theorem part16a120s101 : Part 16 120 [true,false,true] :=
  @free_part 120 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a120s101)

theorem part16a120s01 : Part 16 120 [false,true] :=
  @combine 16 120 [false,true] (by decide) part16a120s001 part16a120s101

theorem part16a120s011 : Part 16 120 [false,true,true] :=
  @free_part 120 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a120s011)

theorem part16a120s111 : Part 16 120 [true,true,true] :=
  @free_part 120 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a120s111)

theorem part16a120s11 : Part 16 120 [true,true] :=
  @combine 16 120 [true,true] (by decide) part16a120s011 part16a120s111

theorem part16a120s1 : Part 16 120 [true] :=
  @combine 16 120 [true] (by decide) part16a120s01 part16a120s11

theorem part16a120s : Part 16 120 [] :=
  @combine 16 120 [] (by decide) part16a120s0 part16a120s1

theorem row16a120n1 : Block 16 120 1 :=
  by
    intro i hl hu
    rw [show i=120 by omega]
    exact finish part16a120s

theorem row16a119n2 : Block 16 119 2 :=
  @merge 16 119 1 1 row16a119n1 row16a120n1

theorem part16a121s000 : Part 16 121 [false,false,false] :=
  @free_part 121 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a121s000)

theorem part16a121s100 : Part 16 121 [true,false,false] :=
  @free_part 121 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a121s100)

theorem part16a121s00 : Part 16 121 [false,false] :=
  @combine 16 121 [false,false] (by decide) part16a121s000 part16a121s100

theorem part16a121s010 : Part 16 121 [false,true,false] :=
  @free_part 121 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a121s010)

theorem part16a121s110 : Part 16 121 [true,true,false] :=
  @free_part 121 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a121s110)

theorem part16a121s10 : Part 16 121 [true,false] :=
  @combine 16 121 [true,false] (by decide) part16a121s010 part16a121s110

theorem part16a121s0 : Part 16 121 [false] :=
  @combine 16 121 [false] (by decide) part16a121s00 part16a121s10

theorem part16a121s001 : Part 16 121 [false,false,true] :=
  @free_part 121 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a121s001)

theorem part16a121s101 : Part 16 121 [true,false,true] :=
  @free_part 121 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a121s101)

theorem part16a121s01 : Part 16 121 [false,true] :=
  @combine 16 121 [false,true] (by decide) part16a121s001 part16a121s101

theorem part16a121s011 : Part 16 121 [false,true,true] :=
  @free_part 121 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a121s011)

theorem part16a121s111 : Part 16 121 [true,true,true] :=
  @free_part 121 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a121s111)

theorem part16a121s11 : Part 16 121 [true,true] :=
  @combine 16 121 [true,true] (by decide) part16a121s011 part16a121s111

theorem part16a121s1 : Part 16 121 [true] :=
  @combine 16 121 [true] (by decide) part16a121s01 part16a121s11

theorem part16a121s : Part 16 121 [] :=
  @combine 16 121 [] (by decide) part16a121s0 part16a121s1

theorem row16a121n1 : Block 16 121 1 :=
  by
    intro i hl hu
    rw [show i=121 by omega]
    exact finish part16a121s

theorem part16a122s000 : Part 16 122 [false,false,false] :=
  @free_part 122 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a122s000)

theorem part16a122s100 : Part 16 122 [true,false,false] :=
  @free_part 122 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a122s100)

theorem part16a122s00 : Part 16 122 [false,false] :=
  @combine 16 122 [false,false] (by decide) part16a122s000 part16a122s100

theorem part16a122s010 : Part 16 122 [false,true,false] :=
  @free_part 122 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a122s010)

theorem part16a122s110 : Part 16 122 [true,true,false] :=
  @free_part 122 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a122s110)

theorem part16a122s10 : Part 16 122 [true,false] :=
  @combine 16 122 [true,false] (by decide) part16a122s010 part16a122s110

theorem part16a122s0 : Part 16 122 [false] :=
  @combine 16 122 [false] (by decide) part16a122s00 part16a122s10

theorem part16a122s001 : Part 16 122 [false,false,true] :=
  @free_part 122 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a122s001)

theorem part16a122s101 : Part 16 122 [true,false,true] :=
  @free_part 122 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a122s101)

theorem part16a122s01 : Part 16 122 [false,true] :=
  @combine 16 122 [false,true] (by decide) part16a122s001 part16a122s101

theorem part16a122s011 : Part 16 122 [false,true,true] :=
  @free_part 122 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a122s011)

theorem part16a122s111 : Part 16 122 [true,true,true] :=
  @free_part 122 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a122s111)

theorem part16a122s11 : Part 16 122 [true,true] :=
  @combine 16 122 [true,true] (by decide) part16a122s011 part16a122s111

theorem part16a122s1 : Part 16 122 [true] :=
  @combine 16 122 [true] (by decide) part16a122s01 part16a122s11

theorem part16a122s : Part 16 122 [] :=
  @combine 16 122 [] (by decide) part16a122s0 part16a122s1

theorem row16a122n1 : Block 16 122 1 :=
  by
    intro i hl hu
    rw [show i=122 by omega]
    exact finish part16a122s

theorem part16a123s000 : Part 16 123 [false,false,false] :=
  @free_part 123 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a123s000)

theorem part16a123s100 : Part 16 123 [true,false,false] :=
  @free_part 123 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a123s100)

theorem part16a123s00 : Part 16 123 [false,false] :=
  @combine 16 123 [false,false] (by decide) part16a123s000 part16a123s100

theorem part16a123s010 : Part 16 123 [false,true,false] :=
  @free_part 123 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a123s010)

theorem part16a123s110 : Part 16 123 [true,true,false] :=
  @free_part 123 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a123s110)

theorem part16a123s10 : Part 16 123 [true,false] :=
  @combine 16 123 [true,false] (by decide) part16a123s010 part16a123s110

theorem part16a123s0 : Part 16 123 [false] :=
  @combine 16 123 [false] (by decide) part16a123s00 part16a123s10

theorem part16a123s001 : Part 16 123 [false,false,true] :=
  @free_part 123 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a123s001)

theorem part16a123s101 : Part 16 123 [true,false,true] :=
  @free_part 123 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a123s101)

theorem part16a123s01 : Part 16 123 [false,true] :=
  @combine 16 123 [false,true] (by decide) part16a123s001 part16a123s101

theorem part16a123s011 : Part 16 123 [false,true,true] :=
  @free_part 123 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a123s011)

theorem part16a123s111 : Part 16 123 [true,true,true] :=
  @free_part 123 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a123s111)

theorem part16a123s11 : Part 16 123 [true,true] :=
  @combine 16 123 [true,true] (by decide) part16a123s011 part16a123s111

theorem part16a123s1 : Part 16 123 [true] :=
  @combine 16 123 [true] (by decide) part16a123s01 part16a123s11

theorem part16a123s : Part 16 123 [] :=
  @combine 16 123 [] (by decide) part16a123s0 part16a123s1

theorem row16a123n1 : Block 16 123 1 :=
  by
    intro i hl hu
    rw [show i=123 by omega]
    exact finish part16a123s

theorem row16a122n2 : Block 16 122 2 :=
  @merge 16 122 1 1 row16a122n1 row16a123n1

theorem row16a121n3 : Block 16 121 3 :=
  @merge 16 121 1 2 row16a121n1 row16a122n2

theorem row16a119n5 : Block 16 119 5 :=
  @merge 16 119 2 3 row16a119n2 row16a121n3

theorem row16a115n9 : Block 16 115 9 :=
  @merge 16 115 4 5 row16a115n4 row16a119n5

theorem part16a124s000 : Part 16 124 [false,false,false] :=
  @free_part 124 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a124s000)

theorem part16a124s100 : Part 16 124 [true,false,false] :=
  @free_part 124 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a124s100)

theorem part16a124s00 : Part 16 124 [false,false] :=
  @combine 16 124 [false,false] (by decide) part16a124s000 part16a124s100

theorem part16a124s010 : Part 16 124 [false,true,false] :=
  @free_part 124 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a124s010)

theorem part16a124s110 : Part 16 124 [true,true,false] :=
  @free_part 124 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a124s110)

theorem part16a124s10 : Part 16 124 [true,false] :=
  @combine 16 124 [true,false] (by decide) part16a124s010 part16a124s110

theorem part16a124s0 : Part 16 124 [false] :=
  @combine 16 124 [false] (by decide) part16a124s00 part16a124s10

theorem part16a124s001 : Part 16 124 [false,false,true] :=
  @free_part 124 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a124s001)

theorem part16a124s101 : Part 16 124 [true,false,true] :=
  @free_part 124 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a124s101)

theorem part16a124s01 : Part 16 124 [false,true] :=
  @combine 16 124 [false,true] (by decide) part16a124s001 part16a124s101

theorem part16a124s011 : Part 16 124 [false,true,true] :=
  @free_part 124 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a124s011)

theorem part16a124s111 : Part 16 124 [true,true,true] :=
  @free_part 124 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a124s111)

theorem part16a124s11 : Part 16 124 [true,true] :=
  @combine 16 124 [true,true] (by decide) part16a124s011 part16a124s111

theorem part16a124s1 : Part 16 124 [true] :=
  @combine 16 124 [true] (by decide) part16a124s01 part16a124s11

theorem part16a124s : Part 16 124 [] :=
  @combine 16 124 [] (by decide) part16a124s0 part16a124s1

theorem row16a124n1 : Block 16 124 1 :=
  by
    intro i hl hu
    rw [show i=124 by omega]
    exact finish part16a124s

theorem part16a125s000 : Part 16 125 [false,false,false] :=
  @free_part 125 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a125s000)

theorem part16a125s100 : Part 16 125 [true,false,false] :=
  @free_part 125 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a125s100)

theorem part16a125s00 : Part 16 125 [false,false] :=
  @combine 16 125 [false,false] (by decide) part16a125s000 part16a125s100

theorem part16a125s010 : Part 16 125 [false,true,false] :=
  @free_part 125 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a125s010)

theorem part16a125s110 : Part 16 125 [true,true,false] :=
  @free_part 125 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a125s110)

theorem part16a125s10 : Part 16 125 [true,false] :=
  @combine 16 125 [true,false] (by decide) part16a125s010 part16a125s110

theorem part16a125s0 : Part 16 125 [false] :=
  @combine 16 125 [false] (by decide) part16a125s00 part16a125s10

theorem part16a125s001 : Part 16 125 [false,false,true] :=
  @free_part 125 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a125s001)

theorem part16a125s101 : Part 16 125 [true,false,true] :=
  @free_part 125 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a125s101)

theorem part16a125s01 : Part 16 125 [false,true] :=
  @combine 16 125 [false,true] (by decide) part16a125s001 part16a125s101

theorem part16a125s011 : Part 16 125 [false,true,true] :=
  @free_part 125 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a125s011)

theorem part16a125s111 : Part 16 125 [true,true,true] :=
  @free_part 125 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a125s111)

theorem part16a125s11 : Part 16 125 [true,true] :=
  @combine 16 125 [true,true] (by decide) part16a125s011 part16a125s111

theorem part16a125s1 : Part 16 125 [true] :=
  @combine 16 125 [true] (by decide) part16a125s01 part16a125s11

theorem part16a125s : Part 16 125 [] :=
  @combine 16 125 [] (by decide) part16a125s0 part16a125s1

theorem row16a125n1 : Block 16 125 1 :=
  by
    intro i hl hu
    rw [show i=125 by omega]
    exact finish part16a125s

theorem row16a124n2 : Block 16 124 2 :=
  @merge 16 124 1 1 row16a124n1 row16a125n1

theorem part16a126s000 : Part 16 126 [false,false,false] :=
  @free_part 126 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a126s000)

theorem part16a126s100 : Part 16 126 [true,false,false] :=
  @free_part 126 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a126s100)

theorem part16a126s00 : Part 16 126 [false,false] :=
  @combine 16 126 [false,false] (by decide) part16a126s000 part16a126s100

theorem part16a126s010 : Part 16 126 [false,true,false] :=
  @free_part 126 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a126s010)

theorem part16a126s110 : Part 16 126 [true,true,false] :=
  @free_part 126 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a126s110)

theorem part16a126s10 : Part 16 126 [true,false] :=
  @combine 16 126 [true,false] (by decide) part16a126s010 part16a126s110

theorem part16a126s0 : Part 16 126 [false] :=
  @combine 16 126 [false] (by decide) part16a126s00 part16a126s10

theorem part16a126s001 : Part 16 126 [false,false,true] :=
  @free_part 126 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a126s001)

theorem part16a126s101 : Part 16 126 [true,false,true] :=
  @free_part 126 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a126s101)

theorem part16a126s01 : Part 16 126 [false,true] :=
  @combine 16 126 [false,true] (by decide) part16a126s001 part16a126s101

theorem part16a126s011 : Part 16 126 [false,true,true] :=
  @free_part 126 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a126s011)

theorem part16a126s111 : Part 16 126 [true,true,true] :=
  @free_part 126 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a126s111)

theorem part16a126s11 : Part 16 126 [true,true] :=
  @combine 16 126 [true,true] (by decide) part16a126s011 part16a126s111

theorem part16a126s1 : Part 16 126 [true] :=
  @combine 16 126 [true] (by decide) part16a126s01 part16a126s11

theorem part16a126s : Part 16 126 [] :=
  @combine 16 126 [] (by decide) part16a126s0 part16a126s1

theorem row16a126n1 : Block 16 126 1 :=
  by
    intro i hl hu
    rw [show i=126 by omega]
    exact finish part16a126s

theorem part16a127s0000 : Part 16 127 [false,false,false,false] :=
  @free_part 127 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0000)

theorem part16a127s1000 : Part 16 127 [true,false,false,false] :=
  @free_part 127 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1000)

theorem part16a127s000 : Part 16 127 [false,false,false] :=
  @combine 16 127 [false,false,false] (by decide) part16a127s0000 part16a127s1000

theorem part16a127s0100 : Part 16 127 [false,true,false,false] :=
  @free_part 127 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0100)

theorem part16a127s1100 : Part 16 127 [true,true,false,false] :=
  @free_part 127 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1100)

theorem part16a127s100 : Part 16 127 [true,false,false] :=
  @combine 16 127 [true,false,false] (by decide) part16a127s0100 part16a127s1100

theorem part16a127s00 : Part 16 127 [false,false] :=
  @combine 16 127 [false,false] (by decide) part16a127s000 part16a127s100

theorem part16a127s0010 : Part 16 127 [false,false,true,false] :=
  @free_part 127 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0010)

theorem part16a127s1010 : Part 16 127 [true,false,true,false] :=
  @free_part 127 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1010)

theorem part16a127s010 : Part 16 127 [false,true,false] :=
  @combine 16 127 [false,true,false] (by decide) part16a127s0010 part16a127s1010

theorem part16a127s0110 : Part 16 127 [false,true,true,false] :=
  @free_part 127 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0110)

theorem part16a127s1110 : Part 16 127 [true,true,true,false] :=
  @free_part 127 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1110)

theorem part16a127s110 : Part 16 127 [true,true,false] :=
  @combine 16 127 [true,true,false] (by decide) part16a127s0110 part16a127s1110

theorem part16a127s10 : Part 16 127 [true,false] :=
  @combine 16 127 [true,false] (by decide) part16a127s010 part16a127s110

theorem part16a127s0 : Part 16 127 [false] :=
  @combine 16 127 [false] (by decide) part16a127s00 part16a127s10

theorem part16a127s0001 : Part 16 127 [false,false,false,true] :=
  @free_part 127 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0001)

theorem part16a127s1001 : Part 16 127 [true,false,false,true] :=
  @free_part 127 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1001)

theorem part16a127s001 : Part 16 127 [false,false,true] :=
  @combine 16 127 [false,false,true] (by decide) part16a127s0001 part16a127s1001

theorem part16a127s0101 : Part 16 127 [false,true,false,true] :=
  @free_part 127 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0101)

theorem part16a127s1101 : Part 16 127 [true,true,false,true] :=
  @free_part 127 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1101)

theorem part16a127s101 : Part 16 127 [true,false,true] :=
  @combine 16 127 [true,false,true] (by decide) part16a127s0101 part16a127s1101

theorem part16a127s01 : Part 16 127 [false,true] :=
  @combine 16 127 [false,true] (by decide) part16a127s001 part16a127s101

theorem part16a127s0011 : Part 16 127 [false,false,true,true] :=
  @free_part 127 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0011)

theorem part16a127s1011 : Part 16 127 [true,false,true,true] :=
  @free_part 127 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1011)

theorem part16a127s011 : Part 16 127 [false,true,true] :=
  @combine 16 127 [false,true,true] (by decide) part16a127s0011 part16a127s1011

theorem part16a127s0111 : Part 16 127 [false,true,true,true] :=
  @free_part 127 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s0111)

theorem part16a127s1111 : Part 16 127 [true,true,true,true] :=
  @free_part 127 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a127s1111)

theorem part16a127s111 : Part 16 127 [true,true,true] :=
  @combine 16 127 [true,true,true] (by decide) part16a127s0111 part16a127s1111

theorem part16a127s11 : Part 16 127 [true,true] :=
  @combine 16 127 [true,true] (by decide) part16a127s011 part16a127s111

theorem part16a127s1 : Part 16 127 [true] :=
  @combine 16 127 [true] (by decide) part16a127s01 part16a127s11

theorem part16a127s : Part 16 127 [] :=
  @combine 16 127 [] (by decide) part16a127s0 part16a127s1

theorem row16a127n1 : Block 16 127 1 :=
  by
    intro i hl hu
    rw [show i=127 by omega]
    exact finish part16a127s

theorem row16a126n2 : Block 16 126 2 :=
  @merge 16 126 1 1 row16a126n1 row16a127n1

theorem row16a124n4 : Block 16 124 4 :=
  @merge 16 124 2 2 row16a124n2 row16a126n2

theorem part16a128s0000 : Part 16 128 [false,false,false,false] :=
  @free_part 128 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0000)

theorem part16a128s1000 : Part 16 128 [true,false,false,false] :=
  @free_part 128 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1000)

theorem part16a128s000 : Part 16 128 [false,false,false] :=
  @combine 16 128 [false,false,false] (by decide) part16a128s0000 part16a128s1000

theorem part16a128s0100 : Part 16 128 [false,true,false,false] :=
  @free_part 128 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0100)

theorem part16a128s1100 : Part 16 128 [true,true,false,false] :=
  @free_part 128 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1100)

theorem part16a128s100 : Part 16 128 [true,false,false] :=
  @combine 16 128 [true,false,false] (by decide) part16a128s0100 part16a128s1100

theorem part16a128s00 : Part 16 128 [false,false] :=
  @combine 16 128 [false,false] (by decide) part16a128s000 part16a128s100

theorem part16a128s0010 : Part 16 128 [false,false,true,false] :=
  @free_part 128 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0010)

theorem part16a128s1010 : Part 16 128 [true,false,true,false] :=
  @free_part 128 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1010)

theorem part16a128s010 : Part 16 128 [false,true,false] :=
  @combine 16 128 [false,true,false] (by decide) part16a128s0010 part16a128s1010

theorem part16a128s0110 : Part 16 128 [false,true,true,false] :=
  @free_part 128 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0110)

theorem part16a128s1110 : Part 16 128 [true,true,true,false] :=
  @free_part 128 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1110)

theorem part16a128s110 : Part 16 128 [true,true,false] :=
  @combine 16 128 [true,true,false] (by decide) part16a128s0110 part16a128s1110

theorem part16a128s10 : Part 16 128 [true,false] :=
  @combine 16 128 [true,false] (by decide) part16a128s010 part16a128s110

theorem part16a128s0 : Part 16 128 [false] :=
  @combine 16 128 [false] (by decide) part16a128s00 part16a128s10

theorem part16a128s0001 : Part 16 128 [false,false,false,true] :=
  @free_part 128 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0001)

theorem part16a128s1001 : Part 16 128 [true,false,false,true] :=
  @free_part 128 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1001)

theorem part16a128s001 : Part 16 128 [false,false,true] :=
  @combine 16 128 [false,false,true] (by decide) part16a128s0001 part16a128s1001

theorem part16a128s0101 : Part 16 128 [false,true,false,true] :=
  @free_part 128 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0101)

theorem part16a128s1101 : Part 16 128 [true,true,false,true] :=
  @free_part 128 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1101)

theorem part16a128s101 : Part 16 128 [true,false,true] :=
  @combine 16 128 [true,false,true] (by decide) part16a128s0101 part16a128s1101

theorem part16a128s01 : Part 16 128 [false,true] :=
  @combine 16 128 [false,true] (by decide) part16a128s001 part16a128s101

theorem part16a128s0011 : Part 16 128 [false,false,true,true] :=
  @free_part 128 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0011)

theorem part16a128s1011 : Part 16 128 [true,false,true,true] :=
  @free_part 128 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1011)

theorem part16a128s011 : Part 16 128 [false,true,true] :=
  @combine 16 128 [false,true,true] (by decide) part16a128s0011 part16a128s1011

theorem part16a128s0111 : Part 16 128 [false,true,true,true] :=
  @free_part 128 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s0111)

theorem part16a128s1111 : Part 16 128 [true,true,true,true] :=
  @free_part 128 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a128s1111)

theorem part16a128s111 : Part 16 128 [true,true,true] :=
  @combine 16 128 [true,true,true] (by decide) part16a128s0111 part16a128s1111

theorem part16a128s11 : Part 16 128 [true,true] :=
  @combine 16 128 [true,true] (by decide) part16a128s011 part16a128s111

theorem part16a128s1 : Part 16 128 [true] :=
  @combine 16 128 [true] (by decide) part16a128s01 part16a128s11

theorem part16a128s : Part 16 128 [] :=
  @combine 16 128 [] (by decide) part16a128s0 part16a128s1

theorem row16a128n1 : Block 16 128 1 :=
  by
    intro i hl hu
    rw [show i=128 by omega]
    exact finish part16a128s

theorem part16a129s0000 : Part 16 129 [false,false,false,false] :=
  @free_part 129 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0000)

theorem part16a129s1000 : Part 16 129 [true,false,false,false] :=
  @free_part 129 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1000)

theorem part16a129s000 : Part 16 129 [false,false,false] :=
  @combine 16 129 [false,false,false] (by decide) part16a129s0000 part16a129s1000

theorem part16a129s0100 : Part 16 129 [false,true,false,false] :=
  @free_part 129 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0100)

theorem part16a129s1100 : Part 16 129 [true,true,false,false] :=
  @free_part 129 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1100)

theorem part16a129s100 : Part 16 129 [true,false,false] :=
  @combine 16 129 [true,false,false] (by decide) part16a129s0100 part16a129s1100

theorem part16a129s00 : Part 16 129 [false,false] :=
  @combine 16 129 [false,false] (by decide) part16a129s000 part16a129s100

theorem part16a129s0010 : Part 16 129 [false,false,true,false] :=
  @free_part 129 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0010)

theorem part16a129s1010 : Part 16 129 [true,false,true,false] :=
  @free_part 129 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1010)

theorem part16a129s010 : Part 16 129 [false,true,false] :=
  @combine 16 129 [false,true,false] (by decide) part16a129s0010 part16a129s1010

theorem part16a129s0110 : Part 16 129 [false,true,true,false] :=
  @free_part 129 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0110)

theorem part16a129s1110 : Part 16 129 [true,true,true,false] :=
  @free_part 129 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1110)

theorem part16a129s110 : Part 16 129 [true,true,false] :=
  @combine 16 129 [true,true,false] (by decide) part16a129s0110 part16a129s1110

theorem part16a129s10 : Part 16 129 [true,false] :=
  @combine 16 129 [true,false] (by decide) part16a129s010 part16a129s110

theorem part16a129s0 : Part 16 129 [false] :=
  @combine 16 129 [false] (by decide) part16a129s00 part16a129s10

theorem part16a129s0001 : Part 16 129 [false,false,false,true] :=
  @free_part 129 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0001)

theorem part16a129s1001 : Part 16 129 [true,false,false,true] :=
  @free_part 129 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1001)

theorem part16a129s001 : Part 16 129 [false,false,true] :=
  @combine 16 129 [false,false,true] (by decide) part16a129s0001 part16a129s1001

theorem part16a129s0101 : Part 16 129 [false,true,false,true] :=
  @free_part 129 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0101)

theorem part16a129s1101 : Part 16 129 [true,true,false,true] :=
  @free_part 129 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1101)

theorem part16a129s101 : Part 16 129 [true,false,true] :=
  @combine 16 129 [true,false,true] (by decide) part16a129s0101 part16a129s1101

theorem part16a129s01 : Part 16 129 [false,true] :=
  @combine 16 129 [false,true] (by decide) part16a129s001 part16a129s101

theorem part16a129s0011 : Part 16 129 [false,false,true,true] :=
  @free_part 129 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0011)

theorem part16a129s1011 : Part 16 129 [true,false,true,true] :=
  @free_part 129 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1011)

theorem part16a129s011 : Part 16 129 [false,true,true] :=
  @combine 16 129 [false,true,true] (by decide) part16a129s0011 part16a129s1011

theorem part16a129s0111 : Part 16 129 [false,true,true,true] :=
  @free_part 129 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s0111)

theorem part16a129s1111 : Part 16 129 [true,true,true,true] :=
  @free_part 129 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a129s1111)

theorem part16a129s111 : Part 16 129 [true,true,true] :=
  @combine 16 129 [true,true,true] (by decide) part16a129s0111 part16a129s1111

theorem part16a129s11 : Part 16 129 [true,true] :=
  @combine 16 129 [true,true] (by decide) part16a129s011 part16a129s111

theorem part16a129s1 : Part 16 129 [true] :=
  @combine 16 129 [true] (by decide) part16a129s01 part16a129s11

theorem part16a129s : Part 16 129 [] :=
  @combine 16 129 [] (by decide) part16a129s0 part16a129s1

theorem row16a129n1 : Block 16 129 1 :=
  by
    intro i hl hu
    rw [show i=129 by omega]
    exact finish part16a129s

theorem row16a128n2 : Block 16 128 2 :=
  @merge 16 128 1 1 row16a128n1 row16a129n1

theorem part16a130s0000 : Part 16 130 [false,false,false,false] :=
  @free_part 130 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0000)

theorem part16a130s1000 : Part 16 130 [true,false,false,false] :=
  @free_part 130 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1000)

theorem part16a130s000 : Part 16 130 [false,false,false] :=
  @combine 16 130 [false,false,false] (by decide) part16a130s0000 part16a130s1000

theorem part16a130s0100 : Part 16 130 [false,true,false,false] :=
  @free_part 130 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0100)

theorem part16a130s1100 : Part 16 130 [true,true,false,false] :=
  @free_part 130 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1100)

theorem part16a130s100 : Part 16 130 [true,false,false] :=
  @combine 16 130 [true,false,false] (by decide) part16a130s0100 part16a130s1100

theorem part16a130s00 : Part 16 130 [false,false] :=
  @combine 16 130 [false,false] (by decide) part16a130s000 part16a130s100

theorem part16a130s0010 : Part 16 130 [false,false,true,false] :=
  @free_part 130 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0010)

theorem part16a130s1010 : Part 16 130 [true,false,true,false] :=
  @free_part 130 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1010)

theorem part16a130s010 : Part 16 130 [false,true,false] :=
  @combine 16 130 [false,true,false] (by decide) part16a130s0010 part16a130s1010

theorem part16a130s0110 : Part 16 130 [false,true,true,false] :=
  @free_part 130 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0110)

theorem part16a130s1110 : Part 16 130 [true,true,true,false] :=
  @free_part 130 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1110)

theorem part16a130s110 : Part 16 130 [true,true,false] :=
  @combine 16 130 [true,true,false] (by decide) part16a130s0110 part16a130s1110

theorem part16a130s10 : Part 16 130 [true,false] :=
  @combine 16 130 [true,false] (by decide) part16a130s010 part16a130s110

theorem part16a130s0 : Part 16 130 [false] :=
  @combine 16 130 [false] (by decide) part16a130s00 part16a130s10

theorem part16a130s0001 : Part 16 130 [false,false,false,true] :=
  @free_part 130 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0001)

theorem part16a130s1001 : Part 16 130 [true,false,false,true] :=
  @free_part 130 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1001)

theorem part16a130s001 : Part 16 130 [false,false,true] :=
  @combine 16 130 [false,false,true] (by decide) part16a130s0001 part16a130s1001

theorem part16a130s0101 : Part 16 130 [false,true,false,true] :=
  @free_part 130 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0101)

theorem part16a130s1101 : Part 16 130 [true,true,false,true] :=
  @free_part 130 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1101)

theorem part16a130s101 : Part 16 130 [true,false,true] :=
  @combine 16 130 [true,false,true] (by decide) part16a130s0101 part16a130s1101

theorem part16a130s01 : Part 16 130 [false,true] :=
  @combine 16 130 [false,true] (by decide) part16a130s001 part16a130s101

theorem part16a130s0011 : Part 16 130 [false,false,true,true] :=
  @free_part 130 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0011)

theorem part16a130s1011 : Part 16 130 [true,false,true,true] :=
  @free_part 130 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1011)

theorem part16a130s011 : Part 16 130 [false,true,true] :=
  @combine 16 130 [false,true,true] (by decide) part16a130s0011 part16a130s1011

theorem part16a130s0111 : Part 16 130 [false,true,true,true] :=
  @free_part 130 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s0111)

theorem part16a130s1111 : Part 16 130 [true,true,true,true] :=
  @free_part 130 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a130s1111)

theorem part16a130s111 : Part 16 130 [true,true,true] :=
  @combine 16 130 [true,true,true] (by decide) part16a130s0111 part16a130s1111

theorem part16a130s11 : Part 16 130 [true,true] :=
  @combine 16 130 [true,true] (by decide) part16a130s011 part16a130s111

theorem part16a130s1 : Part 16 130 [true] :=
  @combine 16 130 [true] (by decide) part16a130s01 part16a130s11

theorem part16a130s : Part 16 130 [] :=
  @combine 16 130 [] (by decide) part16a130s0 part16a130s1

theorem row16a130n1 : Block 16 130 1 :=
  by
    intro i hl hu
    rw [show i=130 by omega]
    exact finish part16a130s

theorem part16a131s0000 : Part 16 131 [false,false,false,false] :=
  @free_part 131 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0000)

theorem part16a131s1000 : Part 16 131 [true,false,false,false] :=
  @free_part 131 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1000)

theorem part16a131s000 : Part 16 131 [false,false,false] :=
  @combine 16 131 [false,false,false] (by decide) part16a131s0000 part16a131s1000

theorem part16a131s0100 : Part 16 131 [false,true,false,false] :=
  @free_part 131 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0100)

theorem part16a131s1100 : Part 16 131 [true,true,false,false] :=
  @free_part 131 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1100)

theorem part16a131s100 : Part 16 131 [true,false,false] :=
  @combine 16 131 [true,false,false] (by decide) part16a131s0100 part16a131s1100

theorem part16a131s00 : Part 16 131 [false,false] :=
  @combine 16 131 [false,false] (by decide) part16a131s000 part16a131s100

theorem part16a131s0010 : Part 16 131 [false,false,true,false] :=
  @free_part 131 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0010)

theorem part16a131s1010 : Part 16 131 [true,false,true,false] :=
  @free_part 131 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1010)

theorem part16a131s010 : Part 16 131 [false,true,false] :=
  @combine 16 131 [false,true,false] (by decide) part16a131s0010 part16a131s1010

theorem part16a131s0110 : Part 16 131 [false,true,true,false] :=
  @free_part 131 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0110)

theorem part16a131s1110 : Part 16 131 [true,true,true,false] :=
  @free_part 131 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1110)

theorem part16a131s110 : Part 16 131 [true,true,false] :=
  @combine 16 131 [true,true,false] (by decide) part16a131s0110 part16a131s1110

theorem part16a131s10 : Part 16 131 [true,false] :=
  @combine 16 131 [true,false] (by decide) part16a131s010 part16a131s110

theorem part16a131s0 : Part 16 131 [false] :=
  @combine 16 131 [false] (by decide) part16a131s00 part16a131s10

theorem part16a131s0001 : Part 16 131 [false,false,false,true] :=
  @free_part 131 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0001)

theorem part16a131s1001 : Part 16 131 [true,false,false,true] :=
  @free_part 131 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1001)

theorem part16a131s001 : Part 16 131 [false,false,true] :=
  @combine 16 131 [false,false,true] (by decide) part16a131s0001 part16a131s1001

theorem part16a131s0101 : Part 16 131 [false,true,false,true] :=
  @free_part 131 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0101)

theorem part16a131s1101 : Part 16 131 [true,true,false,true] :=
  @free_part 131 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1101)

theorem part16a131s101 : Part 16 131 [true,false,true] :=
  @combine 16 131 [true,false,true] (by decide) part16a131s0101 part16a131s1101

theorem part16a131s01 : Part 16 131 [false,true] :=
  @combine 16 131 [false,true] (by decide) part16a131s001 part16a131s101

theorem part16a131s0011 : Part 16 131 [false,false,true,true] :=
  @free_part 131 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0011)

theorem part16a131s1011 : Part 16 131 [true,false,true,true] :=
  @free_part 131 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1011)

theorem part16a131s011 : Part 16 131 [false,true,true] :=
  @combine 16 131 [false,true,true] (by decide) part16a131s0011 part16a131s1011

theorem part16a131s0111 : Part 16 131 [false,true,true,true] :=
  @free_part 131 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s0111)

theorem part16a131s1111 : Part 16 131 [true,true,true,true] :=
  @free_part 131 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a131s1111)

theorem part16a131s111 : Part 16 131 [true,true,true] :=
  @combine 16 131 [true,true,true] (by decide) part16a131s0111 part16a131s1111

theorem part16a131s11 : Part 16 131 [true,true] :=
  @combine 16 131 [true,true] (by decide) part16a131s011 part16a131s111

theorem part16a131s1 : Part 16 131 [true] :=
  @combine 16 131 [true] (by decide) part16a131s01 part16a131s11

theorem part16a131s : Part 16 131 [] :=
  @combine 16 131 [] (by decide) part16a131s0 part16a131s1

theorem row16a131n1 : Block 16 131 1 :=
  by
    intro i hl hu
    rw [show i=131 by omega]
    exact finish part16a131s

theorem part16a132s0000 : Part 16 132 [false,false,false,false] :=
  @free_part 132 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0000)

theorem part16a132s1000 : Part 16 132 [true,false,false,false] :=
  @free_part 132 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1000)

theorem part16a132s000 : Part 16 132 [false,false,false] :=
  @combine 16 132 [false,false,false] (by decide) part16a132s0000 part16a132s1000

theorem part16a132s0100 : Part 16 132 [false,true,false,false] :=
  @free_part 132 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0100)

theorem part16a132s1100 : Part 16 132 [true,true,false,false] :=
  @free_part 132 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1100)

theorem part16a132s100 : Part 16 132 [true,false,false] :=
  @combine 16 132 [true,false,false] (by decide) part16a132s0100 part16a132s1100

theorem part16a132s00 : Part 16 132 [false,false] :=
  @combine 16 132 [false,false] (by decide) part16a132s000 part16a132s100

theorem part16a132s0010 : Part 16 132 [false,false,true,false] :=
  @free_part 132 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0010)

theorem part16a132s1010 : Part 16 132 [true,false,true,false] :=
  @free_part 132 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1010)

theorem part16a132s010 : Part 16 132 [false,true,false] :=
  @combine 16 132 [false,true,false] (by decide) part16a132s0010 part16a132s1010

theorem part16a132s0110 : Part 16 132 [false,true,true,false] :=
  @free_part 132 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0110)

theorem part16a132s1110 : Part 16 132 [true,true,true,false] :=
  @free_part 132 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1110)

theorem part16a132s110 : Part 16 132 [true,true,false] :=
  @combine 16 132 [true,true,false] (by decide) part16a132s0110 part16a132s1110

theorem part16a132s10 : Part 16 132 [true,false] :=
  @combine 16 132 [true,false] (by decide) part16a132s010 part16a132s110

theorem part16a132s0 : Part 16 132 [false] :=
  @combine 16 132 [false] (by decide) part16a132s00 part16a132s10

theorem part16a132s0001 : Part 16 132 [false,false,false,true] :=
  @free_part 132 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0001)

theorem part16a132s1001 : Part 16 132 [true,false,false,true] :=
  @free_part 132 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1001)

theorem part16a132s001 : Part 16 132 [false,false,true] :=
  @combine 16 132 [false,false,true] (by decide) part16a132s0001 part16a132s1001

theorem part16a132s0101 : Part 16 132 [false,true,false,true] :=
  @free_part 132 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0101)

theorem part16a132s1101 : Part 16 132 [true,true,false,true] :=
  @free_part 132 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1101)

theorem part16a132s101 : Part 16 132 [true,false,true] :=
  @combine 16 132 [true,false,true] (by decide) part16a132s0101 part16a132s1101

theorem part16a132s01 : Part 16 132 [false,true] :=
  @combine 16 132 [false,true] (by decide) part16a132s001 part16a132s101

theorem part16a132s0011 : Part 16 132 [false,false,true,true] :=
  @free_part 132 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0011)

theorem part16a132s1011 : Part 16 132 [true,false,true,true] :=
  @free_part 132 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1011)

theorem part16a132s011 : Part 16 132 [false,true,true] :=
  @combine 16 132 [false,true,true] (by decide) part16a132s0011 part16a132s1011

theorem part16a132s0111 : Part 16 132 [false,true,true,true] :=
  @free_part 132 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s0111)

theorem part16a132s1111 : Part 16 132 [true,true,true,true] :=
  @free_part 132 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a132s1111)

theorem part16a132s111 : Part 16 132 [true,true,true] :=
  @combine 16 132 [true,true,true] (by decide) part16a132s0111 part16a132s1111

theorem part16a132s11 : Part 16 132 [true,true] :=
  @combine 16 132 [true,true] (by decide) part16a132s011 part16a132s111

theorem part16a132s1 : Part 16 132 [true] :=
  @combine 16 132 [true] (by decide) part16a132s01 part16a132s11

theorem part16a132s : Part 16 132 [] :=
  @combine 16 132 [] (by decide) part16a132s0 part16a132s1

theorem row16a132n1 : Block 16 132 1 :=
  by
    intro i hl hu
    rw [show i=132 by omega]
    exact finish part16a132s

theorem row16a131n2 : Block 16 131 2 :=
  @merge 16 131 1 1 row16a131n1 row16a132n1

theorem row16a130n3 : Block 16 130 3 :=
  @merge 16 130 1 2 row16a130n1 row16a131n2

theorem row16a128n5 : Block 16 128 5 :=
  @merge 16 128 2 3 row16a128n2 row16a130n3

theorem row16a124n9 : Block 16 124 9 :=
  @merge 16 124 4 5 row16a124n4 row16a128n5

theorem part16a133s0000 : Part 16 133 [false,false,false,false] :=
  @free_part 133 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0000)

theorem part16a133s1000 : Part 16 133 [true,false,false,false] :=
  @free_part 133 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1000)

theorem part16a133s000 : Part 16 133 [false,false,false] :=
  @combine 16 133 [false,false,false] (by decide) part16a133s0000 part16a133s1000

theorem part16a133s0100 : Part 16 133 [false,true,false,false] :=
  @free_part 133 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0100)

theorem part16a133s1100 : Part 16 133 [true,true,false,false] :=
  @free_part 133 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1100)

theorem part16a133s100 : Part 16 133 [true,false,false] :=
  @combine 16 133 [true,false,false] (by decide) part16a133s0100 part16a133s1100

theorem part16a133s00 : Part 16 133 [false,false] :=
  @combine 16 133 [false,false] (by decide) part16a133s000 part16a133s100

theorem part16a133s0010 : Part 16 133 [false,false,true,false] :=
  @free_part 133 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0010)

theorem part16a133s1010 : Part 16 133 [true,false,true,false] :=
  @free_part 133 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1010)

theorem part16a133s010 : Part 16 133 [false,true,false] :=
  @combine 16 133 [false,true,false] (by decide) part16a133s0010 part16a133s1010

theorem part16a133s0110 : Part 16 133 [false,true,true,false] :=
  @free_part 133 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0110)

theorem part16a133s1110 : Part 16 133 [true,true,true,false] :=
  @free_part 133 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1110)

theorem part16a133s110 : Part 16 133 [true,true,false] :=
  @combine 16 133 [true,true,false] (by decide) part16a133s0110 part16a133s1110

theorem part16a133s10 : Part 16 133 [true,false] :=
  @combine 16 133 [true,false] (by decide) part16a133s010 part16a133s110

theorem part16a133s0 : Part 16 133 [false] :=
  @combine 16 133 [false] (by decide) part16a133s00 part16a133s10

theorem part16a133s0001 : Part 16 133 [false,false,false,true] :=
  @free_part 133 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0001)

theorem part16a133s1001 : Part 16 133 [true,false,false,true] :=
  @free_part 133 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1001)

theorem part16a133s001 : Part 16 133 [false,false,true] :=
  @combine 16 133 [false,false,true] (by decide) part16a133s0001 part16a133s1001

theorem part16a133s0101 : Part 16 133 [false,true,false,true] :=
  @free_part 133 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0101)

theorem part16a133s1101 : Part 16 133 [true,true,false,true] :=
  @free_part 133 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1101)

theorem part16a133s101 : Part 16 133 [true,false,true] :=
  @combine 16 133 [true,false,true] (by decide) part16a133s0101 part16a133s1101

theorem part16a133s01 : Part 16 133 [false,true] :=
  @combine 16 133 [false,true] (by decide) part16a133s001 part16a133s101

theorem part16a133s0011 : Part 16 133 [false,false,true,true] :=
  @free_part 133 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0011)

theorem part16a133s1011 : Part 16 133 [true,false,true,true] :=
  @free_part 133 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1011)

theorem part16a133s011 : Part 16 133 [false,true,true] :=
  @combine 16 133 [false,true,true] (by decide) part16a133s0011 part16a133s1011

theorem part16a133s0111 : Part 16 133 [false,true,true,true] :=
  @free_part 133 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s0111)

theorem part16a133s1111 : Part 16 133 [true,true,true,true] :=
  @free_part 133 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a133s1111)

theorem part16a133s111 : Part 16 133 [true,true,true] :=
  @combine 16 133 [true,true,true] (by decide) part16a133s0111 part16a133s1111

theorem part16a133s11 : Part 16 133 [true,true] :=
  @combine 16 133 [true,true] (by decide) part16a133s011 part16a133s111

theorem part16a133s1 : Part 16 133 [true] :=
  @combine 16 133 [true] (by decide) part16a133s01 part16a133s11

theorem part16a133s : Part 16 133 [] :=
  @combine 16 133 [] (by decide) part16a133s0 part16a133s1

theorem row16a133n1 : Block 16 133 1 :=
  by
    intro i hl hu
    rw [show i=133 by omega]
    exact finish part16a133s

theorem part16a134s0000 : Part 16 134 [false,false,false,false] :=
  @free_part 134 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0000)

theorem part16a134s1000 : Part 16 134 [true,false,false,false] :=
  @free_part 134 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1000)

theorem part16a134s000 : Part 16 134 [false,false,false] :=
  @combine 16 134 [false,false,false] (by decide) part16a134s0000 part16a134s1000

theorem part16a134s0100 : Part 16 134 [false,true,false,false] :=
  @free_part 134 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0100)

theorem part16a134s1100 : Part 16 134 [true,true,false,false] :=
  @free_part 134 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1100)

theorem part16a134s100 : Part 16 134 [true,false,false] :=
  @combine 16 134 [true,false,false] (by decide) part16a134s0100 part16a134s1100

theorem part16a134s00 : Part 16 134 [false,false] :=
  @combine 16 134 [false,false] (by decide) part16a134s000 part16a134s100

theorem part16a134s0010 : Part 16 134 [false,false,true,false] :=
  @free_part 134 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0010)

theorem part16a134s1010 : Part 16 134 [true,false,true,false] :=
  @free_part 134 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1010)

theorem part16a134s010 : Part 16 134 [false,true,false] :=
  @combine 16 134 [false,true,false] (by decide) part16a134s0010 part16a134s1010

theorem part16a134s0110 : Part 16 134 [false,true,true,false] :=
  @free_part 134 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0110)

theorem part16a134s1110 : Part 16 134 [true,true,true,false] :=
  @free_part 134 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1110)

theorem part16a134s110 : Part 16 134 [true,true,false] :=
  @combine 16 134 [true,true,false] (by decide) part16a134s0110 part16a134s1110

theorem part16a134s10 : Part 16 134 [true,false] :=
  @combine 16 134 [true,false] (by decide) part16a134s010 part16a134s110

theorem part16a134s0 : Part 16 134 [false] :=
  @combine 16 134 [false] (by decide) part16a134s00 part16a134s10

theorem part16a134s0001 : Part 16 134 [false,false,false,true] :=
  @free_part 134 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0001)

theorem part16a134s1001 : Part 16 134 [true,false,false,true] :=
  @free_part 134 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1001)

theorem part16a134s001 : Part 16 134 [false,false,true] :=
  @combine 16 134 [false,false,true] (by decide) part16a134s0001 part16a134s1001

theorem part16a134s0101 : Part 16 134 [false,true,false,true] :=
  @free_part 134 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0101)

theorem part16a134s1101 : Part 16 134 [true,true,false,true] :=
  @free_part 134 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1101)

theorem part16a134s101 : Part 16 134 [true,false,true] :=
  @combine 16 134 [true,false,true] (by decide) part16a134s0101 part16a134s1101

theorem part16a134s01 : Part 16 134 [false,true] :=
  @combine 16 134 [false,true] (by decide) part16a134s001 part16a134s101

theorem part16a134s0011 : Part 16 134 [false,false,true,true] :=
  @free_part 134 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0011)

theorem part16a134s1011 : Part 16 134 [true,false,true,true] :=
  @free_part 134 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1011)

theorem part16a134s011 : Part 16 134 [false,true,true] :=
  @combine 16 134 [false,true,true] (by decide) part16a134s0011 part16a134s1011

theorem part16a134s0111 : Part 16 134 [false,true,true,true] :=
  @free_part 134 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s0111)

theorem part16a134s1111 : Part 16 134 [true,true,true,true] :=
  @free_part 134 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a134s1111)

theorem part16a134s111 : Part 16 134 [true,true,true] :=
  @combine 16 134 [true,true,true] (by decide) part16a134s0111 part16a134s1111

theorem part16a134s11 : Part 16 134 [true,true] :=
  @combine 16 134 [true,true] (by decide) part16a134s011 part16a134s111

theorem part16a134s1 : Part 16 134 [true] :=
  @combine 16 134 [true] (by decide) part16a134s01 part16a134s11

theorem part16a134s : Part 16 134 [] :=
  @combine 16 134 [] (by decide) part16a134s0 part16a134s1

theorem row16a134n1 : Block 16 134 1 :=
  by
    intro i hl hu
    rw [show i=134 by omega]
    exact finish part16a134s

theorem row16a133n2 : Block 16 133 2 :=
  @merge 16 133 1 1 row16a133n1 row16a134n1

theorem part16a135s0000 : Part 16 135 [false,false,false,false] :=
  @free_part 135 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0000)

theorem part16a135s1000 : Part 16 135 [true,false,false,false] :=
  @free_part 135 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1000)

theorem part16a135s000 : Part 16 135 [false,false,false] :=
  @combine 16 135 [false,false,false] (by decide) part16a135s0000 part16a135s1000

theorem part16a135s0100 : Part 16 135 [false,true,false,false] :=
  @free_part 135 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0100)

theorem part16a135s1100 : Part 16 135 [true,true,false,false] :=
  @free_part 135 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1100)

theorem part16a135s100 : Part 16 135 [true,false,false] :=
  @combine 16 135 [true,false,false] (by decide) part16a135s0100 part16a135s1100

theorem part16a135s00 : Part 16 135 [false,false] :=
  @combine 16 135 [false,false] (by decide) part16a135s000 part16a135s100

theorem part16a135s0010 : Part 16 135 [false,false,true,false] :=
  @free_part 135 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0010)

theorem part16a135s1010 : Part 16 135 [true,false,true,false] :=
  @free_part 135 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1010)

theorem part16a135s010 : Part 16 135 [false,true,false] :=
  @combine 16 135 [false,true,false] (by decide) part16a135s0010 part16a135s1010

theorem part16a135s0110 : Part 16 135 [false,true,true,false] :=
  @free_part 135 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0110)

theorem part16a135s1110 : Part 16 135 [true,true,true,false] :=
  @free_part 135 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1110)

theorem part16a135s110 : Part 16 135 [true,true,false] :=
  @combine 16 135 [true,true,false] (by decide) part16a135s0110 part16a135s1110

theorem part16a135s10 : Part 16 135 [true,false] :=
  @combine 16 135 [true,false] (by decide) part16a135s010 part16a135s110

theorem part16a135s0 : Part 16 135 [false] :=
  @combine 16 135 [false] (by decide) part16a135s00 part16a135s10

theorem part16a135s0001 : Part 16 135 [false,false,false,true] :=
  @free_part 135 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0001)

theorem part16a135s1001 : Part 16 135 [true,false,false,true] :=
  @free_part 135 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1001)

theorem part16a135s001 : Part 16 135 [false,false,true] :=
  @combine 16 135 [false,false,true] (by decide) part16a135s0001 part16a135s1001

theorem part16a135s0101 : Part 16 135 [false,true,false,true] :=
  @free_part 135 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0101)

theorem part16a135s1101 : Part 16 135 [true,true,false,true] :=
  @free_part 135 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1101)

theorem part16a135s101 : Part 16 135 [true,false,true] :=
  @combine 16 135 [true,false,true] (by decide) part16a135s0101 part16a135s1101

theorem part16a135s01 : Part 16 135 [false,true] :=
  @combine 16 135 [false,true] (by decide) part16a135s001 part16a135s101

theorem part16a135s0011 : Part 16 135 [false,false,true,true] :=
  @free_part 135 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0011)

theorem part16a135s1011 : Part 16 135 [true,false,true,true] :=
  @free_part 135 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1011)

theorem part16a135s011 : Part 16 135 [false,true,true] :=
  @combine 16 135 [false,true,true] (by decide) part16a135s0011 part16a135s1011

theorem part16a135s0111 : Part 16 135 [false,true,true,true] :=
  @free_part 135 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s0111)

theorem part16a135s1111 : Part 16 135 [true,true,true,true] :=
  @free_part 135 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a135s1111)

theorem part16a135s111 : Part 16 135 [true,true,true] :=
  @combine 16 135 [true,true,true] (by decide) part16a135s0111 part16a135s1111

theorem part16a135s11 : Part 16 135 [true,true] :=
  @combine 16 135 [true,true] (by decide) part16a135s011 part16a135s111

theorem part16a135s1 : Part 16 135 [true] :=
  @combine 16 135 [true] (by decide) part16a135s01 part16a135s11

theorem part16a135s : Part 16 135 [] :=
  @combine 16 135 [] (by decide) part16a135s0 part16a135s1

theorem row16a135n1 : Block 16 135 1 :=
  by
    intro i hl hu
    rw [show i=135 by omega]
    exact finish part16a135s

theorem part16a136s0000 : Part 16 136 [false,false,false,false] :=
  @free_part 136 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0000)

theorem part16a136s1000 : Part 16 136 [true,false,false,false] :=
  @free_part 136 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1000)

theorem part16a136s000 : Part 16 136 [false,false,false] :=
  @combine 16 136 [false,false,false] (by decide) part16a136s0000 part16a136s1000

theorem part16a136s0100 : Part 16 136 [false,true,false,false] :=
  @free_part 136 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0100)

theorem part16a136s1100 : Part 16 136 [true,true,false,false] :=
  @free_part 136 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1100)

theorem part16a136s100 : Part 16 136 [true,false,false] :=
  @combine 16 136 [true,false,false] (by decide) part16a136s0100 part16a136s1100

theorem part16a136s00 : Part 16 136 [false,false] :=
  @combine 16 136 [false,false] (by decide) part16a136s000 part16a136s100

theorem part16a136s0010 : Part 16 136 [false,false,true,false] :=
  @free_part 136 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0010)

theorem part16a136s1010 : Part 16 136 [true,false,true,false] :=
  @free_part 136 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1010)

theorem part16a136s010 : Part 16 136 [false,true,false] :=
  @combine 16 136 [false,true,false] (by decide) part16a136s0010 part16a136s1010

theorem part16a136s0110 : Part 16 136 [false,true,true,false] :=
  @free_part 136 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0110)

theorem part16a136s1110 : Part 16 136 [true,true,true,false] :=
  @free_part 136 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1110)

theorem part16a136s110 : Part 16 136 [true,true,false] :=
  @combine 16 136 [true,true,false] (by decide) part16a136s0110 part16a136s1110

theorem part16a136s10 : Part 16 136 [true,false] :=
  @combine 16 136 [true,false] (by decide) part16a136s010 part16a136s110

theorem part16a136s0 : Part 16 136 [false] :=
  @combine 16 136 [false] (by decide) part16a136s00 part16a136s10

theorem part16a136s0001 : Part 16 136 [false,false,false,true] :=
  @free_part 136 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0001)

theorem part16a136s1001 : Part 16 136 [true,false,false,true] :=
  @free_part 136 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1001)

theorem part16a136s001 : Part 16 136 [false,false,true] :=
  @combine 16 136 [false,false,true] (by decide) part16a136s0001 part16a136s1001

theorem part16a136s0101 : Part 16 136 [false,true,false,true] :=
  @free_part 136 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0101)

theorem part16a136s1101 : Part 16 136 [true,true,false,true] :=
  @free_part 136 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1101)

theorem part16a136s101 : Part 16 136 [true,false,true] :=
  @combine 16 136 [true,false,true] (by decide) part16a136s0101 part16a136s1101

theorem part16a136s01 : Part 16 136 [false,true] :=
  @combine 16 136 [false,true] (by decide) part16a136s001 part16a136s101

theorem part16a136s0011 : Part 16 136 [false,false,true,true] :=
  @free_part 136 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0011)

theorem part16a136s1011 : Part 16 136 [true,false,true,true] :=
  @free_part 136 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1011)

theorem part16a136s011 : Part 16 136 [false,true,true] :=
  @combine 16 136 [false,true,true] (by decide) part16a136s0011 part16a136s1011

theorem part16a136s0111 : Part 16 136 [false,true,true,true] :=
  @free_part 136 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s0111)

theorem part16a136s1111 : Part 16 136 [true,true,true,true] :=
  @free_part 136 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a136s1111)

theorem part16a136s111 : Part 16 136 [true,true,true] :=
  @combine 16 136 [true,true,true] (by decide) part16a136s0111 part16a136s1111

theorem part16a136s11 : Part 16 136 [true,true] :=
  @combine 16 136 [true,true] (by decide) part16a136s011 part16a136s111

theorem part16a136s1 : Part 16 136 [true] :=
  @combine 16 136 [true] (by decide) part16a136s01 part16a136s11

theorem part16a136s : Part 16 136 [] :=
  @combine 16 136 [] (by decide) part16a136s0 part16a136s1

theorem row16a136n1 : Block 16 136 1 :=
  by
    intro i hl hu
    rw [show i=136 by omega]
    exact finish part16a136s

theorem row16a135n2 : Block 16 135 2 :=
  @merge 16 135 1 1 row16a135n1 row16a136n1

theorem row16a133n4 : Block 16 133 4 :=
  @merge 16 133 2 2 row16a133n2 row16a135n2

theorem part16a137s0000 : Part 16 137 [false,false,false,false] :=
  @free_part 137 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0000)

theorem part16a137s1000 : Part 16 137 [true,false,false,false] :=
  @free_part 137 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1000)

theorem part16a137s000 : Part 16 137 [false,false,false] :=
  @combine 16 137 [false,false,false] (by decide) part16a137s0000 part16a137s1000

theorem part16a137s0100 : Part 16 137 [false,true,false,false] :=
  @free_part 137 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0100)

theorem part16a137s1100 : Part 16 137 [true,true,false,false] :=
  @free_part 137 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1100)

theorem part16a137s100 : Part 16 137 [true,false,false] :=
  @combine 16 137 [true,false,false] (by decide) part16a137s0100 part16a137s1100

theorem part16a137s00 : Part 16 137 [false,false] :=
  @combine 16 137 [false,false] (by decide) part16a137s000 part16a137s100

theorem part16a137s0010 : Part 16 137 [false,false,true,false] :=
  @free_part 137 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0010)

theorem part16a137s1010 : Part 16 137 [true,false,true,false] :=
  @free_part 137 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1010)

theorem part16a137s010 : Part 16 137 [false,true,false] :=
  @combine 16 137 [false,true,false] (by decide) part16a137s0010 part16a137s1010

theorem part16a137s0110 : Part 16 137 [false,true,true,false] :=
  @free_part 137 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0110)

theorem part16a137s1110 : Part 16 137 [true,true,true,false] :=
  @free_part 137 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1110)

theorem part16a137s110 : Part 16 137 [true,true,false] :=
  @combine 16 137 [true,true,false] (by decide) part16a137s0110 part16a137s1110

theorem part16a137s10 : Part 16 137 [true,false] :=
  @combine 16 137 [true,false] (by decide) part16a137s010 part16a137s110

theorem part16a137s0 : Part 16 137 [false] :=
  @combine 16 137 [false] (by decide) part16a137s00 part16a137s10

theorem part16a137s0001 : Part 16 137 [false,false,false,true] :=
  @free_part 137 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0001)

theorem part16a137s1001 : Part 16 137 [true,false,false,true] :=
  @free_part 137 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1001)

theorem part16a137s001 : Part 16 137 [false,false,true] :=
  @combine 16 137 [false,false,true] (by decide) part16a137s0001 part16a137s1001

theorem part16a137s0101 : Part 16 137 [false,true,false,true] :=
  @free_part 137 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0101)

theorem part16a137s1101 : Part 16 137 [true,true,false,true] :=
  @free_part 137 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1101)

theorem part16a137s101 : Part 16 137 [true,false,true] :=
  @combine 16 137 [true,false,true] (by decide) part16a137s0101 part16a137s1101

theorem part16a137s01 : Part 16 137 [false,true] :=
  @combine 16 137 [false,true] (by decide) part16a137s001 part16a137s101

theorem part16a137s0011 : Part 16 137 [false,false,true,true] :=
  @free_part 137 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0011)

theorem part16a137s1011 : Part 16 137 [true,false,true,true] :=
  @free_part 137 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1011)

theorem part16a137s011 : Part 16 137 [false,true,true] :=
  @combine 16 137 [false,true,true] (by decide) part16a137s0011 part16a137s1011

theorem part16a137s0111 : Part 16 137 [false,true,true,true] :=
  @free_part 137 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s0111)

theorem part16a137s1111 : Part 16 137 [true,true,true,true] :=
  @free_part 137 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a137s1111)

theorem part16a137s111 : Part 16 137 [true,true,true] :=
  @combine 16 137 [true,true,true] (by decide) part16a137s0111 part16a137s1111

theorem part16a137s11 : Part 16 137 [true,true] :=
  @combine 16 137 [true,true] (by decide) part16a137s011 part16a137s111

theorem part16a137s1 : Part 16 137 [true] :=
  @combine 16 137 [true] (by decide) part16a137s01 part16a137s11

theorem part16a137s : Part 16 137 [] :=
  @combine 16 137 [] (by decide) part16a137s0 part16a137s1

theorem row16a137n1 : Block 16 137 1 :=
  by
    intro i hl hu
    rw [show i=137 by omega]
    exact finish part16a137s

theorem part16a138s0000 : Part 16 138 [false,false,false,false] :=
  @free_part 138 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0000)

theorem part16a138s1000 : Part 16 138 [true,false,false,false] :=
  @free_part 138 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1000)

theorem part16a138s000 : Part 16 138 [false,false,false] :=
  @combine 16 138 [false,false,false] (by decide) part16a138s0000 part16a138s1000

theorem part16a138s0100 : Part 16 138 [false,true,false,false] :=
  @free_part 138 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0100)

theorem part16a138s1100 : Part 16 138 [true,true,false,false] :=
  @free_part 138 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1100)

theorem part16a138s100 : Part 16 138 [true,false,false] :=
  @combine 16 138 [true,false,false] (by decide) part16a138s0100 part16a138s1100

theorem part16a138s00 : Part 16 138 [false,false] :=
  @combine 16 138 [false,false] (by decide) part16a138s000 part16a138s100

theorem part16a138s0010 : Part 16 138 [false,false,true,false] :=
  @free_part 138 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0010)

theorem part16a138s1010 : Part 16 138 [true,false,true,false] :=
  @free_part 138 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1010)

theorem part16a138s010 : Part 16 138 [false,true,false] :=
  @combine 16 138 [false,true,false] (by decide) part16a138s0010 part16a138s1010

theorem part16a138s0110 : Part 16 138 [false,true,true,false] :=
  @free_part 138 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0110)

theorem part16a138s1110 : Part 16 138 [true,true,true,false] :=
  @free_part 138 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1110)

theorem part16a138s110 : Part 16 138 [true,true,false] :=
  @combine 16 138 [true,true,false] (by decide) part16a138s0110 part16a138s1110

theorem part16a138s10 : Part 16 138 [true,false] :=
  @combine 16 138 [true,false] (by decide) part16a138s010 part16a138s110

theorem part16a138s0 : Part 16 138 [false] :=
  @combine 16 138 [false] (by decide) part16a138s00 part16a138s10

theorem part16a138s0001 : Part 16 138 [false,false,false,true] :=
  @free_part 138 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0001)

theorem part16a138s1001 : Part 16 138 [true,false,false,true] :=
  @free_part 138 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1001)

theorem part16a138s001 : Part 16 138 [false,false,true] :=
  @combine 16 138 [false,false,true] (by decide) part16a138s0001 part16a138s1001

theorem part16a138s0101 : Part 16 138 [false,true,false,true] :=
  @free_part 138 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0101)

theorem part16a138s1101 : Part 16 138 [true,true,false,true] :=
  @free_part 138 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1101)

theorem part16a138s101 : Part 16 138 [true,false,true] :=
  @combine 16 138 [true,false,true] (by decide) part16a138s0101 part16a138s1101

theorem part16a138s01 : Part 16 138 [false,true] :=
  @combine 16 138 [false,true] (by decide) part16a138s001 part16a138s101

theorem part16a138s0011 : Part 16 138 [false,false,true,true] :=
  @free_part 138 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0011)

theorem part16a138s1011 : Part 16 138 [true,false,true,true] :=
  @free_part 138 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1011)

theorem part16a138s011 : Part 16 138 [false,true,true] :=
  @combine 16 138 [false,true,true] (by decide) part16a138s0011 part16a138s1011

theorem part16a138s0111 : Part 16 138 [false,true,true,true] :=
  @free_part 138 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s0111)

theorem part16a138s1111 : Part 16 138 [true,true,true,true] :=
  @free_part 138 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a138s1111)

theorem part16a138s111 : Part 16 138 [true,true,true] :=
  @combine 16 138 [true,true,true] (by decide) part16a138s0111 part16a138s1111

theorem part16a138s11 : Part 16 138 [true,true] :=
  @combine 16 138 [true,true] (by decide) part16a138s011 part16a138s111

theorem part16a138s1 : Part 16 138 [true] :=
  @combine 16 138 [true] (by decide) part16a138s01 part16a138s11

theorem part16a138s : Part 16 138 [] :=
  @combine 16 138 [] (by decide) part16a138s0 part16a138s1

theorem row16a138n1 : Block 16 138 1 :=
  by
    intro i hl hu
    rw [show i=138 by omega]
    exact finish part16a138s

theorem row16a137n2 : Block 16 137 2 :=
  @merge 16 137 1 1 row16a137n1 row16a138n1

theorem part16a139s0000 : Part 16 139 [false,false,false,false] :=
  @free_part 139 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0000)

theorem part16a139s1000 : Part 16 139 [true,false,false,false] :=
  @free_part 139 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1000)

theorem part16a139s000 : Part 16 139 [false,false,false] :=
  @combine 16 139 [false,false,false] (by decide) part16a139s0000 part16a139s1000

theorem part16a139s0100 : Part 16 139 [false,true,false,false] :=
  @free_part 139 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0100)

theorem part16a139s1100 : Part 16 139 [true,true,false,false] :=
  @free_part 139 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1100)

theorem part16a139s100 : Part 16 139 [true,false,false] :=
  @combine 16 139 [true,false,false] (by decide) part16a139s0100 part16a139s1100

theorem part16a139s00 : Part 16 139 [false,false] :=
  @combine 16 139 [false,false] (by decide) part16a139s000 part16a139s100

theorem part16a139s0010 : Part 16 139 [false,false,true,false] :=
  @free_part 139 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0010)

theorem part16a139s1010 : Part 16 139 [true,false,true,false] :=
  @free_part 139 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1010)

theorem part16a139s010 : Part 16 139 [false,true,false] :=
  @combine 16 139 [false,true,false] (by decide) part16a139s0010 part16a139s1010

theorem part16a139s0110 : Part 16 139 [false,true,true,false] :=
  @free_part 139 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0110)

theorem part16a139s1110 : Part 16 139 [true,true,true,false] :=
  @free_part 139 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1110)

theorem part16a139s110 : Part 16 139 [true,true,false] :=
  @combine 16 139 [true,true,false] (by decide) part16a139s0110 part16a139s1110

theorem part16a139s10 : Part 16 139 [true,false] :=
  @combine 16 139 [true,false] (by decide) part16a139s010 part16a139s110

theorem part16a139s0 : Part 16 139 [false] :=
  @combine 16 139 [false] (by decide) part16a139s00 part16a139s10

theorem part16a139s0001 : Part 16 139 [false,false,false,true] :=
  @free_part 139 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0001)

theorem part16a139s1001 : Part 16 139 [true,false,false,true] :=
  @free_part 139 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1001)

theorem part16a139s001 : Part 16 139 [false,false,true] :=
  @combine 16 139 [false,false,true] (by decide) part16a139s0001 part16a139s1001

theorem part16a139s0101 : Part 16 139 [false,true,false,true] :=
  @free_part 139 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0101)

theorem part16a139s1101 : Part 16 139 [true,true,false,true] :=
  @free_part 139 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1101)

theorem part16a139s101 : Part 16 139 [true,false,true] :=
  @combine 16 139 [true,false,true] (by decide) part16a139s0101 part16a139s1101

theorem part16a139s01 : Part 16 139 [false,true] :=
  @combine 16 139 [false,true] (by decide) part16a139s001 part16a139s101

theorem part16a139s0011 : Part 16 139 [false,false,true,true] :=
  @free_part 139 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0011)

theorem part16a139s1011 : Part 16 139 [true,false,true,true] :=
  @free_part 139 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1011)

theorem part16a139s011 : Part 16 139 [false,true,true] :=
  @combine 16 139 [false,true,true] (by decide) part16a139s0011 part16a139s1011

theorem part16a139s0111 : Part 16 139 [false,true,true,true] :=
  @free_part 139 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s0111)

theorem part16a139s1111 : Part 16 139 [true,true,true,true] :=
  @free_part 139 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a139s1111)

theorem part16a139s111 : Part 16 139 [true,true,true] :=
  @combine 16 139 [true,true,true] (by decide) part16a139s0111 part16a139s1111

theorem part16a139s11 : Part 16 139 [true,true] :=
  @combine 16 139 [true,true] (by decide) part16a139s011 part16a139s111

theorem part16a139s1 : Part 16 139 [true] :=
  @combine 16 139 [true] (by decide) part16a139s01 part16a139s11

theorem part16a139s : Part 16 139 [] :=
  @combine 16 139 [] (by decide) part16a139s0 part16a139s1

theorem row16a139n1 : Block 16 139 1 :=
  by
    intro i hl hu
    rw [show i=139 by omega]
    exact finish part16a139s

theorem part16a140s0000 : Part 16 140 [false,false,false,false] :=
  @free_part 140 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0000)

theorem part16a140s1000 : Part 16 140 [true,false,false,false] :=
  @free_part 140 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1000)

theorem part16a140s000 : Part 16 140 [false,false,false] :=
  @combine 16 140 [false,false,false] (by decide) part16a140s0000 part16a140s1000

theorem part16a140s0100 : Part 16 140 [false,true,false,false] :=
  @free_part 140 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0100)

theorem part16a140s1100 : Part 16 140 [true,true,false,false] :=
  @free_part 140 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1100)

theorem part16a140s100 : Part 16 140 [true,false,false] :=
  @combine 16 140 [true,false,false] (by decide) part16a140s0100 part16a140s1100

theorem part16a140s00 : Part 16 140 [false,false] :=
  @combine 16 140 [false,false] (by decide) part16a140s000 part16a140s100

theorem part16a140s0010 : Part 16 140 [false,false,true,false] :=
  @free_part 140 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0010)

theorem part16a140s1010 : Part 16 140 [true,false,true,false] :=
  @free_part 140 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1010)

theorem part16a140s010 : Part 16 140 [false,true,false] :=
  @combine 16 140 [false,true,false] (by decide) part16a140s0010 part16a140s1010

theorem part16a140s0110 : Part 16 140 [false,true,true,false] :=
  @free_part 140 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0110)

theorem part16a140s1110 : Part 16 140 [true,true,true,false] :=
  @free_part 140 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1110)

theorem part16a140s110 : Part 16 140 [true,true,false] :=
  @combine 16 140 [true,true,false] (by decide) part16a140s0110 part16a140s1110

theorem part16a140s10 : Part 16 140 [true,false] :=
  @combine 16 140 [true,false] (by decide) part16a140s010 part16a140s110

theorem part16a140s0 : Part 16 140 [false] :=
  @combine 16 140 [false] (by decide) part16a140s00 part16a140s10

theorem part16a140s0001 : Part 16 140 [false,false,false,true] :=
  @free_part 140 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0001)

theorem part16a140s1001 : Part 16 140 [true,false,false,true] :=
  @free_part 140 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1001)

theorem part16a140s001 : Part 16 140 [false,false,true] :=
  @combine 16 140 [false,false,true] (by decide) part16a140s0001 part16a140s1001

theorem part16a140s0101 : Part 16 140 [false,true,false,true] :=
  @free_part 140 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0101)

theorem part16a140s1101 : Part 16 140 [true,true,false,true] :=
  @free_part 140 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1101)

theorem part16a140s101 : Part 16 140 [true,false,true] :=
  @combine 16 140 [true,false,true] (by decide) part16a140s0101 part16a140s1101

theorem part16a140s01 : Part 16 140 [false,true] :=
  @combine 16 140 [false,true] (by decide) part16a140s001 part16a140s101

theorem part16a140s0011 : Part 16 140 [false,false,true,true] :=
  @free_part 140 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0011)

theorem part16a140s1011 : Part 16 140 [true,false,true,true] :=
  @free_part 140 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1011)

theorem part16a140s011 : Part 16 140 [false,true,true] :=
  @combine 16 140 [false,true,true] (by decide) part16a140s0011 part16a140s1011

theorem part16a140s0111 : Part 16 140 [false,true,true,true] :=
  @free_part 140 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s0111)

theorem part16a140s1111 : Part 16 140 [true,true,true,true] :=
  @free_part 140 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a140s1111)

theorem part16a140s111 : Part 16 140 [true,true,true] :=
  @combine 16 140 [true,true,true] (by decide) part16a140s0111 part16a140s1111

theorem part16a140s11 : Part 16 140 [true,true] :=
  @combine 16 140 [true,true] (by decide) part16a140s011 part16a140s111

theorem part16a140s1 : Part 16 140 [true] :=
  @combine 16 140 [true] (by decide) part16a140s01 part16a140s11

theorem part16a140s : Part 16 140 [] :=
  @combine 16 140 [] (by decide) part16a140s0 part16a140s1

theorem row16a140n1 : Block 16 140 1 :=
  by
    intro i hl hu
    rw [show i=140 by omega]
    exact finish part16a140s

theorem part16a141s0000 : Part 16 141 [false,false,false,false] :=
  @free_part 141 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0000)

theorem part16a141s1000 : Part 16 141 [true,false,false,false] :=
  @free_part 141 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1000)

theorem part16a141s000 : Part 16 141 [false,false,false] :=
  @combine 16 141 [false,false,false] (by decide) part16a141s0000 part16a141s1000

theorem part16a141s0100 : Part 16 141 [false,true,false,false] :=
  @free_part 141 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0100)

theorem part16a141s1100 : Part 16 141 [true,true,false,false] :=
  @free_part 141 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1100)

theorem part16a141s100 : Part 16 141 [true,false,false] :=
  @combine 16 141 [true,false,false] (by decide) part16a141s0100 part16a141s1100

theorem part16a141s00 : Part 16 141 [false,false] :=
  @combine 16 141 [false,false] (by decide) part16a141s000 part16a141s100

theorem part16a141s0010 : Part 16 141 [false,false,true,false] :=
  @free_part 141 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0010)

theorem part16a141s1010 : Part 16 141 [true,false,true,false] :=
  @free_part 141 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1010)

theorem part16a141s010 : Part 16 141 [false,true,false] :=
  @combine 16 141 [false,true,false] (by decide) part16a141s0010 part16a141s1010

theorem part16a141s0110 : Part 16 141 [false,true,true,false] :=
  @free_part 141 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0110)

theorem part16a141s1110 : Part 16 141 [true,true,true,false] :=
  @free_part 141 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1110)

theorem part16a141s110 : Part 16 141 [true,true,false] :=
  @combine 16 141 [true,true,false] (by decide) part16a141s0110 part16a141s1110

theorem part16a141s10 : Part 16 141 [true,false] :=
  @combine 16 141 [true,false] (by decide) part16a141s010 part16a141s110

theorem part16a141s0 : Part 16 141 [false] :=
  @combine 16 141 [false] (by decide) part16a141s00 part16a141s10

theorem part16a141s0001 : Part 16 141 [false,false,false,true] :=
  @free_part 141 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0001)

theorem part16a141s1001 : Part 16 141 [true,false,false,true] :=
  @free_part 141 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1001)

theorem part16a141s001 : Part 16 141 [false,false,true] :=
  @combine 16 141 [false,false,true] (by decide) part16a141s0001 part16a141s1001

theorem part16a141s0101 : Part 16 141 [false,true,false,true] :=
  @free_part 141 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0101)

theorem part16a141s1101 : Part 16 141 [true,true,false,true] :=
  @free_part 141 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1101)

theorem part16a141s101 : Part 16 141 [true,false,true] :=
  @combine 16 141 [true,false,true] (by decide) part16a141s0101 part16a141s1101

theorem part16a141s01 : Part 16 141 [false,true] :=
  @combine 16 141 [false,true] (by decide) part16a141s001 part16a141s101

theorem part16a141s0011 : Part 16 141 [false,false,true,true] :=
  @free_part 141 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0011)

theorem part16a141s1011 : Part 16 141 [true,false,true,true] :=
  @free_part 141 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1011)

theorem part16a141s011 : Part 16 141 [false,true,true] :=
  @combine 16 141 [false,true,true] (by decide) part16a141s0011 part16a141s1011

theorem part16a141s0111 : Part 16 141 [false,true,true,true] :=
  @free_part 141 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s0111)

theorem part16a141s1111 : Part 16 141 [true,true,true,true] :=
  @free_part 141 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a141s1111)

theorem part16a141s111 : Part 16 141 [true,true,true] :=
  @combine 16 141 [true,true,true] (by decide) part16a141s0111 part16a141s1111

theorem part16a141s11 : Part 16 141 [true,true] :=
  @combine 16 141 [true,true] (by decide) part16a141s011 part16a141s111

theorem part16a141s1 : Part 16 141 [true] :=
  @combine 16 141 [true] (by decide) part16a141s01 part16a141s11

theorem part16a141s : Part 16 141 [] :=
  @combine 16 141 [] (by decide) part16a141s0 part16a141s1

theorem row16a141n1 : Block 16 141 1 :=
  by
    intro i hl hu
    rw [show i=141 by omega]
    exact finish part16a141s

theorem row16a140n2 : Block 16 140 2 :=
  @merge 16 140 1 1 row16a140n1 row16a141n1

theorem row16a139n3 : Block 16 139 3 :=
  @merge 16 139 1 2 row16a139n1 row16a140n2

theorem row16a137n5 : Block 16 137 5 :=
  @merge 16 137 2 3 row16a137n2 row16a139n3

theorem row16a133n9 : Block 16 133 9 :=
  @merge 16 133 4 5 row16a133n4 row16a137n5

theorem part16a142s0000 : Part 16 142 [false,false,false,false] :=
  @free_part 142 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0000)

theorem part16a142s1000 : Part 16 142 [true,false,false,false] :=
  @free_part 142 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1000)

theorem part16a142s000 : Part 16 142 [false,false,false] :=
  @combine 16 142 [false,false,false] (by decide) part16a142s0000 part16a142s1000

theorem part16a142s0100 : Part 16 142 [false,true,false,false] :=
  @free_part 142 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0100)

theorem part16a142s1100 : Part 16 142 [true,true,false,false] :=
  @free_part 142 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1100)

theorem part16a142s100 : Part 16 142 [true,false,false] :=
  @combine 16 142 [true,false,false] (by decide) part16a142s0100 part16a142s1100

theorem part16a142s00 : Part 16 142 [false,false] :=
  @combine 16 142 [false,false] (by decide) part16a142s000 part16a142s100

theorem part16a142s0010 : Part 16 142 [false,false,true,false] :=
  @free_part 142 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0010)

theorem part16a142s1010 : Part 16 142 [true,false,true,false] :=
  @free_part 142 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1010)

theorem part16a142s010 : Part 16 142 [false,true,false] :=
  @combine 16 142 [false,true,false] (by decide) part16a142s0010 part16a142s1010

theorem part16a142s0110 : Part 16 142 [false,true,true,false] :=
  @free_part 142 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0110)

theorem part16a142s1110 : Part 16 142 [true,true,true,false] :=
  @free_part 142 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1110)

theorem part16a142s110 : Part 16 142 [true,true,false] :=
  @combine 16 142 [true,true,false] (by decide) part16a142s0110 part16a142s1110

theorem part16a142s10 : Part 16 142 [true,false] :=
  @combine 16 142 [true,false] (by decide) part16a142s010 part16a142s110

theorem part16a142s0 : Part 16 142 [false] :=
  @combine 16 142 [false] (by decide) part16a142s00 part16a142s10

theorem part16a142s0001 : Part 16 142 [false,false,false,true] :=
  @free_part 142 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0001)

theorem part16a142s1001 : Part 16 142 [true,false,false,true] :=
  @free_part 142 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1001)

theorem part16a142s001 : Part 16 142 [false,false,true] :=
  @combine 16 142 [false,false,true] (by decide) part16a142s0001 part16a142s1001

theorem part16a142s0101 : Part 16 142 [false,true,false,true] :=
  @free_part 142 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0101)

theorem part16a142s1101 : Part 16 142 [true,true,false,true] :=
  @free_part 142 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1101)

theorem part16a142s101 : Part 16 142 [true,false,true] :=
  @combine 16 142 [true,false,true] (by decide) part16a142s0101 part16a142s1101

theorem part16a142s01 : Part 16 142 [false,true] :=
  @combine 16 142 [false,true] (by decide) part16a142s001 part16a142s101

theorem part16a142s0011 : Part 16 142 [false,false,true,true] :=
  @free_part 142 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0011)

theorem part16a142s1011 : Part 16 142 [true,false,true,true] :=
  @free_part 142 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1011)

theorem part16a142s011 : Part 16 142 [false,true,true] :=
  @combine 16 142 [false,true,true] (by decide) part16a142s0011 part16a142s1011

theorem part16a142s0111 : Part 16 142 [false,true,true,true] :=
  @free_part 142 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s0111)

theorem part16a142s1111 : Part 16 142 [true,true,true,true] :=
  @free_part 142 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a142s1111)

theorem part16a142s111 : Part 16 142 [true,true,true] :=
  @combine 16 142 [true,true,true] (by decide) part16a142s0111 part16a142s1111

theorem part16a142s11 : Part 16 142 [true,true] :=
  @combine 16 142 [true,true] (by decide) part16a142s011 part16a142s111

theorem part16a142s1 : Part 16 142 [true] :=
  @combine 16 142 [true] (by decide) part16a142s01 part16a142s11

theorem part16a142s : Part 16 142 [] :=
  @combine 16 142 [] (by decide) part16a142s0 part16a142s1

theorem row16a142n1 : Block 16 142 1 :=
  by
    intro i hl hu
    rw [show i=142 by omega]
    exact finish part16a142s

theorem part16a143s0000 : Part 16 143 [false,false,false,false] :=
  @free_part 143 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0000)

theorem part16a143s1000 : Part 16 143 [true,false,false,false] :=
  @free_part 143 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1000)

theorem part16a143s000 : Part 16 143 [false,false,false] :=
  @combine 16 143 [false,false,false] (by decide) part16a143s0000 part16a143s1000

theorem part16a143s0100 : Part 16 143 [false,true,false,false] :=
  @free_part 143 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0100)

theorem part16a143s1100 : Part 16 143 [true,true,false,false] :=
  @free_part 143 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1100)

theorem part16a143s100 : Part 16 143 [true,false,false] :=
  @combine 16 143 [true,false,false] (by decide) part16a143s0100 part16a143s1100

theorem part16a143s00 : Part 16 143 [false,false] :=
  @combine 16 143 [false,false] (by decide) part16a143s000 part16a143s100

theorem part16a143s0010 : Part 16 143 [false,false,true,false] :=
  @free_part 143 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0010)

theorem part16a143s1010 : Part 16 143 [true,false,true,false] :=
  @free_part 143 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1010)

theorem part16a143s010 : Part 16 143 [false,true,false] :=
  @combine 16 143 [false,true,false] (by decide) part16a143s0010 part16a143s1010

theorem part16a143s0110 : Part 16 143 [false,true,true,false] :=
  @free_part 143 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0110)

theorem part16a143s1110 : Part 16 143 [true,true,true,false] :=
  @free_part 143 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1110)

theorem part16a143s110 : Part 16 143 [true,true,false] :=
  @combine 16 143 [true,true,false] (by decide) part16a143s0110 part16a143s1110

theorem part16a143s10 : Part 16 143 [true,false] :=
  @combine 16 143 [true,false] (by decide) part16a143s010 part16a143s110

theorem part16a143s0 : Part 16 143 [false] :=
  @combine 16 143 [false] (by decide) part16a143s00 part16a143s10

theorem part16a143s0001 : Part 16 143 [false,false,false,true] :=
  @free_part 143 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0001)

theorem part16a143s1001 : Part 16 143 [true,false,false,true] :=
  @free_part 143 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1001)

theorem part16a143s001 : Part 16 143 [false,false,true] :=
  @combine 16 143 [false,false,true] (by decide) part16a143s0001 part16a143s1001

theorem part16a143s0101 : Part 16 143 [false,true,false,true] :=
  @free_part 143 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0101)

theorem part16a143s1101 : Part 16 143 [true,true,false,true] :=
  @free_part 143 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1101)

theorem part16a143s101 : Part 16 143 [true,false,true] :=
  @combine 16 143 [true,false,true] (by decide) part16a143s0101 part16a143s1101

theorem part16a143s01 : Part 16 143 [false,true] :=
  @combine 16 143 [false,true] (by decide) part16a143s001 part16a143s101

theorem part16a143s0011 : Part 16 143 [false,false,true,true] :=
  @free_part 143 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0011)

theorem part16a143s1011 : Part 16 143 [true,false,true,true] :=
  @free_part 143 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1011)

theorem part16a143s011 : Part 16 143 [false,true,true] :=
  @combine 16 143 [false,true,true] (by decide) part16a143s0011 part16a143s1011

theorem part16a143s0111 : Part 16 143 [false,true,true,true] :=
  @free_part 143 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s0111)

theorem part16a143s1111 : Part 16 143 [true,true,true,true] :=
  @free_part 143 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a143s1111)

theorem part16a143s111 : Part 16 143 [true,true,true] :=
  @combine 16 143 [true,true,true] (by decide) part16a143s0111 part16a143s1111

theorem part16a143s11 : Part 16 143 [true,true] :=
  @combine 16 143 [true,true] (by decide) part16a143s011 part16a143s111

theorem part16a143s1 : Part 16 143 [true] :=
  @combine 16 143 [true] (by decide) part16a143s01 part16a143s11

theorem part16a143s : Part 16 143 [] :=
  @combine 16 143 [] (by decide) part16a143s0 part16a143s1

theorem row16a143n1 : Block 16 143 1 :=
  by
    intro i hl hu
    rw [show i=143 by omega]
    exact finish part16a143s

theorem row16a142n2 : Block 16 142 2 :=
  @merge 16 142 1 1 row16a142n1 row16a143n1

theorem part16a144s0000 : Part 16 144 [false,false,false,false] :=
  @free_part 144 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0000)

theorem part16a144s1000 : Part 16 144 [true,false,false,false] :=
  @free_part 144 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1000)

theorem part16a144s000 : Part 16 144 [false,false,false] :=
  @combine 16 144 [false,false,false] (by decide) part16a144s0000 part16a144s1000

theorem part16a144s0100 : Part 16 144 [false,true,false,false] :=
  @free_part 144 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0100)

theorem part16a144s1100 : Part 16 144 [true,true,false,false] :=
  @free_part 144 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1100)

theorem part16a144s100 : Part 16 144 [true,false,false] :=
  @combine 16 144 [true,false,false] (by decide) part16a144s0100 part16a144s1100

theorem part16a144s00 : Part 16 144 [false,false] :=
  @combine 16 144 [false,false] (by decide) part16a144s000 part16a144s100

theorem part16a144s0010 : Part 16 144 [false,false,true,false] :=
  @free_part 144 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0010)

theorem part16a144s1010 : Part 16 144 [true,false,true,false] :=
  @free_part 144 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1010)

theorem part16a144s010 : Part 16 144 [false,true,false] :=
  @combine 16 144 [false,true,false] (by decide) part16a144s0010 part16a144s1010

theorem part16a144s0110 : Part 16 144 [false,true,true,false] :=
  @free_part 144 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0110)

theorem part16a144s1110 : Part 16 144 [true,true,true,false] :=
  @free_part 144 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1110)

theorem part16a144s110 : Part 16 144 [true,true,false] :=
  @combine 16 144 [true,true,false] (by decide) part16a144s0110 part16a144s1110

theorem part16a144s10 : Part 16 144 [true,false] :=
  @combine 16 144 [true,false] (by decide) part16a144s010 part16a144s110

theorem part16a144s0 : Part 16 144 [false] :=
  @combine 16 144 [false] (by decide) part16a144s00 part16a144s10

theorem part16a144s0001 : Part 16 144 [false,false,false,true] :=
  @free_part 144 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0001)

theorem part16a144s1001 : Part 16 144 [true,false,false,true] :=
  @free_part 144 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1001)

theorem part16a144s001 : Part 16 144 [false,false,true] :=
  @combine 16 144 [false,false,true] (by decide) part16a144s0001 part16a144s1001

theorem part16a144s0101 : Part 16 144 [false,true,false,true] :=
  @free_part 144 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0101)

theorem part16a144s1101 : Part 16 144 [true,true,false,true] :=
  @free_part 144 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1101)

theorem part16a144s101 : Part 16 144 [true,false,true] :=
  @combine 16 144 [true,false,true] (by decide) part16a144s0101 part16a144s1101

theorem part16a144s01 : Part 16 144 [false,true] :=
  @combine 16 144 [false,true] (by decide) part16a144s001 part16a144s101

theorem part16a144s0011 : Part 16 144 [false,false,true,true] :=
  @free_part 144 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0011)

theorem part16a144s1011 : Part 16 144 [true,false,true,true] :=
  @free_part 144 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1011)

theorem part16a144s011 : Part 16 144 [false,true,true] :=
  @combine 16 144 [false,true,true] (by decide) part16a144s0011 part16a144s1011

theorem part16a144s0111 : Part 16 144 [false,true,true,true] :=
  @free_part 144 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s0111)

theorem part16a144s1111 : Part 16 144 [true,true,true,true] :=
  @free_part 144 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a144s1111)

theorem part16a144s111 : Part 16 144 [true,true,true] :=
  @combine 16 144 [true,true,true] (by decide) part16a144s0111 part16a144s1111

theorem part16a144s11 : Part 16 144 [true,true] :=
  @combine 16 144 [true,true] (by decide) part16a144s011 part16a144s111

theorem part16a144s1 : Part 16 144 [true] :=
  @combine 16 144 [true] (by decide) part16a144s01 part16a144s11

theorem part16a144s : Part 16 144 [] :=
  @combine 16 144 [] (by decide) part16a144s0 part16a144s1

theorem row16a144n1 : Block 16 144 1 :=
  by
    intro i hl hu
    rw [show i=144 by omega]
    exact finish part16a144s

theorem part16a145s0000 : Part 16 145 [false,false,false,false] :=
  @free_part 145 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0000)

theorem part16a145s1000 : Part 16 145 [true,false,false,false] :=
  @free_part 145 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1000)

theorem part16a145s000 : Part 16 145 [false,false,false] :=
  @combine 16 145 [false,false,false] (by decide) part16a145s0000 part16a145s1000

theorem part16a145s0100 : Part 16 145 [false,true,false,false] :=
  @free_part 145 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0100)

theorem part16a145s1100 : Part 16 145 [true,true,false,false] :=
  @free_part 145 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1100)

theorem part16a145s100 : Part 16 145 [true,false,false] :=
  @combine 16 145 [true,false,false] (by decide) part16a145s0100 part16a145s1100

theorem part16a145s00 : Part 16 145 [false,false] :=
  @combine 16 145 [false,false] (by decide) part16a145s000 part16a145s100

theorem part16a145s0010 : Part 16 145 [false,false,true,false] :=
  @free_part 145 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0010)

theorem part16a145s1010 : Part 16 145 [true,false,true,false] :=
  @free_part 145 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1010)

theorem part16a145s010 : Part 16 145 [false,true,false] :=
  @combine 16 145 [false,true,false] (by decide) part16a145s0010 part16a145s1010

theorem part16a145s0110 : Part 16 145 [false,true,true,false] :=
  @free_part 145 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0110)

theorem part16a145s1110 : Part 16 145 [true,true,true,false] :=
  @free_part 145 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1110)

theorem part16a145s110 : Part 16 145 [true,true,false] :=
  @combine 16 145 [true,true,false] (by decide) part16a145s0110 part16a145s1110

theorem part16a145s10 : Part 16 145 [true,false] :=
  @combine 16 145 [true,false] (by decide) part16a145s010 part16a145s110

theorem part16a145s0 : Part 16 145 [false] :=
  @combine 16 145 [false] (by decide) part16a145s00 part16a145s10

theorem part16a145s0001 : Part 16 145 [false,false,false,true] :=
  @free_part 145 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0001)

theorem part16a145s1001 : Part 16 145 [true,false,false,true] :=
  @free_part 145 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1001)

theorem part16a145s001 : Part 16 145 [false,false,true] :=
  @combine 16 145 [false,false,true] (by decide) part16a145s0001 part16a145s1001

theorem part16a145s0101 : Part 16 145 [false,true,false,true] :=
  @free_part 145 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0101)

theorem part16a145s1101 : Part 16 145 [true,true,false,true] :=
  @free_part 145 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1101)

theorem part16a145s101 : Part 16 145 [true,false,true] :=
  @combine 16 145 [true,false,true] (by decide) part16a145s0101 part16a145s1101

theorem part16a145s01 : Part 16 145 [false,true] :=
  @combine 16 145 [false,true] (by decide) part16a145s001 part16a145s101

theorem part16a145s0011 : Part 16 145 [false,false,true,true] :=
  @free_part 145 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0011)

theorem part16a145s1011 : Part 16 145 [true,false,true,true] :=
  @free_part 145 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1011)

theorem part16a145s011 : Part 16 145 [false,true,true] :=
  @combine 16 145 [false,true,true] (by decide) part16a145s0011 part16a145s1011

theorem part16a145s0111 : Part 16 145 [false,true,true,true] :=
  @free_part 145 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s0111)

theorem part16a145s1111 : Part 16 145 [true,true,true,true] :=
  @free_part 145 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a145s1111)

theorem part16a145s111 : Part 16 145 [true,true,true] :=
  @combine 16 145 [true,true,true] (by decide) part16a145s0111 part16a145s1111

theorem part16a145s11 : Part 16 145 [true,true] :=
  @combine 16 145 [true,true] (by decide) part16a145s011 part16a145s111

theorem part16a145s1 : Part 16 145 [true] :=
  @combine 16 145 [true] (by decide) part16a145s01 part16a145s11

theorem part16a145s : Part 16 145 [] :=
  @combine 16 145 [] (by decide) part16a145s0 part16a145s1

theorem row16a145n1 : Block 16 145 1 :=
  by
    intro i hl hu
    rw [show i=145 by omega]
    exact finish part16a145s

theorem row16a144n2 : Block 16 144 2 :=
  @merge 16 144 1 1 row16a144n1 row16a145n1

theorem row16a142n4 : Block 16 142 4 :=
  @merge 16 142 2 2 row16a142n2 row16a144n2

theorem part16a146s0000 : Part 16 146 [false,false,false,false] :=
  @free_part 146 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0000)

theorem part16a146s1000 : Part 16 146 [true,false,false,false] :=
  @free_part 146 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1000)

theorem part16a146s000 : Part 16 146 [false,false,false] :=
  @combine 16 146 [false,false,false] (by decide) part16a146s0000 part16a146s1000

theorem part16a146s0100 : Part 16 146 [false,true,false,false] :=
  @free_part 146 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0100)

theorem part16a146s1100 : Part 16 146 [true,true,false,false] :=
  @free_part 146 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1100)

theorem part16a146s100 : Part 16 146 [true,false,false] :=
  @combine 16 146 [true,false,false] (by decide) part16a146s0100 part16a146s1100

theorem part16a146s00 : Part 16 146 [false,false] :=
  @combine 16 146 [false,false] (by decide) part16a146s000 part16a146s100

theorem part16a146s0010 : Part 16 146 [false,false,true,false] :=
  @free_part 146 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0010)

theorem part16a146s1010 : Part 16 146 [true,false,true,false] :=
  @free_part 146 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1010)

theorem part16a146s010 : Part 16 146 [false,true,false] :=
  @combine 16 146 [false,true,false] (by decide) part16a146s0010 part16a146s1010

theorem part16a146s0110 : Part 16 146 [false,true,true,false] :=
  @free_part 146 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0110)

theorem part16a146s1110 : Part 16 146 [true,true,true,false] :=
  @free_part 146 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1110)

theorem part16a146s110 : Part 16 146 [true,true,false] :=
  @combine 16 146 [true,true,false] (by decide) part16a146s0110 part16a146s1110

theorem part16a146s10 : Part 16 146 [true,false] :=
  @combine 16 146 [true,false] (by decide) part16a146s010 part16a146s110

theorem part16a146s0 : Part 16 146 [false] :=
  @combine 16 146 [false] (by decide) part16a146s00 part16a146s10

theorem part16a146s0001 : Part 16 146 [false,false,false,true] :=
  @free_part 146 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0001)

theorem part16a146s1001 : Part 16 146 [true,false,false,true] :=
  @free_part 146 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1001)

theorem part16a146s001 : Part 16 146 [false,false,true] :=
  @combine 16 146 [false,false,true] (by decide) part16a146s0001 part16a146s1001

theorem part16a146s0101 : Part 16 146 [false,true,false,true] :=
  @free_part 146 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0101)

theorem part16a146s1101 : Part 16 146 [true,true,false,true] :=
  @free_part 146 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1101)

theorem part16a146s101 : Part 16 146 [true,false,true] :=
  @combine 16 146 [true,false,true] (by decide) part16a146s0101 part16a146s1101

theorem part16a146s01 : Part 16 146 [false,true] :=
  @combine 16 146 [false,true] (by decide) part16a146s001 part16a146s101

theorem part16a146s0011 : Part 16 146 [false,false,true,true] :=
  @free_part 146 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0011)

theorem part16a146s1011 : Part 16 146 [true,false,true,true] :=
  @free_part 146 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1011)

theorem part16a146s011 : Part 16 146 [false,true,true] :=
  @combine 16 146 [false,true,true] (by decide) part16a146s0011 part16a146s1011

theorem part16a146s0111 : Part 16 146 [false,true,true,true] :=
  @free_part 146 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s0111)

theorem part16a146s1111 : Part 16 146 [true,true,true,true] :=
  @free_part 146 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a146s1111)

theorem part16a146s111 : Part 16 146 [true,true,true] :=
  @combine 16 146 [true,true,true] (by decide) part16a146s0111 part16a146s1111

theorem part16a146s11 : Part 16 146 [true,true] :=
  @combine 16 146 [true,true] (by decide) part16a146s011 part16a146s111

theorem part16a146s1 : Part 16 146 [true] :=
  @combine 16 146 [true] (by decide) part16a146s01 part16a146s11

theorem part16a146s : Part 16 146 [] :=
  @combine 16 146 [] (by decide) part16a146s0 part16a146s1

theorem row16a146n1 : Block 16 146 1 :=
  by
    intro i hl hu
    rw [show i=146 by omega]
    exact finish part16a146s

theorem part16a147s0000 : Part 16 147 [false,false,false,false] :=
  @free_part 147 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0000)

theorem part16a147s1000 : Part 16 147 [true,false,false,false] :=
  @free_part 147 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1000)

theorem part16a147s000 : Part 16 147 [false,false,false] :=
  @combine 16 147 [false,false,false] (by decide) part16a147s0000 part16a147s1000

theorem part16a147s0100 : Part 16 147 [false,true,false,false] :=
  @free_part 147 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0100)

theorem part16a147s1100 : Part 16 147 [true,true,false,false] :=
  @free_part 147 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1100)

theorem part16a147s100 : Part 16 147 [true,false,false] :=
  @combine 16 147 [true,false,false] (by decide) part16a147s0100 part16a147s1100

theorem part16a147s00 : Part 16 147 [false,false] :=
  @combine 16 147 [false,false] (by decide) part16a147s000 part16a147s100

theorem part16a147s0010 : Part 16 147 [false,false,true,false] :=
  @free_part 147 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0010)

theorem part16a147s1010 : Part 16 147 [true,false,true,false] :=
  @free_part 147 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1010)

theorem part16a147s010 : Part 16 147 [false,true,false] :=
  @combine 16 147 [false,true,false] (by decide) part16a147s0010 part16a147s1010

theorem part16a147s0110 : Part 16 147 [false,true,true,false] :=
  @free_part 147 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0110)

theorem part16a147s1110 : Part 16 147 [true,true,true,false] :=
  @free_part 147 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1110)

theorem part16a147s110 : Part 16 147 [true,true,false] :=
  @combine 16 147 [true,true,false] (by decide) part16a147s0110 part16a147s1110

theorem part16a147s10 : Part 16 147 [true,false] :=
  @combine 16 147 [true,false] (by decide) part16a147s010 part16a147s110

theorem part16a147s0 : Part 16 147 [false] :=
  @combine 16 147 [false] (by decide) part16a147s00 part16a147s10

theorem part16a147s0001 : Part 16 147 [false,false,false,true] :=
  @free_part 147 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0001)

theorem part16a147s1001 : Part 16 147 [true,false,false,true] :=
  @free_part 147 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1001)

theorem part16a147s001 : Part 16 147 [false,false,true] :=
  @combine 16 147 [false,false,true] (by decide) part16a147s0001 part16a147s1001

theorem part16a147s0101 : Part 16 147 [false,true,false,true] :=
  @free_part 147 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0101)

theorem part16a147s1101 : Part 16 147 [true,true,false,true] :=
  @free_part 147 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1101)

theorem part16a147s101 : Part 16 147 [true,false,true] :=
  @combine 16 147 [true,false,true] (by decide) part16a147s0101 part16a147s1101

theorem part16a147s01 : Part 16 147 [false,true] :=
  @combine 16 147 [false,true] (by decide) part16a147s001 part16a147s101

theorem part16a147s0011 : Part 16 147 [false,false,true,true] :=
  @free_part 147 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0011)

theorem part16a147s1011 : Part 16 147 [true,false,true,true] :=
  @free_part 147 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1011)

theorem part16a147s011 : Part 16 147 [false,true,true] :=
  @combine 16 147 [false,true,true] (by decide) part16a147s0011 part16a147s1011

theorem part16a147s0111 : Part 16 147 [false,true,true,true] :=
  @free_part 147 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s0111)

theorem part16a147s1111 : Part 16 147 [true,true,true,true] :=
  @free_part 147 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a147s1111)

theorem part16a147s111 : Part 16 147 [true,true,true] :=
  @combine 16 147 [true,true,true] (by decide) part16a147s0111 part16a147s1111

theorem part16a147s11 : Part 16 147 [true,true] :=
  @combine 16 147 [true,true] (by decide) part16a147s011 part16a147s111

theorem part16a147s1 : Part 16 147 [true] :=
  @combine 16 147 [true] (by decide) part16a147s01 part16a147s11

theorem part16a147s : Part 16 147 [] :=
  @combine 16 147 [] (by decide) part16a147s0 part16a147s1

theorem row16a147n1 : Block 16 147 1 :=
  by
    intro i hl hu
    rw [show i=147 by omega]
    exact finish part16a147s

theorem row16a146n2 : Block 16 146 2 :=
  @merge 16 146 1 1 row16a146n1 row16a147n1

theorem part16a148s0000 : Part 16 148 [false,false,false,false] :=
  @free_part 148 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0000)

theorem part16a148s1000 : Part 16 148 [true,false,false,false] :=
  @free_part 148 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1000)

theorem part16a148s000 : Part 16 148 [false,false,false] :=
  @combine 16 148 [false,false,false] (by decide) part16a148s0000 part16a148s1000

theorem part16a148s0100 : Part 16 148 [false,true,false,false] :=
  @free_part 148 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0100)

theorem part16a148s1100 : Part 16 148 [true,true,false,false] :=
  @free_part 148 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1100)

theorem part16a148s100 : Part 16 148 [true,false,false] :=
  @combine 16 148 [true,false,false] (by decide) part16a148s0100 part16a148s1100

theorem part16a148s00 : Part 16 148 [false,false] :=
  @combine 16 148 [false,false] (by decide) part16a148s000 part16a148s100

theorem part16a148s0010 : Part 16 148 [false,false,true,false] :=
  @free_part 148 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0010)

theorem part16a148s1010 : Part 16 148 [true,false,true,false] :=
  @free_part 148 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1010)

theorem part16a148s010 : Part 16 148 [false,true,false] :=
  @combine 16 148 [false,true,false] (by decide) part16a148s0010 part16a148s1010

theorem part16a148s0110 : Part 16 148 [false,true,true,false] :=
  @free_part 148 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0110)

theorem part16a148s1110 : Part 16 148 [true,true,true,false] :=
  @free_part 148 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1110)

theorem part16a148s110 : Part 16 148 [true,true,false] :=
  @combine 16 148 [true,true,false] (by decide) part16a148s0110 part16a148s1110

theorem part16a148s10 : Part 16 148 [true,false] :=
  @combine 16 148 [true,false] (by decide) part16a148s010 part16a148s110

theorem part16a148s0 : Part 16 148 [false] :=
  @combine 16 148 [false] (by decide) part16a148s00 part16a148s10

theorem part16a148s0001 : Part 16 148 [false,false,false,true] :=
  @free_part 148 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0001)

theorem part16a148s1001 : Part 16 148 [true,false,false,true] :=
  @free_part 148 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1001)

theorem part16a148s001 : Part 16 148 [false,false,true] :=
  @combine 16 148 [false,false,true] (by decide) part16a148s0001 part16a148s1001

theorem part16a148s0101 : Part 16 148 [false,true,false,true] :=
  @free_part 148 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0101)

theorem part16a148s1101 : Part 16 148 [true,true,false,true] :=
  @free_part 148 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1101)

theorem part16a148s101 : Part 16 148 [true,false,true] :=
  @combine 16 148 [true,false,true] (by decide) part16a148s0101 part16a148s1101

theorem part16a148s01 : Part 16 148 [false,true] :=
  @combine 16 148 [false,true] (by decide) part16a148s001 part16a148s101

theorem part16a148s0011 : Part 16 148 [false,false,true,true] :=
  @free_part 148 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0011)

theorem part16a148s1011 : Part 16 148 [true,false,true,true] :=
  @free_part 148 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1011)

theorem part16a148s011 : Part 16 148 [false,true,true] :=
  @combine 16 148 [false,true,true] (by decide) part16a148s0011 part16a148s1011

theorem part16a148s0111 : Part 16 148 [false,true,true,true] :=
  @free_part 148 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s0111)

theorem part16a148s1111 : Part 16 148 [true,true,true,true] :=
  @free_part 148 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a148s1111)

theorem part16a148s111 : Part 16 148 [true,true,true] :=
  @combine 16 148 [true,true,true] (by decide) part16a148s0111 part16a148s1111

theorem part16a148s11 : Part 16 148 [true,true] :=
  @combine 16 148 [true,true] (by decide) part16a148s011 part16a148s111

theorem part16a148s1 : Part 16 148 [true] :=
  @combine 16 148 [true] (by decide) part16a148s01 part16a148s11

theorem part16a148s : Part 16 148 [] :=
  @combine 16 148 [] (by decide) part16a148s0 part16a148s1

theorem row16a148n1 : Block 16 148 1 :=
  by
    intro i hl hu
    rw [show i=148 by omega]
    exact finish part16a148s

theorem part16a149s0000 : Part 16 149 [false,false,false,false] :=
  @free_part 149 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0000)

theorem part16a149s1000 : Part 16 149 [true,false,false,false] :=
  @free_part 149 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1000)

theorem part16a149s000 : Part 16 149 [false,false,false] :=
  @combine 16 149 [false,false,false] (by decide) part16a149s0000 part16a149s1000

theorem part16a149s0100 : Part 16 149 [false,true,false,false] :=
  @free_part 149 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0100)

theorem part16a149s1100 : Part 16 149 [true,true,false,false] :=
  @free_part 149 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1100)

theorem part16a149s100 : Part 16 149 [true,false,false] :=
  @combine 16 149 [true,false,false] (by decide) part16a149s0100 part16a149s1100

theorem part16a149s00 : Part 16 149 [false,false] :=
  @combine 16 149 [false,false] (by decide) part16a149s000 part16a149s100

theorem part16a149s0010 : Part 16 149 [false,false,true,false] :=
  @free_part 149 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0010)

theorem part16a149s1010 : Part 16 149 [true,false,true,false] :=
  @free_part 149 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1010)

theorem part16a149s010 : Part 16 149 [false,true,false] :=
  @combine 16 149 [false,true,false] (by decide) part16a149s0010 part16a149s1010

theorem part16a149s0110 : Part 16 149 [false,true,true,false] :=
  @free_part 149 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0110)

theorem part16a149s1110 : Part 16 149 [true,true,true,false] :=
  @free_part 149 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1110)

theorem part16a149s110 : Part 16 149 [true,true,false] :=
  @combine 16 149 [true,true,false] (by decide) part16a149s0110 part16a149s1110

theorem part16a149s10 : Part 16 149 [true,false] :=
  @combine 16 149 [true,false] (by decide) part16a149s010 part16a149s110

theorem part16a149s0 : Part 16 149 [false] :=
  @combine 16 149 [false] (by decide) part16a149s00 part16a149s10

theorem part16a149s0001 : Part 16 149 [false,false,false,true] :=
  @free_part 149 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0001)

theorem part16a149s1001 : Part 16 149 [true,false,false,true] :=
  @free_part 149 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1001)

theorem part16a149s001 : Part 16 149 [false,false,true] :=
  @combine 16 149 [false,false,true] (by decide) part16a149s0001 part16a149s1001

theorem part16a149s0101 : Part 16 149 [false,true,false,true] :=
  @free_part 149 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0101)

theorem part16a149s1101 : Part 16 149 [true,true,false,true] :=
  @free_part 149 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1101)

theorem part16a149s101 : Part 16 149 [true,false,true] :=
  @combine 16 149 [true,false,true] (by decide) part16a149s0101 part16a149s1101

theorem part16a149s01 : Part 16 149 [false,true] :=
  @combine 16 149 [false,true] (by decide) part16a149s001 part16a149s101

theorem part16a149s0011 : Part 16 149 [false,false,true,true] :=
  @free_part 149 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0011)

theorem part16a149s1011 : Part 16 149 [true,false,true,true] :=
  @free_part 149 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1011)

theorem part16a149s011 : Part 16 149 [false,true,true] :=
  @combine 16 149 [false,true,true] (by decide) part16a149s0011 part16a149s1011

theorem part16a149s0111 : Part 16 149 [false,true,true,true] :=
  @free_part 149 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s0111)

theorem part16a149s1111 : Part 16 149 [true,true,true,true] :=
  @free_part 149 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a149s1111)

theorem part16a149s111 : Part 16 149 [true,true,true] :=
  @combine 16 149 [true,true,true] (by decide) part16a149s0111 part16a149s1111

theorem part16a149s11 : Part 16 149 [true,true] :=
  @combine 16 149 [true,true] (by decide) part16a149s011 part16a149s111

theorem part16a149s1 : Part 16 149 [true] :=
  @combine 16 149 [true] (by decide) part16a149s01 part16a149s11

theorem part16a149s : Part 16 149 [] :=
  @combine 16 149 [] (by decide) part16a149s0 part16a149s1

theorem row16a149n1 : Block 16 149 1 :=
  by
    intro i hl hu
    rw [show i=149 by omega]
    exact finish part16a149s

theorem part16a150s0000 : Part 16 150 [false,false,false,false] :=
  @free_part 150 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0000)

theorem part16a150s1000 : Part 16 150 [true,false,false,false] :=
  @free_part 150 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1000)

theorem part16a150s000 : Part 16 150 [false,false,false] :=
  @combine 16 150 [false,false,false] (by decide) part16a150s0000 part16a150s1000

theorem part16a150s0100 : Part 16 150 [false,true,false,false] :=
  @free_part 150 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0100)

theorem part16a150s1100 : Part 16 150 [true,true,false,false] :=
  @free_part 150 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1100)

theorem part16a150s100 : Part 16 150 [true,false,false] :=
  @combine 16 150 [true,false,false] (by decide) part16a150s0100 part16a150s1100

theorem part16a150s00 : Part 16 150 [false,false] :=
  @combine 16 150 [false,false] (by decide) part16a150s000 part16a150s100

theorem part16a150s0010 : Part 16 150 [false,false,true,false] :=
  @free_part 150 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0010)

theorem part16a150s1010 : Part 16 150 [true,false,true,false] :=
  @free_part 150 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1010)

theorem part16a150s010 : Part 16 150 [false,true,false] :=
  @combine 16 150 [false,true,false] (by decide) part16a150s0010 part16a150s1010

theorem part16a150s0110 : Part 16 150 [false,true,true,false] :=
  @free_part 150 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0110)

theorem part16a150s1110 : Part 16 150 [true,true,true,false] :=
  @free_part 150 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1110)

theorem part16a150s110 : Part 16 150 [true,true,false] :=
  @combine 16 150 [true,true,false] (by decide) part16a150s0110 part16a150s1110

theorem part16a150s10 : Part 16 150 [true,false] :=
  @combine 16 150 [true,false] (by decide) part16a150s010 part16a150s110

theorem part16a150s0 : Part 16 150 [false] :=
  @combine 16 150 [false] (by decide) part16a150s00 part16a150s10

theorem part16a150s0001 : Part 16 150 [false,false,false,true] :=
  @free_part 150 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0001)

theorem part16a150s1001 : Part 16 150 [true,false,false,true] :=
  @free_part 150 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1001)

theorem part16a150s001 : Part 16 150 [false,false,true] :=
  @combine 16 150 [false,false,true] (by decide) part16a150s0001 part16a150s1001

theorem part16a150s0101 : Part 16 150 [false,true,false,true] :=
  @free_part 150 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0101)

theorem part16a150s1101 : Part 16 150 [true,true,false,true] :=
  @free_part 150 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1101)

theorem part16a150s101 : Part 16 150 [true,false,true] :=
  @combine 16 150 [true,false,true] (by decide) part16a150s0101 part16a150s1101

theorem part16a150s01 : Part 16 150 [false,true] :=
  @combine 16 150 [false,true] (by decide) part16a150s001 part16a150s101

theorem part16a150s0011 : Part 16 150 [false,false,true,true] :=
  @free_part 150 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0011)

theorem part16a150s1011 : Part 16 150 [true,false,true,true] :=
  @free_part 150 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1011)

theorem part16a150s011 : Part 16 150 [false,true,true] :=
  @combine 16 150 [false,true,true] (by decide) part16a150s0011 part16a150s1011

theorem part16a150s0111 : Part 16 150 [false,true,true,true] :=
  @free_part 150 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s0111)

theorem part16a150s1111 : Part 16 150 [true,true,true,true] :=
  @free_part 150 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a150s1111)

theorem part16a150s111 : Part 16 150 [true,true,true] :=
  @combine 16 150 [true,true,true] (by decide) part16a150s0111 part16a150s1111

theorem part16a150s11 : Part 16 150 [true,true] :=
  @combine 16 150 [true,true] (by decide) part16a150s011 part16a150s111

theorem part16a150s1 : Part 16 150 [true] :=
  @combine 16 150 [true] (by decide) part16a150s01 part16a150s11

theorem part16a150s : Part 16 150 [] :=
  @combine 16 150 [] (by decide) part16a150s0 part16a150s1

theorem row16a150n1 : Block 16 150 1 :=
  by
    intro i hl hu
    rw [show i=150 by omega]
    exact finish part16a150s

theorem row16a149n2 : Block 16 149 2 :=
  @merge 16 149 1 1 row16a149n1 row16a150n1

theorem row16a148n3 : Block 16 148 3 :=
  @merge 16 148 1 2 row16a148n1 row16a149n2

theorem row16a146n5 : Block 16 146 5 :=
  @merge 16 146 2 3 row16a146n2 row16a148n3

theorem row16a142n9 : Block 16 142 9 :=
  @merge 16 142 4 5 row16a142n4 row16a146n5

theorem part16a151s0000 : Part 16 151 [false,false,false,false] :=
  @free_part 151 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0000)

theorem part16a151s1000 : Part 16 151 [true,false,false,false] :=
  @free_part 151 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1000)

theorem part16a151s000 : Part 16 151 [false,false,false] :=
  @combine 16 151 [false,false,false] (by decide) part16a151s0000 part16a151s1000

theorem part16a151s0100 : Part 16 151 [false,true,false,false] :=
  @free_part 151 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0100)

theorem part16a151s1100 : Part 16 151 [true,true,false,false] :=
  @free_part 151 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1100)

theorem part16a151s100 : Part 16 151 [true,false,false] :=
  @combine 16 151 [true,false,false] (by decide) part16a151s0100 part16a151s1100

theorem part16a151s00 : Part 16 151 [false,false] :=
  @combine 16 151 [false,false] (by decide) part16a151s000 part16a151s100

theorem part16a151s0010 : Part 16 151 [false,false,true,false] :=
  @free_part 151 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0010)

theorem part16a151s1010 : Part 16 151 [true,false,true,false] :=
  @free_part 151 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1010)

theorem part16a151s010 : Part 16 151 [false,true,false] :=
  @combine 16 151 [false,true,false] (by decide) part16a151s0010 part16a151s1010

theorem part16a151s0110 : Part 16 151 [false,true,true,false] :=
  @free_part 151 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0110)

theorem part16a151s1110 : Part 16 151 [true,true,true,false] :=
  @free_part 151 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1110)

theorem part16a151s110 : Part 16 151 [true,true,false] :=
  @combine 16 151 [true,true,false] (by decide) part16a151s0110 part16a151s1110

theorem part16a151s10 : Part 16 151 [true,false] :=
  @combine 16 151 [true,false] (by decide) part16a151s010 part16a151s110

theorem part16a151s0 : Part 16 151 [false] :=
  @combine 16 151 [false] (by decide) part16a151s00 part16a151s10

theorem part16a151s0001 : Part 16 151 [false,false,false,true] :=
  @free_part 151 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0001)

theorem part16a151s1001 : Part 16 151 [true,false,false,true] :=
  @free_part 151 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1001)

theorem part16a151s001 : Part 16 151 [false,false,true] :=
  @combine 16 151 [false,false,true] (by decide) part16a151s0001 part16a151s1001

theorem part16a151s0101 : Part 16 151 [false,true,false,true] :=
  @free_part 151 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0101)

theorem part16a151s1101 : Part 16 151 [true,true,false,true] :=
  @free_part 151 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1101)

theorem part16a151s101 : Part 16 151 [true,false,true] :=
  @combine 16 151 [true,false,true] (by decide) part16a151s0101 part16a151s1101

theorem part16a151s01 : Part 16 151 [false,true] :=
  @combine 16 151 [false,true] (by decide) part16a151s001 part16a151s101

theorem part16a151s0011 : Part 16 151 [false,false,true,true] :=
  @free_part 151 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0011)

theorem part16a151s1011 : Part 16 151 [true,false,true,true] :=
  @free_part 151 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1011)

theorem part16a151s011 : Part 16 151 [false,true,true] :=
  @combine 16 151 [false,true,true] (by decide) part16a151s0011 part16a151s1011

theorem part16a151s0111 : Part 16 151 [false,true,true,true] :=
  @free_part 151 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s0111)

theorem part16a151s1111 : Part 16 151 [true,true,true,true] :=
  @free_part 151 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a151s1111)

theorem part16a151s111 : Part 16 151 [true,true,true] :=
  @combine 16 151 [true,true,true] (by decide) part16a151s0111 part16a151s1111

theorem part16a151s11 : Part 16 151 [true,true] :=
  @combine 16 151 [true,true] (by decide) part16a151s011 part16a151s111

theorem part16a151s1 : Part 16 151 [true] :=
  @combine 16 151 [true] (by decide) part16a151s01 part16a151s11

theorem part16a151s : Part 16 151 [] :=
  @combine 16 151 [] (by decide) part16a151s0 part16a151s1

theorem row16a151n1 : Block 16 151 1 :=
  by
    intro i hl hu
    rw [show i=151 by omega]
    exact finish part16a151s

theorem part16a152s0000 : Part 16 152 [false,false,false,false] :=
  @free_part 152 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0000)

theorem part16a152s1000 : Part 16 152 [true,false,false,false] :=
  @free_part 152 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1000)

theorem part16a152s000 : Part 16 152 [false,false,false] :=
  @combine 16 152 [false,false,false] (by decide) part16a152s0000 part16a152s1000

theorem part16a152s0100 : Part 16 152 [false,true,false,false] :=
  @free_part 152 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0100)

theorem part16a152s1100 : Part 16 152 [true,true,false,false] :=
  @free_part 152 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1100)

theorem part16a152s100 : Part 16 152 [true,false,false] :=
  @combine 16 152 [true,false,false] (by decide) part16a152s0100 part16a152s1100

theorem part16a152s00 : Part 16 152 [false,false] :=
  @combine 16 152 [false,false] (by decide) part16a152s000 part16a152s100

theorem part16a152s0010 : Part 16 152 [false,false,true,false] :=
  @free_part 152 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0010)

theorem part16a152s1010 : Part 16 152 [true,false,true,false] :=
  @free_part 152 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1010)

theorem part16a152s010 : Part 16 152 [false,true,false] :=
  @combine 16 152 [false,true,false] (by decide) part16a152s0010 part16a152s1010

theorem part16a152s0110 : Part 16 152 [false,true,true,false] :=
  @free_part 152 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0110)

theorem part16a152s1110 : Part 16 152 [true,true,true,false] :=
  @free_part 152 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1110)

theorem part16a152s110 : Part 16 152 [true,true,false] :=
  @combine 16 152 [true,true,false] (by decide) part16a152s0110 part16a152s1110

theorem part16a152s10 : Part 16 152 [true,false] :=
  @combine 16 152 [true,false] (by decide) part16a152s010 part16a152s110

theorem part16a152s0 : Part 16 152 [false] :=
  @combine 16 152 [false] (by decide) part16a152s00 part16a152s10

theorem part16a152s0001 : Part 16 152 [false,false,false,true] :=
  @free_part 152 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0001)

theorem part16a152s1001 : Part 16 152 [true,false,false,true] :=
  @free_part 152 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1001)

theorem part16a152s001 : Part 16 152 [false,false,true] :=
  @combine 16 152 [false,false,true] (by decide) part16a152s0001 part16a152s1001

theorem part16a152s0101 : Part 16 152 [false,true,false,true] :=
  @free_part 152 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0101)

theorem part16a152s1101 : Part 16 152 [true,true,false,true] :=
  @free_part 152 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1101)

theorem part16a152s101 : Part 16 152 [true,false,true] :=
  @combine 16 152 [true,false,true] (by decide) part16a152s0101 part16a152s1101

theorem part16a152s01 : Part 16 152 [false,true] :=
  @combine 16 152 [false,true] (by decide) part16a152s001 part16a152s101

theorem part16a152s0011 : Part 16 152 [false,false,true,true] :=
  @free_part 152 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0011)

theorem part16a152s1011 : Part 16 152 [true,false,true,true] :=
  @free_part 152 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1011)

theorem part16a152s011 : Part 16 152 [false,true,true] :=
  @combine 16 152 [false,true,true] (by decide) part16a152s0011 part16a152s1011

theorem part16a152s0111 : Part 16 152 [false,true,true,true] :=
  @free_part 152 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s0111)

theorem part16a152s1111 : Part 16 152 [true,true,true,true] :=
  @free_part 152 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a152s1111)

theorem part16a152s111 : Part 16 152 [true,true,true] :=
  @combine 16 152 [true,true,true] (by decide) part16a152s0111 part16a152s1111

theorem part16a152s11 : Part 16 152 [true,true] :=
  @combine 16 152 [true,true] (by decide) part16a152s011 part16a152s111

theorem part16a152s1 : Part 16 152 [true] :=
  @combine 16 152 [true] (by decide) part16a152s01 part16a152s11

theorem part16a152s : Part 16 152 [] :=
  @combine 16 152 [] (by decide) part16a152s0 part16a152s1

theorem row16a152n1 : Block 16 152 1 :=
  by
    intro i hl hu
    rw [show i=152 by omega]
    exact finish part16a152s

theorem row16a151n2 : Block 16 151 2 :=
  @merge 16 151 1 1 row16a151n1 row16a152n1

theorem part16a153s0000 : Part 16 153 [false,false,false,false] :=
  @free_part 153 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0000)

theorem part16a153s1000 : Part 16 153 [true,false,false,false] :=
  @free_part 153 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1000)

theorem part16a153s000 : Part 16 153 [false,false,false] :=
  @combine 16 153 [false,false,false] (by decide) part16a153s0000 part16a153s1000

theorem part16a153s0100 : Part 16 153 [false,true,false,false] :=
  @free_part 153 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0100)

theorem part16a153s1100 : Part 16 153 [true,true,false,false] :=
  @free_part 153 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1100)

theorem part16a153s100 : Part 16 153 [true,false,false] :=
  @combine 16 153 [true,false,false] (by decide) part16a153s0100 part16a153s1100

theorem part16a153s00 : Part 16 153 [false,false] :=
  @combine 16 153 [false,false] (by decide) part16a153s000 part16a153s100

theorem part16a153s0010 : Part 16 153 [false,false,true,false] :=
  @free_part 153 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0010)

theorem part16a153s1010 : Part 16 153 [true,false,true,false] :=
  @free_part 153 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1010)

theorem part16a153s010 : Part 16 153 [false,true,false] :=
  @combine 16 153 [false,true,false] (by decide) part16a153s0010 part16a153s1010

theorem part16a153s0110 : Part 16 153 [false,true,true,false] :=
  @free_part 153 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0110)

theorem part16a153s1110 : Part 16 153 [true,true,true,false] :=
  @free_part 153 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1110)

theorem part16a153s110 : Part 16 153 [true,true,false] :=
  @combine 16 153 [true,true,false] (by decide) part16a153s0110 part16a153s1110

theorem part16a153s10 : Part 16 153 [true,false] :=
  @combine 16 153 [true,false] (by decide) part16a153s010 part16a153s110

theorem part16a153s0 : Part 16 153 [false] :=
  @combine 16 153 [false] (by decide) part16a153s00 part16a153s10

theorem part16a153s0001 : Part 16 153 [false,false,false,true] :=
  @free_part 153 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0001)

theorem part16a153s1001 : Part 16 153 [true,false,false,true] :=
  @free_part 153 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1001)

theorem part16a153s001 : Part 16 153 [false,false,true] :=
  @combine 16 153 [false,false,true] (by decide) part16a153s0001 part16a153s1001

theorem part16a153s0101 : Part 16 153 [false,true,false,true] :=
  @free_part 153 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0101)

theorem part16a153s1101 : Part 16 153 [true,true,false,true] :=
  @free_part 153 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1101)

theorem part16a153s101 : Part 16 153 [true,false,true] :=
  @combine 16 153 [true,false,true] (by decide) part16a153s0101 part16a153s1101

theorem part16a153s01 : Part 16 153 [false,true] :=
  @combine 16 153 [false,true] (by decide) part16a153s001 part16a153s101

theorem part16a153s0011 : Part 16 153 [false,false,true,true] :=
  @free_part 153 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0011)

theorem part16a153s1011 : Part 16 153 [true,false,true,true] :=
  @free_part 153 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1011)

theorem part16a153s011 : Part 16 153 [false,true,true] :=
  @combine 16 153 [false,true,true] (by decide) part16a153s0011 part16a153s1011

theorem part16a153s0111 : Part 16 153 [false,true,true,true] :=
  @free_part 153 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s0111)

theorem part16a153s1111 : Part 16 153 [true,true,true,true] :=
  @free_part 153 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a153s1111)

theorem part16a153s111 : Part 16 153 [true,true,true] :=
  @combine 16 153 [true,true,true] (by decide) part16a153s0111 part16a153s1111

theorem part16a153s11 : Part 16 153 [true,true] :=
  @combine 16 153 [true,true] (by decide) part16a153s011 part16a153s111

theorem part16a153s1 : Part 16 153 [true] :=
  @combine 16 153 [true] (by decide) part16a153s01 part16a153s11

theorem part16a153s : Part 16 153 [] :=
  @combine 16 153 [] (by decide) part16a153s0 part16a153s1

theorem row16a153n1 : Block 16 153 1 :=
  by
    intro i hl hu
    rw [show i=153 by omega]
    exact finish part16a153s

theorem part16a154s0000 : Part 16 154 [false,false,false,false] :=
  @free_part 154 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0000)

theorem part16a154s1000 : Part 16 154 [true,false,false,false] :=
  @free_part 154 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1000)

theorem part16a154s000 : Part 16 154 [false,false,false] :=
  @combine 16 154 [false,false,false] (by decide) part16a154s0000 part16a154s1000

theorem part16a154s0100 : Part 16 154 [false,true,false,false] :=
  @free_part 154 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0100)

theorem part16a154s1100 : Part 16 154 [true,true,false,false] :=
  @free_part 154 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1100)

theorem part16a154s100 : Part 16 154 [true,false,false] :=
  @combine 16 154 [true,false,false] (by decide) part16a154s0100 part16a154s1100

theorem part16a154s00 : Part 16 154 [false,false] :=
  @combine 16 154 [false,false] (by decide) part16a154s000 part16a154s100

theorem part16a154s0010 : Part 16 154 [false,false,true,false] :=
  @free_part 154 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0010)

theorem part16a154s1010 : Part 16 154 [true,false,true,false] :=
  @free_part 154 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1010)

theorem part16a154s010 : Part 16 154 [false,true,false] :=
  @combine 16 154 [false,true,false] (by decide) part16a154s0010 part16a154s1010

theorem part16a154s0110 : Part 16 154 [false,true,true,false] :=
  @free_part 154 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0110)

theorem part16a154s1110 : Part 16 154 [true,true,true,false] :=
  @free_part 154 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1110)

theorem part16a154s110 : Part 16 154 [true,true,false] :=
  @combine 16 154 [true,true,false] (by decide) part16a154s0110 part16a154s1110

theorem part16a154s10 : Part 16 154 [true,false] :=
  @combine 16 154 [true,false] (by decide) part16a154s010 part16a154s110

theorem part16a154s0 : Part 16 154 [false] :=
  @combine 16 154 [false] (by decide) part16a154s00 part16a154s10

theorem part16a154s0001 : Part 16 154 [false,false,false,true] :=
  @free_part 154 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0001)

theorem part16a154s1001 : Part 16 154 [true,false,false,true] :=
  @free_part 154 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1001)

theorem part16a154s001 : Part 16 154 [false,false,true] :=
  @combine 16 154 [false,false,true] (by decide) part16a154s0001 part16a154s1001

theorem part16a154s0101 : Part 16 154 [false,true,false,true] :=
  @free_part 154 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0101)

theorem part16a154s1101 : Part 16 154 [true,true,false,true] :=
  @free_part 154 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1101)

theorem part16a154s101 : Part 16 154 [true,false,true] :=
  @combine 16 154 [true,false,true] (by decide) part16a154s0101 part16a154s1101

theorem part16a154s01 : Part 16 154 [false,true] :=
  @combine 16 154 [false,true] (by decide) part16a154s001 part16a154s101

theorem part16a154s0011 : Part 16 154 [false,false,true,true] :=
  @free_part 154 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0011)

theorem part16a154s1011 : Part 16 154 [true,false,true,true] :=
  @free_part 154 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1011)

theorem part16a154s011 : Part 16 154 [false,true,true] :=
  @combine 16 154 [false,true,true] (by decide) part16a154s0011 part16a154s1011

theorem part16a154s0111 : Part 16 154 [false,true,true,true] :=
  @free_part 154 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s0111)

theorem part16a154s1111 : Part 16 154 [true,true,true,true] :=
  @free_part 154 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a154s1111)

theorem part16a154s111 : Part 16 154 [true,true,true] :=
  @combine 16 154 [true,true,true] (by decide) part16a154s0111 part16a154s1111

theorem part16a154s11 : Part 16 154 [true,true] :=
  @combine 16 154 [true,true] (by decide) part16a154s011 part16a154s111

theorem part16a154s1 : Part 16 154 [true] :=
  @combine 16 154 [true] (by decide) part16a154s01 part16a154s11

theorem part16a154s : Part 16 154 [] :=
  @combine 16 154 [] (by decide) part16a154s0 part16a154s1

theorem row16a154n1 : Block 16 154 1 :=
  by
    intro i hl hu
    rw [show i=154 by omega]
    exact finish part16a154s

theorem row16a153n2 : Block 16 153 2 :=
  @merge 16 153 1 1 row16a153n1 row16a154n1

theorem row16a151n4 : Block 16 151 4 :=
  @merge 16 151 2 2 row16a151n2 row16a153n2

theorem part16a155s0000 : Part 16 155 [false,false,false,false] :=
  @free_part 155 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0000)

theorem part16a155s1000 : Part 16 155 [true,false,false,false] :=
  @free_part 155 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1000)

theorem part16a155s000 : Part 16 155 [false,false,false] :=
  @combine 16 155 [false,false,false] (by decide) part16a155s0000 part16a155s1000

theorem part16a155s0100 : Part 16 155 [false,true,false,false] :=
  @free_part 155 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0100)

theorem part16a155s1100 : Part 16 155 [true,true,false,false] :=
  @free_part 155 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1100)

theorem part16a155s100 : Part 16 155 [true,false,false] :=
  @combine 16 155 [true,false,false] (by decide) part16a155s0100 part16a155s1100

theorem part16a155s00 : Part 16 155 [false,false] :=
  @combine 16 155 [false,false] (by decide) part16a155s000 part16a155s100

theorem part16a155s0010 : Part 16 155 [false,false,true,false] :=
  @free_part 155 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0010)

theorem part16a155s1010 : Part 16 155 [true,false,true,false] :=
  @free_part 155 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1010)

theorem part16a155s010 : Part 16 155 [false,true,false] :=
  @combine 16 155 [false,true,false] (by decide) part16a155s0010 part16a155s1010

theorem part16a155s0110 : Part 16 155 [false,true,true,false] :=
  @free_part 155 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0110)

theorem part16a155s1110 : Part 16 155 [true,true,true,false] :=
  @free_part 155 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1110)

theorem part16a155s110 : Part 16 155 [true,true,false] :=
  @combine 16 155 [true,true,false] (by decide) part16a155s0110 part16a155s1110

theorem part16a155s10 : Part 16 155 [true,false] :=
  @combine 16 155 [true,false] (by decide) part16a155s010 part16a155s110

theorem part16a155s0 : Part 16 155 [false] :=
  @combine 16 155 [false] (by decide) part16a155s00 part16a155s10

theorem part16a155s0001 : Part 16 155 [false,false,false,true] :=
  @free_part 155 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0001)

theorem part16a155s1001 : Part 16 155 [true,false,false,true] :=
  @free_part 155 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1001)

theorem part16a155s001 : Part 16 155 [false,false,true] :=
  @combine 16 155 [false,false,true] (by decide) part16a155s0001 part16a155s1001

theorem part16a155s0101 : Part 16 155 [false,true,false,true] :=
  @free_part 155 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0101)

theorem part16a155s1101 : Part 16 155 [true,true,false,true] :=
  @free_part 155 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1101)

theorem part16a155s101 : Part 16 155 [true,false,true] :=
  @combine 16 155 [true,false,true] (by decide) part16a155s0101 part16a155s1101

theorem part16a155s01 : Part 16 155 [false,true] :=
  @combine 16 155 [false,true] (by decide) part16a155s001 part16a155s101

theorem part16a155s0011 : Part 16 155 [false,false,true,true] :=
  @free_part 155 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0011)

theorem part16a155s1011 : Part 16 155 [true,false,true,true] :=
  @free_part 155 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1011)

theorem part16a155s011 : Part 16 155 [false,true,true] :=
  @combine 16 155 [false,true,true] (by decide) part16a155s0011 part16a155s1011

theorem part16a155s0111 : Part 16 155 [false,true,true,true] :=
  @free_part 155 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s0111)

theorem part16a155s1111 : Part 16 155 [true,true,true,true] :=
  @free_part 155 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a155s1111)

theorem part16a155s111 : Part 16 155 [true,true,true] :=
  @combine 16 155 [true,true,true] (by decide) part16a155s0111 part16a155s1111

theorem part16a155s11 : Part 16 155 [true,true] :=
  @combine 16 155 [true,true] (by decide) part16a155s011 part16a155s111

theorem part16a155s1 : Part 16 155 [true] :=
  @combine 16 155 [true] (by decide) part16a155s01 part16a155s11

theorem part16a155s : Part 16 155 [] :=
  @combine 16 155 [] (by decide) part16a155s0 part16a155s1

theorem row16a155n1 : Block 16 155 1 :=
  by
    intro i hl hu
    rw [show i=155 by omega]
    exact finish part16a155s

theorem part16a156s0000 : Part 16 156 [false,false,false,false] :=
  @free_part 156 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0000)

theorem part16a156s1000 : Part 16 156 [true,false,false,false] :=
  @free_part 156 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1000)

theorem part16a156s000 : Part 16 156 [false,false,false] :=
  @combine 16 156 [false,false,false] (by decide) part16a156s0000 part16a156s1000

theorem part16a156s0100 : Part 16 156 [false,true,false,false] :=
  @free_part 156 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0100)

theorem part16a156s1100 : Part 16 156 [true,true,false,false] :=
  @free_part 156 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1100)

theorem part16a156s100 : Part 16 156 [true,false,false] :=
  @combine 16 156 [true,false,false] (by decide) part16a156s0100 part16a156s1100

theorem part16a156s00 : Part 16 156 [false,false] :=
  @combine 16 156 [false,false] (by decide) part16a156s000 part16a156s100

theorem part16a156s0010 : Part 16 156 [false,false,true,false] :=
  @free_part 156 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0010)

theorem part16a156s1010 : Part 16 156 [true,false,true,false] :=
  @free_part 156 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1010)

theorem part16a156s010 : Part 16 156 [false,true,false] :=
  @combine 16 156 [false,true,false] (by decide) part16a156s0010 part16a156s1010

theorem part16a156s0110 : Part 16 156 [false,true,true,false] :=
  @free_part 156 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0110)

theorem part16a156s1110 : Part 16 156 [true,true,true,false] :=
  @free_part 156 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1110)

theorem part16a156s110 : Part 16 156 [true,true,false] :=
  @combine 16 156 [true,true,false] (by decide) part16a156s0110 part16a156s1110

theorem part16a156s10 : Part 16 156 [true,false] :=
  @combine 16 156 [true,false] (by decide) part16a156s010 part16a156s110

theorem part16a156s0 : Part 16 156 [false] :=
  @combine 16 156 [false] (by decide) part16a156s00 part16a156s10

theorem part16a156s0001 : Part 16 156 [false,false,false,true] :=
  @free_part 156 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0001)

theorem part16a156s1001 : Part 16 156 [true,false,false,true] :=
  @free_part 156 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1001)

theorem part16a156s001 : Part 16 156 [false,false,true] :=
  @combine 16 156 [false,false,true] (by decide) part16a156s0001 part16a156s1001

theorem part16a156s0101 : Part 16 156 [false,true,false,true] :=
  @free_part 156 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0101)

theorem part16a156s1101 : Part 16 156 [true,true,false,true] :=
  @free_part 156 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1101)

theorem part16a156s101 : Part 16 156 [true,false,true] :=
  @combine 16 156 [true,false,true] (by decide) part16a156s0101 part16a156s1101

theorem part16a156s01 : Part 16 156 [false,true] :=
  @combine 16 156 [false,true] (by decide) part16a156s001 part16a156s101

theorem part16a156s0011 : Part 16 156 [false,false,true,true] :=
  @free_part 156 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0011)

theorem part16a156s1011 : Part 16 156 [true,false,true,true] :=
  @free_part 156 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1011)

theorem part16a156s011 : Part 16 156 [false,true,true] :=
  @combine 16 156 [false,true,true] (by decide) part16a156s0011 part16a156s1011

theorem part16a156s0111 : Part 16 156 [false,true,true,true] :=
  @free_part 156 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s0111)

theorem part16a156s1111 : Part 16 156 [true,true,true,true] :=
  @free_part 156 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a156s1111)

theorem part16a156s111 : Part 16 156 [true,true,true] :=
  @combine 16 156 [true,true,true] (by decide) part16a156s0111 part16a156s1111

theorem part16a156s11 : Part 16 156 [true,true] :=
  @combine 16 156 [true,true] (by decide) part16a156s011 part16a156s111

theorem part16a156s1 : Part 16 156 [true] :=
  @combine 16 156 [true] (by decide) part16a156s01 part16a156s11

theorem part16a156s : Part 16 156 [] :=
  @combine 16 156 [] (by decide) part16a156s0 part16a156s1

theorem row16a156n1 : Block 16 156 1 :=
  by
    intro i hl hu
    rw [show i=156 by omega]
    exact finish part16a156s

theorem row16a155n2 : Block 16 155 2 :=
  @merge 16 155 1 1 row16a155n1 row16a156n1

theorem part16a157s0000 : Part 16 157 [false,false,false,false] :=
  @free_part 157 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0000)

theorem part16a157s1000 : Part 16 157 [true,false,false,false] :=
  @free_part 157 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1000)

theorem part16a157s000 : Part 16 157 [false,false,false] :=
  @combine 16 157 [false,false,false] (by decide) part16a157s0000 part16a157s1000

theorem part16a157s0100 : Part 16 157 [false,true,false,false] :=
  @free_part 157 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0100)

theorem part16a157s1100 : Part 16 157 [true,true,false,false] :=
  @free_part 157 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1100)

theorem part16a157s100 : Part 16 157 [true,false,false] :=
  @combine 16 157 [true,false,false] (by decide) part16a157s0100 part16a157s1100

theorem part16a157s00 : Part 16 157 [false,false] :=
  @combine 16 157 [false,false] (by decide) part16a157s000 part16a157s100

theorem part16a157s0010 : Part 16 157 [false,false,true,false] :=
  @free_part 157 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0010)

theorem part16a157s1010 : Part 16 157 [true,false,true,false] :=
  @free_part 157 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1010)

theorem part16a157s010 : Part 16 157 [false,true,false] :=
  @combine 16 157 [false,true,false] (by decide) part16a157s0010 part16a157s1010

theorem part16a157s0110 : Part 16 157 [false,true,true,false] :=
  @free_part 157 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0110)

theorem part16a157s1110 : Part 16 157 [true,true,true,false] :=
  @free_part 157 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1110)

theorem part16a157s110 : Part 16 157 [true,true,false] :=
  @combine 16 157 [true,true,false] (by decide) part16a157s0110 part16a157s1110

theorem part16a157s10 : Part 16 157 [true,false] :=
  @combine 16 157 [true,false] (by decide) part16a157s010 part16a157s110

theorem part16a157s0 : Part 16 157 [false] :=
  @combine 16 157 [false] (by decide) part16a157s00 part16a157s10

theorem part16a157s0001 : Part 16 157 [false,false,false,true] :=
  @free_part 157 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0001)

theorem part16a157s1001 : Part 16 157 [true,false,false,true] :=
  @free_part 157 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1001)

theorem part16a157s001 : Part 16 157 [false,false,true] :=
  @combine 16 157 [false,false,true] (by decide) part16a157s0001 part16a157s1001

theorem part16a157s0101 : Part 16 157 [false,true,false,true] :=
  @free_part 157 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0101)

theorem part16a157s1101 : Part 16 157 [true,true,false,true] :=
  @free_part 157 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1101)

theorem part16a157s101 : Part 16 157 [true,false,true] :=
  @combine 16 157 [true,false,true] (by decide) part16a157s0101 part16a157s1101

theorem part16a157s01 : Part 16 157 [false,true] :=
  @combine 16 157 [false,true] (by decide) part16a157s001 part16a157s101

theorem part16a157s0011 : Part 16 157 [false,false,true,true] :=
  @free_part 157 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0011)

theorem part16a157s1011 : Part 16 157 [true,false,true,true] :=
  @free_part 157 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1011)

theorem part16a157s011 : Part 16 157 [false,true,true] :=
  @combine 16 157 [false,true,true] (by decide) part16a157s0011 part16a157s1011

theorem part16a157s0111 : Part 16 157 [false,true,true,true] :=
  @free_part 157 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s0111)

theorem part16a157s1111 : Part 16 157 [true,true,true,true] :=
  @free_part 157 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a157s1111)

theorem part16a157s111 : Part 16 157 [true,true,true] :=
  @combine 16 157 [true,true,true] (by decide) part16a157s0111 part16a157s1111

theorem part16a157s11 : Part 16 157 [true,true] :=
  @combine 16 157 [true,true] (by decide) part16a157s011 part16a157s111

theorem part16a157s1 : Part 16 157 [true] :=
  @combine 16 157 [true] (by decide) part16a157s01 part16a157s11

theorem part16a157s : Part 16 157 [] :=
  @combine 16 157 [] (by decide) part16a157s0 part16a157s1

theorem row16a157n1 : Block 16 157 1 :=
  by
    intro i hl hu
    rw [show i=157 by omega]
    exact finish part16a157s

theorem part16a158s0000 : Part 16 158 [false,false,false,false] :=
  @free_part 158 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0000)

theorem part16a158s1000 : Part 16 158 [true,false,false,false] :=
  @free_part 158 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1000)

theorem part16a158s000 : Part 16 158 [false,false,false] :=
  @combine 16 158 [false,false,false] (by decide) part16a158s0000 part16a158s1000

theorem part16a158s0100 : Part 16 158 [false,true,false,false] :=
  @free_part 158 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0100)

theorem part16a158s1100 : Part 16 158 [true,true,false,false] :=
  @free_part 158 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1100)

theorem part16a158s100 : Part 16 158 [true,false,false] :=
  @combine 16 158 [true,false,false] (by decide) part16a158s0100 part16a158s1100

theorem part16a158s00 : Part 16 158 [false,false] :=
  @combine 16 158 [false,false] (by decide) part16a158s000 part16a158s100

theorem part16a158s0010 : Part 16 158 [false,false,true,false] :=
  @free_part 158 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0010)

theorem part16a158s1010 : Part 16 158 [true,false,true,false] :=
  @free_part 158 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1010)

theorem part16a158s010 : Part 16 158 [false,true,false] :=
  @combine 16 158 [false,true,false] (by decide) part16a158s0010 part16a158s1010

theorem part16a158s0110 : Part 16 158 [false,true,true,false] :=
  @free_part 158 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0110)

theorem part16a158s1110 : Part 16 158 [true,true,true,false] :=
  @free_part 158 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1110)

theorem part16a158s110 : Part 16 158 [true,true,false] :=
  @combine 16 158 [true,true,false] (by decide) part16a158s0110 part16a158s1110

theorem part16a158s10 : Part 16 158 [true,false] :=
  @combine 16 158 [true,false] (by decide) part16a158s010 part16a158s110

theorem part16a158s0 : Part 16 158 [false] :=
  @combine 16 158 [false] (by decide) part16a158s00 part16a158s10

theorem part16a158s0001 : Part 16 158 [false,false,false,true] :=
  @free_part 158 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0001)

theorem part16a158s1001 : Part 16 158 [true,false,false,true] :=
  @free_part 158 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1001)

theorem part16a158s001 : Part 16 158 [false,false,true] :=
  @combine 16 158 [false,false,true] (by decide) part16a158s0001 part16a158s1001

theorem part16a158s0101 : Part 16 158 [false,true,false,true] :=
  @free_part 158 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0101)

theorem part16a158s1101 : Part 16 158 [true,true,false,true] :=
  @free_part 158 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1101)

theorem part16a158s101 : Part 16 158 [true,false,true] :=
  @combine 16 158 [true,false,true] (by decide) part16a158s0101 part16a158s1101

theorem part16a158s01 : Part 16 158 [false,true] :=
  @combine 16 158 [false,true] (by decide) part16a158s001 part16a158s101

theorem part16a158s0011 : Part 16 158 [false,false,true,true] :=
  @free_part 158 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0011)

theorem part16a158s1011 : Part 16 158 [true,false,true,true] :=
  @free_part 158 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1011)

theorem part16a158s011 : Part 16 158 [false,true,true] :=
  @combine 16 158 [false,true,true] (by decide) part16a158s0011 part16a158s1011

theorem part16a158s0111 : Part 16 158 [false,true,true,true] :=
  @free_part 158 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s0111)

theorem part16a158s1111 : Part 16 158 [true,true,true,true] :=
  @free_part 158 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a158s1111)

theorem part16a158s111 : Part 16 158 [true,true,true] :=
  @combine 16 158 [true,true,true] (by decide) part16a158s0111 part16a158s1111

theorem part16a158s11 : Part 16 158 [true,true] :=
  @combine 16 158 [true,true] (by decide) part16a158s011 part16a158s111

theorem part16a158s1 : Part 16 158 [true] :=
  @combine 16 158 [true] (by decide) part16a158s01 part16a158s11

theorem part16a158s : Part 16 158 [] :=
  @combine 16 158 [] (by decide) part16a158s0 part16a158s1

theorem row16a158n1 : Block 16 158 1 :=
  by
    intro i hl hu
    rw [show i=158 by omega]
    exact finish part16a158s

theorem part16a159s0000 : Part 16 159 [false,false,false,false] :=
  @free_part 159 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0000)

theorem part16a159s1000 : Part 16 159 [true,false,false,false] :=
  @free_part 159 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1000)

theorem part16a159s000 : Part 16 159 [false,false,false] :=
  @combine 16 159 [false,false,false] (by decide) part16a159s0000 part16a159s1000

theorem part16a159s0100 : Part 16 159 [false,true,false,false] :=
  @free_part 159 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0100)

theorem part16a159s1100 : Part 16 159 [true,true,false,false] :=
  @free_part 159 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1100)

theorem part16a159s100 : Part 16 159 [true,false,false] :=
  @combine 16 159 [true,false,false] (by decide) part16a159s0100 part16a159s1100

theorem part16a159s00 : Part 16 159 [false,false] :=
  @combine 16 159 [false,false] (by decide) part16a159s000 part16a159s100

theorem part16a159s0010 : Part 16 159 [false,false,true,false] :=
  @free_part 159 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0010)

theorem part16a159s1010 : Part 16 159 [true,false,true,false] :=
  @free_part 159 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1010)

theorem part16a159s010 : Part 16 159 [false,true,false] :=
  @combine 16 159 [false,true,false] (by decide) part16a159s0010 part16a159s1010

theorem part16a159s0110 : Part 16 159 [false,true,true,false] :=
  @free_part 159 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0110)

theorem part16a159s1110 : Part 16 159 [true,true,true,false] :=
  @free_part 159 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1110)

theorem part16a159s110 : Part 16 159 [true,true,false] :=
  @combine 16 159 [true,true,false] (by decide) part16a159s0110 part16a159s1110

theorem part16a159s10 : Part 16 159 [true,false] :=
  @combine 16 159 [true,false] (by decide) part16a159s010 part16a159s110

theorem part16a159s0 : Part 16 159 [false] :=
  @combine 16 159 [false] (by decide) part16a159s00 part16a159s10

theorem part16a159s0001 : Part 16 159 [false,false,false,true] :=
  @free_part 159 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0001)

theorem part16a159s1001 : Part 16 159 [true,false,false,true] :=
  @free_part 159 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1001)

theorem part16a159s001 : Part 16 159 [false,false,true] :=
  @combine 16 159 [false,false,true] (by decide) part16a159s0001 part16a159s1001

theorem part16a159s0101 : Part 16 159 [false,true,false,true] :=
  @free_part 159 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0101)

theorem part16a159s1101 : Part 16 159 [true,true,false,true] :=
  @free_part 159 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1101)

theorem part16a159s101 : Part 16 159 [true,false,true] :=
  @combine 16 159 [true,false,true] (by decide) part16a159s0101 part16a159s1101

theorem part16a159s01 : Part 16 159 [false,true] :=
  @combine 16 159 [false,true] (by decide) part16a159s001 part16a159s101

theorem part16a159s0011 : Part 16 159 [false,false,true,true] :=
  @free_part 159 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0011)

theorem part16a159s1011 : Part 16 159 [true,false,true,true] :=
  @free_part 159 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1011)

theorem part16a159s011 : Part 16 159 [false,true,true] :=
  @combine 16 159 [false,true,true] (by decide) part16a159s0011 part16a159s1011

theorem part16a159s0111 : Part 16 159 [false,true,true,true] :=
  @free_part 159 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s0111)

theorem part16a159s1111 : Part 16 159 [true,true,true,true] :=
  @free_part 159 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a159s1111)

theorem part16a159s111 : Part 16 159 [true,true,true] :=
  @combine 16 159 [true,true,true] (by decide) part16a159s0111 part16a159s1111

theorem part16a159s11 : Part 16 159 [true,true] :=
  @combine 16 159 [true,true] (by decide) part16a159s011 part16a159s111

theorem part16a159s1 : Part 16 159 [true] :=
  @combine 16 159 [true] (by decide) part16a159s01 part16a159s11

theorem part16a159s : Part 16 159 [] :=
  @combine 16 159 [] (by decide) part16a159s0 part16a159s1

theorem row16a159n1 : Block 16 159 1 :=
  by
    intro i hl hu
    rw [show i=159 by omega]
    exact finish part16a159s

theorem row16a158n2 : Block 16 158 2 :=
  @merge 16 158 1 1 row16a158n1 row16a159n1

theorem row16a157n3 : Block 16 157 3 :=
  @merge 16 157 1 2 row16a157n1 row16a158n2

theorem row16a155n5 : Block 16 155 5 :=
  @merge 16 155 2 3 row16a155n2 row16a157n3

theorem row16a151n9 : Block 16 151 9 :=
  @merge 16 151 4 5 row16a151n4 row16a155n5

theorem part16a160s0000 : Part 16 160 [false,false,false,false] :=
  @free_part 160 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0000)

theorem part16a160s1000 : Part 16 160 [true,false,false,false] :=
  @free_part 160 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1000)

theorem part16a160s000 : Part 16 160 [false,false,false] :=
  @combine 16 160 [false,false,false] (by decide) part16a160s0000 part16a160s1000

theorem part16a160s0100 : Part 16 160 [false,true,false,false] :=
  @free_part 160 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0100)

theorem part16a160s1100 : Part 16 160 [true,true,false,false] :=
  @free_part 160 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1100)

theorem part16a160s100 : Part 16 160 [true,false,false] :=
  @combine 16 160 [true,false,false] (by decide) part16a160s0100 part16a160s1100

theorem part16a160s00 : Part 16 160 [false,false] :=
  @combine 16 160 [false,false] (by decide) part16a160s000 part16a160s100

theorem part16a160s0010 : Part 16 160 [false,false,true,false] :=
  @free_part 160 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0010)

theorem part16a160s1010 : Part 16 160 [true,false,true,false] :=
  @free_part 160 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1010)

theorem part16a160s010 : Part 16 160 [false,true,false] :=
  @combine 16 160 [false,true,false] (by decide) part16a160s0010 part16a160s1010

theorem part16a160s0110 : Part 16 160 [false,true,true,false] :=
  @free_part 160 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0110)

theorem part16a160s1110 : Part 16 160 [true,true,true,false] :=
  @free_part 160 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1110)

theorem part16a160s110 : Part 16 160 [true,true,false] :=
  @combine 16 160 [true,true,false] (by decide) part16a160s0110 part16a160s1110

theorem part16a160s10 : Part 16 160 [true,false] :=
  @combine 16 160 [true,false] (by decide) part16a160s010 part16a160s110

theorem part16a160s0 : Part 16 160 [false] :=
  @combine 16 160 [false] (by decide) part16a160s00 part16a160s10

theorem part16a160s0001 : Part 16 160 [false,false,false,true] :=
  @free_part 160 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0001)

theorem part16a160s1001 : Part 16 160 [true,false,false,true] :=
  @free_part 160 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1001)

theorem part16a160s001 : Part 16 160 [false,false,true] :=
  @combine 16 160 [false,false,true] (by decide) part16a160s0001 part16a160s1001

theorem part16a160s0101 : Part 16 160 [false,true,false,true] :=
  @free_part 160 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0101)

theorem part16a160s1101 : Part 16 160 [true,true,false,true] :=
  @free_part 160 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1101)

theorem part16a160s101 : Part 16 160 [true,false,true] :=
  @combine 16 160 [true,false,true] (by decide) part16a160s0101 part16a160s1101

theorem part16a160s01 : Part 16 160 [false,true] :=
  @combine 16 160 [false,true] (by decide) part16a160s001 part16a160s101

theorem part16a160s0011 : Part 16 160 [false,false,true,true] :=
  @free_part 160 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0011)

theorem part16a160s1011 : Part 16 160 [true,false,true,true] :=
  @free_part 160 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1011)

theorem part16a160s011 : Part 16 160 [false,true,true] :=
  @combine 16 160 [false,true,true] (by decide) part16a160s0011 part16a160s1011

theorem part16a160s0111 : Part 16 160 [false,true,true,true] :=
  @free_part 160 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s0111)

theorem part16a160s1111 : Part 16 160 [true,true,true,true] :=
  @free_part 160 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a160s1111)

theorem part16a160s111 : Part 16 160 [true,true,true] :=
  @combine 16 160 [true,true,true] (by decide) part16a160s0111 part16a160s1111

theorem part16a160s11 : Part 16 160 [true,true] :=
  @combine 16 160 [true,true] (by decide) part16a160s011 part16a160s111

theorem part16a160s1 : Part 16 160 [true] :=
  @combine 16 160 [true] (by decide) part16a160s01 part16a160s11

theorem part16a160s : Part 16 160 [] :=
  @combine 16 160 [] (by decide) part16a160s0 part16a160s1

theorem row16a160n1 : Block 16 160 1 :=
  by
    intro i hl hu
    rw [show i=160 by omega]
    exact finish part16a160s

theorem part16a161s0000 : Part 16 161 [false,false,false,false] :=
  @free_part 161 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0000)

theorem part16a161s1000 : Part 16 161 [true,false,false,false] :=
  @free_part 161 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1000)

theorem part16a161s000 : Part 16 161 [false,false,false] :=
  @combine 16 161 [false,false,false] (by decide) part16a161s0000 part16a161s1000

theorem part16a161s0100 : Part 16 161 [false,true,false,false] :=
  @free_part 161 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0100)

theorem part16a161s1100 : Part 16 161 [true,true,false,false] :=
  @free_part 161 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1100)

theorem part16a161s100 : Part 16 161 [true,false,false] :=
  @combine 16 161 [true,false,false] (by decide) part16a161s0100 part16a161s1100

theorem part16a161s00 : Part 16 161 [false,false] :=
  @combine 16 161 [false,false] (by decide) part16a161s000 part16a161s100

theorem part16a161s0010 : Part 16 161 [false,false,true,false] :=
  @free_part 161 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0010)

theorem part16a161s1010 : Part 16 161 [true,false,true,false] :=
  @free_part 161 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1010)

theorem part16a161s010 : Part 16 161 [false,true,false] :=
  @combine 16 161 [false,true,false] (by decide) part16a161s0010 part16a161s1010

theorem part16a161s0110 : Part 16 161 [false,true,true,false] :=
  @free_part 161 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0110)

theorem part16a161s1110 : Part 16 161 [true,true,true,false] :=
  @free_part 161 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1110)

theorem part16a161s110 : Part 16 161 [true,true,false] :=
  @combine 16 161 [true,true,false] (by decide) part16a161s0110 part16a161s1110

theorem part16a161s10 : Part 16 161 [true,false] :=
  @combine 16 161 [true,false] (by decide) part16a161s010 part16a161s110

theorem part16a161s0 : Part 16 161 [false] :=
  @combine 16 161 [false] (by decide) part16a161s00 part16a161s10

theorem part16a161s0001 : Part 16 161 [false,false,false,true] :=
  @free_part 161 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0001)

theorem part16a161s1001 : Part 16 161 [true,false,false,true] :=
  @free_part 161 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1001)

theorem part16a161s001 : Part 16 161 [false,false,true] :=
  @combine 16 161 [false,false,true] (by decide) part16a161s0001 part16a161s1001

theorem part16a161s0101 : Part 16 161 [false,true,false,true] :=
  @free_part 161 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0101)

theorem part16a161s1101 : Part 16 161 [true,true,false,true] :=
  @free_part 161 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1101)

theorem part16a161s101 : Part 16 161 [true,false,true] :=
  @combine 16 161 [true,false,true] (by decide) part16a161s0101 part16a161s1101

theorem part16a161s01 : Part 16 161 [false,true] :=
  @combine 16 161 [false,true] (by decide) part16a161s001 part16a161s101

theorem part16a161s0011 : Part 16 161 [false,false,true,true] :=
  @free_part 161 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0011)

theorem part16a161s1011 : Part 16 161 [true,false,true,true] :=
  @free_part 161 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1011)

theorem part16a161s011 : Part 16 161 [false,true,true] :=
  @combine 16 161 [false,true,true] (by decide) part16a161s0011 part16a161s1011

theorem part16a161s0111 : Part 16 161 [false,true,true,true] :=
  @free_part 161 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s0111)

theorem part16a161s1111 : Part 16 161 [true,true,true,true] :=
  @free_part 161 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a161s1111)

theorem part16a161s111 : Part 16 161 [true,true,true] :=
  @combine 16 161 [true,true,true] (by decide) part16a161s0111 part16a161s1111

theorem part16a161s11 : Part 16 161 [true,true] :=
  @combine 16 161 [true,true] (by decide) part16a161s011 part16a161s111

theorem part16a161s1 : Part 16 161 [true] :=
  @combine 16 161 [true] (by decide) part16a161s01 part16a161s11

theorem part16a161s : Part 16 161 [] :=
  @combine 16 161 [] (by decide) part16a161s0 part16a161s1

theorem row16a161n1 : Block 16 161 1 :=
  by
    intro i hl hu
    rw [show i=161 by omega]
    exact finish part16a161s

theorem row16a160n2 : Block 16 160 2 :=
  @merge 16 160 1 1 row16a160n1 row16a161n1

theorem part16a162s0000 : Part 16 162 [false,false,false,false] :=
  @free_part 162 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0000)

theorem part16a162s1000 : Part 16 162 [true,false,false,false] :=
  @free_part 162 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1000)

theorem part16a162s000 : Part 16 162 [false,false,false] :=
  @combine 16 162 [false,false,false] (by decide) part16a162s0000 part16a162s1000

theorem part16a162s0100 : Part 16 162 [false,true,false,false] :=
  @free_part 162 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0100)

theorem part16a162s1100 : Part 16 162 [true,true,false,false] :=
  @free_part 162 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1100)

theorem part16a162s100 : Part 16 162 [true,false,false] :=
  @combine 16 162 [true,false,false] (by decide) part16a162s0100 part16a162s1100

theorem part16a162s00 : Part 16 162 [false,false] :=
  @combine 16 162 [false,false] (by decide) part16a162s000 part16a162s100

theorem part16a162s0010 : Part 16 162 [false,false,true,false] :=
  @free_part 162 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0010)

theorem part16a162s1010 : Part 16 162 [true,false,true,false] :=
  @free_part 162 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1010)

theorem part16a162s010 : Part 16 162 [false,true,false] :=
  @combine 16 162 [false,true,false] (by decide) part16a162s0010 part16a162s1010

theorem part16a162s0110 : Part 16 162 [false,true,true,false] :=
  @free_part 162 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0110)

theorem part16a162s1110 : Part 16 162 [true,true,true,false] :=
  @free_part 162 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1110)

theorem part16a162s110 : Part 16 162 [true,true,false] :=
  @combine 16 162 [true,true,false] (by decide) part16a162s0110 part16a162s1110

theorem part16a162s10 : Part 16 162 [true,false] :=
  @combine 16 162 [true,false] (by decide) part16a162s010 part16a162s110

theorem part16a162s0 : Part 16 162 [false] :=
  @combine 16 162 [false] (by decide) part16a162s00 part16a162s10

theorem part16a162s0001 : Part 16 162 [false,false,false,true] :=
  @free_part 162 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0001)

theorem part16a162s1001 : Part 16 162 [true,false,false,true] :=
  @free_part 162 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1001)

theorem part16a162s001 : Part 16 162 [false,false,true] :=
  @combine 16 162 [false,false,true] (by decide) part16a162s0001 part16a162s1001

theorem part16a162s0101 : Part 16 162 [false,true,false,true] :=
  @free_part 162 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0101)

theorem part16a162s1101 : Part 16 162 [true,true,false,true] :=
  @free_part 162 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1101)

theorem part16a162s101 : Part 16 162 [true,false,true] :=
  @combine 16 162 [true,false,true] (by decide) part16a162s0101 part16a162s1101

theorem part16a162s01 : Part 16 162 [false,true] :=
  @combine 16 162 [false,true] (by decide) part16a162s001 part16a162s101

theorem part16a162s0011 : Part 16 162 [false,false,true,true] :=
  @free_part 162 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0011)

theorem part16a162s1011 : Part 16 162 [true,false,true,true] :=
  @free_part 162 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1011)

theorem part16a162s011 : Part 16 162 [false,true,true] :=
  @combine 16 162 [false,true,true] (by decide) part16a162s0011 part16a162s1011

theorem part16a162s0111 : Part 16 162 [false,true,true,true] :=
  @free_part 162 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s0111)

theorem part16a162s1111 : Part 16 162 [true,true,true,true] :=
  @free_part 162 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a162s1111)

theorem part16a162s111 : Part 16 162 [true,true,true] :=
  @combine 16 162 [true,true,true] (by decide) part16a162s0111 part16a162s1111

theorem part16a162s11 : Part 16 162 [true,true] :=
  @combine 16 162 [true,true] (by decide) part16a162s011 part16a162s111

theorem part16a162s1 : Part 16 162 [true] :=
  @combine 16 162 [true] (by decide) part16a162s01 part16a162s11

theorem part16a162s : Part 16 162 [] :=
  @combine 16 162 [] (by decide) part16a162s0 part16a162s1

theorem row16a162n1 : Block 16 162 1 :=
  by
    intro i hl hu
    rw [show i=162 by omega]
    exact finish part16a162s

theorem part16a163s0000 : Part 16 163 [false,false,false,false] :=
  @free_part 163 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0000)

theorem part16a163s1000 : Part 16 163 [true,false,false,false] :=
  @free_part 163 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1000)

theorem part16a163s000 : Part 16 163 [false,false,false] :=
  @combine 16 163 [false,false,false] (by decide) part16a163s0000 part16a163s1000

theorem part16a163s0100 : Part 16 163 [false,true,false,false] :=
  @free_part 163 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0100)

theorem part16a163s1100 : Part 16 163 [true,true,false,false] :=
  @free_part 163 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1100)

theorem part16a163s100 : Part 16 163 [true,false,false] :=
  @combine 16 163 [true,false,false] (by decide) part16a163s0100 part16a163s1100

theorem part16a163s00 : Part 16 163 [false,false] :=
  @combine 16 163 [false,false] (by decide) part16a163s000 part16a163s100

theorem part16a163s0010 : Part 16 163 [false,false,true,false] :=
  @free_part 163 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0010)

theorem part16a163s1010 : Part 16 163 [true,false,true,false] :=
  @free_part 163 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1010)

theorem part16a163s010 : Part 16 163 [false,true,false] :=
  @combine 16 163 [false,true,false] (by decide) part16a163s0010 part16a163s1010

theorem part16a163s0110 : Part 16 163 [false,true,true,false] :=
  @free_part 163 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0110)

theorem part16a163s1110 : Part 16 163 [true,true,true,false] :=
  @free_part 163 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1110)

theorem part16a163s110 : Part 16 163 [true,true,false] :=
  @combine 16 163 [true,true,false] (by decide) part16a163s0110 part16a163s1110

theorem part16a163s10 : Part 16 163 [true,false] :=
  @combine 16 163 [true,false] (by decide) part16a163s010 part16a163s110

theorem part16a163s0 : Part 16 163 [false] :=
  @combine 16 163 [false] (by decide) part16a163s00 part16a163s10

theorem part16a163s0001 : Part 16 163 [false,false,false,true] :=
  @free_part 163 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0001)

theorem part16a163s1001 : Part 16 163 [true,false,false,true] :=
  @free_part 163 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1001)

theorem part16a163s001 : Part 16 163 [false,false,true] :=
  @combine 16 163 [false,false,true] (by decide) part16a163s0001 part16a163s1001

theorem part16a163s0101 : Part 16 163 [false,true,false,true] :=
  @free_part 163 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0101)

theorem part16a163s1101 : Part 16 163 [true,true,false,true] :=
  @free_part 163 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1101)

theorem part16a163s101 : Part 16 163 [true,false,true] :=
  @combine 16 163 [true,false,true] (by decide) part16a163s0101 part16a163s1101

theorem part16a163s01 : Part 16 163 [false,true] :=
  @combine 16 163 [false,true] (by decide) part16a163s001 part16a163s101

theorem part16a163s0011 : Part 16 163 [false,false,true,true] :=
  @free_part 163 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0011)

theorem part16a163s1011 : Part 16 163 [true,false,true,true] :=
  @free_part 163 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1011)

theorem part16a163s011 : Part 16 163 [false,true,true] :=
  @combine 16 163 [false,true,true] (by decide) part16a163s0011 part16a163s1011

theorem part16a163s0111 : Part 16 163 [false,true,true,true] :=
  @free_part 163 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s0111)

theorem part16a163s1111 : Part 16 163 [true,true,true,true] :=
  @free_part 163 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a163s1111)

theorem part16a163s111 : Part 16 163 [true,true,true] :=
  @combine 16 163 [true,true,true] (by decide) part16a163s0111 part16a163s1111

theorem part16a163s11 : Part 16 163 [true,true] :=
  @combine 16 163 [true,true] (by decide) part16a163s011 part16a163s111

theorem part16a163s1 : Part 16 163 [true] :=
  @combine 16 163 [true] (by decide) part16a163s01 part16a163s11

theorem part16a163s : Part 16 163 [] :=
  @combine 16 163 [] (by decide) part16a163s0 part16a163s1

theorem row16a163n1 : Block 16 163 1 :=
  by
    intro i hl hu
    rw [show i=163 by omega]
    exact finish part16a163s

theorem row16a162n2 : Block 16 162 2 :=
  @merge 16 162 1 1 row16a162n1 row16a163n1

theorem row16a160n4 : Block 16 160 4 :=
  @merge 16 160 2 2 row16a160n2 row16a162n2

theorem part16a164s0000 : Part 16 164 [false,false,false,false] :=
  @free_part 164 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0000)

theorem part16a164s1000 : Part 16 164 [true,false,false,false] :=
  @free_part 164 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1000)

theorem part16a164s000 : Part 16 164 [false,false,false] :=
  @combine 16 164 [false,false,false] (by decide) part16a164s0000 part16a164s1000

theorem part16a164s0100 : Part 16 164 [false,true,false,false] :=
  @free_part 164 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0100)

theorem part16a164s1100 : Part 16 164 [true,true,false,false] :=
  @free_part 164 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1100)

theorem part16a164s100 : Part 16 164 [true,false,false] :=
  @combine 16 164 [true,false,false] (by decide) part16a164s0100 part16a164s1100

theorem part16a164s00 : Part 16 164 [false,false] :=
  @combine 16 164 [false,false] (by decide) part16a164s000 part16a164s100

theorem part16a164s0010 : Part 16 164 [false,false,true,false] :=
  @free_part 164 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0010)

theorem part16a164s1010 : Part 16 164 [true,false,true,false] :=
  @free_part 164 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1010)

theorem part16a164s010 : Part 16 164 [false,true,false] :=
  @combine 16 164 [false,true,false] (by decide) part16a164s0010 part16a164s1010

theorem part16a164s0110 : Part 16 164 [false,true,true,false] :=
  @free_part 164 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0110)

theorem part16a164s1110 : Part 16 164 [true,true,true,false] :=
  @free_part 164 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1110)

theorem part16a164s110 : Part 16 164 [true,true,false] :=
  @combine 16 164 [true,true,false] (by decide) part16a164s0110 part16a164s1110

theorem part16a164s10 : Part 16 164 [true,false] :=
  @combine 16 164 [true,false] (by decide) part16a164s010 part16a164s110

theorem part16a164s0 : Part 16 164 [false] :=
  @combine 16 164 [false] (by decide) part16a164s00 part16a164s10

theorem part16a164s0001 : Part 16 164 [false,false,false,true] :=
  @free_part 164 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0001)

theorem part16a164s1001 : Part 16 164 [true,false,false,true] :=
  @free_part 164 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1001)

theorem part16a164s001 : Part 16 164 [false,false,true] :=
  @combine 16 164 [false,false,true] (by decide) part16a164s0001 part16a164s1001

theorem part16a164s0101 : Part 16 164 [false,true,false,true] :=
  @free_part 164 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0101)

theorem part16a164s1101 : Part 16 164 [true,true,false,true] :=
  @free_part 164 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1101)

theorem part16a164s101 : Part 16 164 [true,false,true] :=
  @combine 16 164 [true,false,true] (by decide) part16a164s0101 part16a164s1101

theorem part16a164s01 : Part 16 164 [false,true] :=
  @combine 16 164 [false,true] (by decide) part16a164s001 part16a164s101

theorem part16a164s0011 : Part 16 164 [false,false,true,true] :=
  @free_part 164 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0011)

theorem part16a164s1011 : Part 16 164 [true,false,true,true] :=
  @free_part 164 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1011)

theorem part16a164s011 : Part 16 164 [false,true,true] :=
  @combine 16 164 [false,true,true] (by decide) part16a164s0011 part16a164s1011

theorem part16a164s0111 : Part 16 164 [false,true,true,true] :=
  @free_part 164 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s0111)

theorem part16a164s1111 : Part 16 164 [true,true,true,true] :=
  @free_part 164 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a164s1111)

theorem part16a164s111 : Part 16 164 [true,true,true] :=
  @combine 16 164 [true,true,true] (by decide) part16a164s0111 part16a164s1111

theorem part16a164s11 : Part 16 164 [true,true] :=
  @combine 16 164 [true,true] (by decide) part16a164s011 part16a164s111

theorem part16a164s1 : Part 16 164 [true] :=
  @combine 16 164 [true] (by decide) part16a164s01 part16a164s11

theorem part16a164s : Part 16 164 [] :=
  @combine 16 164 [] (by decide) part16a164s0 part16a164s1

theorem row16a164n1 : Block 16 164 1 :=
  by
    intro i hl hu
    rw [show i=164 by omega]
    exact finish part16a164s

theorem part16a165s0000 : Part 16 165 [false,false,false,false] :=
  @free_part 165 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0000)

theorem part16a165s1000 : Part 16 165 [true,false,false,false] :=
  @free_part 165 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1000)

theorem part16a165s000 : Part 16 165 [false,false,false] :=
  @combine 16 165 [false,false,false] (by decide) part16a165s0000 part16a165s1000

theorem part16a165s0100 : Part 16 165 [false,true,false,false] :=
  @free_part 165 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0100)

theorem part16a165s1100 : Part 16 165 [true,true,false,false] :=
  @free_part 165 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1100)

theorem part16a165s100 : Part 16 165 [true,false,false] :=
  @combine 16 165 [true,false,false] (by decide) part16a165s0100 part16a165s1100

theorem part16a165s00 : Part 16 165 [false,false] :=
  @combine 16 165 [false,false] (by decide) part16a165s000 part16a165s100

theorem part16a165s0010 : Part 16 165 [false,false,true,false] :=
  @free_part 165 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0010)

theorem part16a165s1010 : Part 16 165 [true,false,true,false] :=
  @free_part 165 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1010)

theorem part16a165s010 : Part 16 165 [false,true,false] :=
  @combine 16 165 [false,true,false] (by decide) part16a165s0010 part16a165s1010

theorem part16a165s0110 : Part 16 165 [false,true,true,false] :=
  @free_part 165 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0110)

theorem part16a165s1110 : Part 16 165 [true,true,true,false] :=
  @free_part 165 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1110)

theorem part16a165s110 : Part 16 165 [true,true,false] :=
  @combine 16 165 [true,true,false] (by decide) part16a165s0110 part16a165s1110

theorem part16a165s10 : Part 16 165 [true,false] :=
  @combine 16 165 [true,false] (by decide) part16a165s010 part16a165s110

theorem part16a165s0 : Part 16 165 [false] :=
  @combine 16 165 [false] (by decide) part16a165s00 part16a165s10

theorem part16a165s0001 : Part 16 165 [false,false,false,true] :=
  @free_part 165 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0001)

theorem part16a165s1001 : Part 16 165 [true,false,false,true] :=
  @free_part 165 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1001)

theorem part16a165s001 : Part 16 165 [false,false,true] :=
  @combine 16 165 [false,false,true] (by decide) part16a165s0001 part16a165s1001

theorem part16a165s0101 : Part 16 165 [false,true,false,true] :=
  @free_part 165 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0101)

theorem part16a165s1101 : Part 16 165 [true,true,false,true] :=
  @free_part 165 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1101)

theorem part16a165s101 : Part 16 165 [true,false,true] :=
  @combine 16 165 [true,false,true] (by decide) part16a165s0101 part16a165s1101

theorem part16a165s01 : Part 16 165 [false,true] :=
  @combine 16 165 [false,true] (by decide) part16a165s001 part16a165s101

theorem part16a165s0011 : Part 16 165 [false,false,true,true] :=
  @free_part 165 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0011)

theorem part16a165s1011 : Part 16 165 [true,false,true,true] :=
  @free_part 165 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1011)

theorem part16a165s011 : Part 16 165 [false,true,true] :=
  @combine 16 165 [false,true,true] (by decide) part16a165s0011 part16a165s1011

theorem part16a165s0111 : Part 16 165 [false,true,true,true] :=
  @free_part 165 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s0111)

theorem part16a165s1111 : Part 16 165 [true,true,true,true] :=
  @free_part 165 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a165s1111)

theorem part16a165s111 : Part 16 165 [true,true,true] :=
  @combine 16 165 [true,true,true] (by decide) part16a165s0111 part16a165s1111

theorem part16a165s11 : Part 16 165 [true,true] :=
  @combine 16 165 [true,true] (by decide) part16a165s011 part16a165s111

theorem part16a165s1 : Part 16 165 [true] :=
  @combine 16 165 [true] (by decide) part16a165s01 part16a165s11

theorem part16a165s : Part 16 165 [] :=
  @combine 16 165 [] (by decide) part16a165s0 part16a165s1

theorem row16a165n1 : Block 16 165 1 :=
  by
    intro i hl hu
    rw [show i=165 by omega]
    exact finish part16a165s

theorem row16a164n2 : Block 16 164 2 :=
  @merge 16 164 1 1 row16a164n1 row16a165n1

theorem part16a166s0000 : Part 16 166 [false,false,false,false] :=
  @free_part 166 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0000)

theorem part16a166s1000 : Part 16 166 [true,false,false,false] :=
  @free_part 166 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1000)

theorem part16a166s000 : Part 16 166 [false,false,false] :=
  @combine 16 166 [false,false,false] (by decide) part16a166s0000 part16a166s1000

theorem part16a166s0100 : Part 16 166 [false,true,false,false] :=
  @free_part 166 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0100)

theorem part16a166s1100 : Part 16 166 [true,true,false,false] :=
  @free_part 166 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1100)

theorem part16a166s100 : Part 16 166 [true,false,false] :=
  @combine 16 166 [true,false,false] (by decide) part16a166s0100 part16a166s1100

theorem part16a166s00 : Part 16 166 [false,false] :=
  @combine 16 166 [false,false] (by decide) part16a166s000 part16a166s100

theorem part16a166s0010 : Part 16 166 [false,false,true,false] :=
  @free_part 166 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0010)

theorem part16a166s1010 : Part 16 166 [true,false,true,false] :=
  @free_part 166 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1010)

theorem part16a166s010 : Part 16 166 [false,true,false] :=
  @combine 16 166 [false,true,false] (by decide) part16a166s0010 part16a166s1010

theorem part16a166s0110 : Part 16 166 [false,true,true,false] :=
  @free_part 166 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0110)

theorem part16a166s1110 : Part 16 166 [true,true,true,false] :=
  @free_part 166 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1110)

theorem part16a166s110 : Part 16 166 [true,true,false] :=
  @combine 16 166 [true,true,false] (by decide) part16a166s0110 part16a166s1110

theorem part16a166s10 : Part 16 166 [true,false] :=
  @combine 16 166 [true,false] (by decide) part16a166s010 part16a166s110

theorem part16a166s0 : Part 16 166 [false] :=
  @combine 16 166 [false] (by decide) part16a166s00 part16a166s10

theorem part16a166s0001 : Part 16 166 [false,false,false,true] :=
  @free_part 166 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0001)

theorem part16a166s1001 : Part 16 166 [true,false,false,true] :=
  @free_part 166 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1001)

theorem part16a166s001 : Part 16 166 [false,false,true] :=
  @combine 16 166 [false,false,true] (by decide) part16a166s0001 part16a166s1001

theorem part16a166s0101 : Part 16 166 [false,true,false,true] :=
  @free_part 166 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0101)

theorem part16a166s1101 : Part 16 166 [true,true,false,true] :=
  @free_part 166 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1101)

theorem part16a166s101 : Part 16 166 [true,false,true] :=
  @combine 16 166 [true,false,true] (by decide) part16a166s0101 part16a166s1101

theorem part16a166s01 : Part 16 166 [false,true] :=
  @combine 16 166 [false,true] (by decide) part16a166s001 part16a166s101

theorem part16a166s0011 : Part 16 166 [false,false,true,true] :=
  @free_part 166 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0011)

theorem part16a166s1011 : Part 16 166 [true,false,true,true] :=
  @free_part 166 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1011)

theorem part16a166s011 : Part 16 166 [false,true,true] :=
  @combine 16 166 [false,true,true] (by decide) part16a166s0011 part16a166s1011

theorem part16a166s0111 : Part 16 166 [false,true,true,true] :=
  @free_part 166 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s0111)

theorem part16a166s1111 : Part 16 166 [true,true,true,true] :=
  @free_part 166 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a166s1111)

theorem part16a166s111 : Part 16 166 [true,true,true] :=
  @combine 16 166 [true,true,true] (by decide) part16a166s0111 part16a166s1111

theorem part16a166s11 : Part 16 166 [true,true] :=
  @combine 16 166 [true,true] (by decide) part16a166s011 part16a166s111

theorem part16a166s1 : Part 16 166 [true] :=
  @combine 16 166 [true] (by decide) part16a166s01 part16a166s11

theorem part16a166s : Part 16 166 [] :=
  @combine 16 166 [] (by decide) part16a166s0 part16a166s1

theorem row16a166n1 : Block 16 166 1 :=
  by
    intro i hl hu
    rw [show i=166 by omega]
    exact finish part16a166s

theorem part16a167s0000 : Part 16 167 [false,false,false,false] :=
  @free_part 167 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0000)

theorem part16a167s1000 : Part 16 167 [true,false,false,false] :=
  @free_part 167 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1000)

theorem part16a167s000 : Part 16 167 [false,false,false] :=
  @combine 16 167 [false,false,false] (by decide) part16a167s0000 part16a167s1000

theorem part16a167s0100 : Part 16 167 [false,true,false,false] :=
  @free_part 167 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0100)

theorem part16a167s1100 : Part 16 167 [true,true,false,false] :=
  @free_part 167 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1100)

theorem part16a167s100 : Part 16 167 [true,false,false] :=
  @combine 16 167 [true,false,false] (by decide) part16a167s0100 part16a167s1100

theorem part16a167s00 : Part 16 167 [false,false] :=
  @combine 16 167 [false,false] (by decide) part16a167s000 part16a167s100

theorem part16a167s0010 : Part 16 167 [false,false,true,false] :=
  @free_part 167 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0010)

theorem part16a167s1010 : Part 16 167 [true,false,true,false] :=
  @free_part 167 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1010)

theorem part16a167s010 : Part 16 167 [false,true,false] :=
  @combine 16 167 [false,true,false] (by decide) part16a167s0010 part16a167s1010

theorem part16a167s0110 : Part 16 167 [false,true,true,false] :=
  @free_part 167 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0110)

theorem part16a167s1110 : Part 16 167 [true,true,true,false] :=
  @free_part 167 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1110)

theorem part16a167s110 : Part 16 167 [true,true,false] :=
  @combine 16 167 [true,true,false] (by decide) part16a167s0110 part16a167s1110

theorem part16a167s10 : Part 16 167 [true,false] :=
  @combine 16 167 [true,false] (by decide) part16a167s010 part16a167s110

theorem part16a167s0 : Part 16 167 [false] :=
  @combine 16 167 [false] (by decide) part16a167s00 part16a167s10

theorem part16a167s0001 : Part 16 167 [false,false,false,true] :=
  @free_part 167 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0001)

theorem part16a167s1001 : Part 16 167 [true,false,false,true] :=
  @free_part 167 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1001)

theorem part16a167s001 : Part 16 167 [false,false,true] :=
  @combine 16 167 [false,false,true] (by decide) part16a167s0001 part16a167s1001

theorem part16a167s0101 : Part 16 167 [false,true,false,true] :=
  @free_part 167 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0101)

theorem part16a167s1101 : Part 16 167 [true,true,false,true] :=
  @free_part 167 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1101)

theorem part16a167s101 : Part 16 167 [true,false,true] :=
  @combine 16 167 [true,false,true] (by decide) part16a167s0101 part16a167s1101

theorem part16a167s01 : Part 16 167 [false,true] :=
  @combine 16 167 [false,true] (by decide) part16a167s001 part16a167s101

theorem part16a167s0011 : Part 16 167 [false,false,true,true] :=
  @free_part 167 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0011)

theorem part16a167s1011 : Part 16 167 [true,false,true,true] :=
  @free_part 167 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1011)

theorem part16a167s011 : Part 16 167 [false,true,true] :=
  @combine 16 167 [false,true,true] (by decide) part16a167s0011 part16a167s1011

theorem part16a167s0111 : Part 16 167 [false,true,true,true] :=
  @free_part 167 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s0111)

theorem part16a167s1111 : Part 16 167 [true,true,true,true] :=
  @free_part 167 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a167s1111)

theorem part16a167s111 : Part 16 167 [true,true,true] :=
  @combine 16 167 [true,true,true] (by decide) part16a167s0111 part16a167s1111

theorem part16a167s11 : Part 16 167 [true,true] :=
  @combine 16 167 [true,true] (by decide) part16a167s011 part16a167s111

theorem part16a167s1 : Part 16 167 [true] :=
  @combine 16 167 [true] (by decide) part16a167s01 part16a167s11

theorem part16a167s : Part 16 167 [] :=
  @combine 16 167 [] (by decide) part16a167s0 part16a167s1

theorem row16a167n1 : Block 16 167 1 :=
  by
    intro i hl hu
    rw [show i=167 by omega]
    exact finish part16a167s

theorem part16a168s0000 : Part 16 168 [false,false,false,false] :=
  @free_part 168 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0000)

theorem part16a168s1000 : Part 16 168 [true,false,false,false] :=
  @free_part 168 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1000)

theorem part16a168s000 : Part 16 168 [false,false,false] :=
  @combine 16 168 [false,false,false] (by decide) part16a168s0000 part16a168s1000

theorem part16a168s0100 : Part 16 168 [false,true,false,false] :=
  @free_part 168 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0100)

theorem part16a168s1100 : Part 16 168 [true,true,false,false] :=
  @free_part 168 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1100)

theorem part16a168s100 : Part 16 168 [true,false,false] :=
  @combine 16 168 [true,false,false] (by decide) part16a168s0100 part16a168s1100

theorem part16a168s00 : Part 16 168 [false,false] :=
  @combine 16 168 [false,false] (by decide) part16a168s000 part16a168s100

theorem part16a168s0010 : Part 16 168 [false,false,true,false] :=
  @free_part 168 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0010)

theorem part16a168s1010 : Part 16 168 [true,false,true,false] :=
  @free_part 168 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1010)

theorem part16a168s010 : Part 16 168 [false,true,false] :=
  @combine 16 168 [false,true,false] (by decide) part16a168s0010 part16a168s1010

theorem part16a168s0110 : Part 16 168 [false,true,true,false] :=
  @free_part 168 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0110)

theorem part16a168s1110 : Part 16 168 [true,true,true,false] :=
  @free_part 168 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1110)

theorem part16a168s110 : Part 16 168 [true,true,false] :=
  @combine 16 168 [true,true,false] (by decide) part16a168s0110 part16a168s1110

theorem part16a168s10 : Part 16 168 [true,false] :=
  @combine 16 168 [true,false] (by decide) part16a168s010 part16a168s110

theorem part16a168s0 : Part 16 168 [false] :=
  @combine 16 168 [false] (by decide) part16a168s00 part16a168s10

theorem part16a168s0001 : Part 16 168 [false,false,false,true] :=
  @free_part 168 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0001)

theorem part16a168s1001 : Part 16 168 [true,false,false,true] :=
  @free_part 168 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1001)

theorem part16a168s001 : Part 16 168 [false,false,true] :=
  @combine 16 168 [false,false,true] (by decide) part16a168s0001 part16a168s1001

theorem part16a168s0101 : Part 16 168 [false,true,false,true] :=
  @free_part 168 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0101)

theorem part16a168s1101 : Part 16 168 [true,true,false,true] :=
  @free_part 168 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1101)

theorem part16a168s101 : Part 16 168 [true,false,true] :=
  @combine 16 168 [true,false,true] (by decide) part16a168s0101 part16a168s1101

theorem part16a168s01 : Part 16 168 [false,true] :=
  @combine 16 168 [false,true] (by decide) part16a168s001 part16a168s101

theorem part16a168s0011 : Part 16 168 [false,false,true,true] :=
  @free_part 168 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0011)

theorem part16a168s1011 : Part 16 168 [true,false,true,true] :=
  @free_part 168 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1011)

theorem part16a168s011 : Part 16 168 [false,true,true] :=
  @combine 16 168 [false,true,true] (by decide) part16a168s0011 part16a168s1011

theorem part16a168s0111 : Part 16 168 [false,true,true,true] :=
  @free_part 168 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s0111)

theorem part16a168s1111 : Part 16 168 [true,true,true,true] :=
  @free_part 168 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a168s1111)

theorem part16a168s111 : Part 16 168 [true,true,true] :=
  @combine 16 168 [true,true,true] (by decide) part16a168s0111 part16a168s1111

theorem part16a168s11 : Part 16 168 [true,true] :=
  @combine 16 168 [true,true] (by decide) part16a168s011 part16a168s111

theorem part16a168s1 : Part 16 168 [true] :=
  @combine 16 168 [true] (by decide) part16a168s01 part16a168s11

theorem part16a168s : Part 16 168 [] :=
  @combine 16 168 [] (by decide) part16a168s0 part16a168s1

theorem row16a168n1 : Block 16 168 1 :=
  by
    intro i hl hu
    rw [show i=168 by omega]
    exact finish part16a168s

theorem row16a167n2 : Block 16 167 2 :=
  @merge 16 167 1 1 row16a167n1 row16a168n1

theorem row16a166n3 : Block 16 166 3 :=
  @merge 16 166 1 2 row16a166n1 row16a167n2

theorem row16a164n5 : Block 16 164 5 :=
  @merge 16 164 2 3 row16a164n2 row16a166n3

theorem row16a160n9 : Block 16 160 9 :=
  @merge 16 160 4 5 row16a160n4 row16a164n5

theorem part16a169s0000 : Part 16 169 [false,false,false,false] :=
  @free_part 169 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0000)

theorem part16a169s1000 : Part 16 169 [true,false,false,false] :=
  @free_part 169 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1000)

theorem part16a169s000 : Part 16 169 [false,false,false] :=
  @combine 16 169 [false,false,false] (by decide) part16a169s0000 part16a169s1000

theorem part16a169s0100 : Part 16 169 [false,true,false,false] :=
  @free_part 169 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0100)

theorem part16a169s1100 : Part 16 169 [true,true,false,false] :=
  @free_part 169 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1100)

theorem part16a169s100 : Part 16 169 [true,false,false] :=
  @combine 16 169 [true,false,false] (by decide) part16a169s0100 part16a169s1100

theorem part16a169s00 : Part 16 169 [false,false] :=
  @combine 16 169 [false,false] (by decide) part16a169s000 part16a169s100

theorem part16a169s0010 : Part 16 169 [false,false,true,false] :=
  @free_part 169 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0010)

theorem part16a169s1010 : Part 16 169 [true,false,true,false] :=
  @free_part 169 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1010)

theorem part16a169s010 : Part 16 169 [false,true,false] :=
  @combine 16 169 [false,true,false] (by decide) part16a169s0010 part16a169s1010

theorem part16a169s0110 : Part 16 169 [false,true,true,false] :=
  @free_part 169 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0110)

theorem part16a169s1110 : Part 16 169 [true,true,true,false] :=
  @free_part 169 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1110)

theorem part16a169s110 : Part 16 169 [true,true,false] :=
  @combine 16 169 [true,true,false] (by decide) part16a169s0110 part16a169s1110

theorem part16a169s10 : Part 16 169 [true,false] :=
  @combine 16 169 [true,false] (by decide) part16a169s010 part16a169s110

theorem part16a169s0 : Part 16 169 [false] :=
  @combine 16 169 [false] (by decide) part16a169s00 part16a169s10

theorem part16a169s0001 : Part 16 169 [false,false,false,true] :=
  @free_part 169 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0001)

theorem part16a169s1001 : Part 16 169 [true,false,false,true] :=
  @free_part 169 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1001)

theorem part16a169s001 : Part 16 169 [false,false,true] :=
  @combine 16 169 [false,false,true] (by decide) part16a169s0001 part16a169s1001

theorem part16a169s0101 : Part 16 169 [false,true,false,true] :=
  @free_part 169 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0101)

theorem part16a169s1101 : Part 16 169 [true,true,false,true] :=
  @free_part 169 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1101)

theorem part16a169s101 : Part 16 169 [true,false,true] :=
  @combine 16 169 [true,false,true] (by decide) part16a169s0101 part16a169s1101

theorem part16a169s01 : Part 16 169 [false,true] :=
  @combine 16 169 [false,true] (by decide) part16a169s001 part16a169s101

theorem part16a169s0011 : Part 16 169 [false,false,true,true] :=
  @free_part 169 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0011)

theorem part16a169s1011 : Part 16 169 [true,false,true,true] :=
  @free_part 169 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1011)

theorem part16a169s011 : Part 16 169 [false,true,true] :=
  @combine 16 169 [false,true,true] (by decide) part16a169s0011 part16a169s1011

theorem part16a169s0111 : Part 16 169 [false,true,true,true] :=
  @free_part 169 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s0111)

theorem part16a169s1111 : Part 16 169 [true,true,true,true] :=
  @free_part 169 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a169s1111)

theorem part16a169s111 : Part 16 169 [true,true,true] :=
  @combine 16 169 [true,true,true] (by decide) part16a169s0111 part16a169s1111

theorem part16a169s11 : Part 16 169 [true,true] :=
  @combine 16 169 [true,true] (by decide) part16a169s011 part16a169s111

theorem part16a169s1 : Part 16 169 [true] :=
  @combine 16 169 [true] (by decide) part16a169s01 part16a169s11

theorem part16a169s : Part 16 169 [] :=
  @combine 16 169 [] (by decide) part16a169s0 part16a169s1

theorem row16a169n1 : Block 16 169 1 :=
  by
    intro i hl hu
    rw [show i=169 by omega]
    exact finish part16a169s

theorem part16a170s0000 : Part 16 170 [false,false,false,false] :=
  @free_part 170 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0000)

theorem part16a170s1000 : Part 16 170 [true,false,false,false] :=
  @free_part 170 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1000)

theorem part16a170s000 : Part 16 170 [false,false,false] :=
  @combine 16 170 [false,false,false] (by decide) part16a170s0000 part16a170s1000

theorem part16a170s0100 : Part 16 170 [false,true,false,false] :=
  @free_part 170 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0100)

theorem part16a170s1100 : Part 16 170 [true,true,false,false] :=
  @free_part 170 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1100)

theorem part16a170s100 : Part 16 170 [true,false,false] :=
  @combine 16 170 [true,false,false] (by decide) part16a170s0100 part16a170s1100

theorem part16a170s00 : Part 16 170 [false,false] :=
  @combine 16 170 [false,false] (by decide) part16a170s000 part16a170s100

theorem part16a170s0010 : Part 16 170 [false,false,true,false] :=
  @free_part 170 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0010)

theorem part16a170s1010 : Part 16 170 [true,false,true,false] :=
  @free_part 170 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1010)

theorem part16a170s010 : Part 16 170 [false,true,false] :=
  @combine 16 170 [false,true,false] (by decide) part16a170s0010 part16a170s1010

theorem part16a170s0110 : Part 16 170 [false,true,true,false] :=
  @free_part 170 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0110)

theorem part16a170s1110 : Part 16 170 [true,true,true,false] :=
  @free_part 170 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1110)

theorem part16a170s110 : Part 16 170 [true,true,false] :=
  @combine 16 170 [true,true,false] (by decide) part16a170s0110 part16a170s1110

theorem part16a170s10 : Part 16 170 [true,false] :=
  @combine 16 170 [true,false] (by decide) part16a170s010 part16a170s110

theorem part16a170s0 : Part 16 170 [false] :=
  @combine 16 170 [false] (by decide) part16a170s00 part16a170s10

theorem part16a170s0001 : Part 16 170 [false,false,false,true] :=
  @free_part 170 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0001)

theorem part16a170s1001 : Part 16 170 [true,false,false,true] :=
  @free_part 170 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1001)

theorem part16a170s001 : Part 16 170 [false,false,true] :=
  @combine 16 170 [false,false,true] (by decide) part16a170s0001 part16a170s1001

theorem part16a170s0101 : Part 16 170 [false,true,false,true] :=
  @free_part 170 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0101)

theorem part16a170s1101 : Part 16 170 [true,true,false,true] :=
  @free_part 170 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1101)

theorem part16a170s101 : Part 16 170 [true,false,true] :=
  @combine 16 170 [true,false,true] (by decide) part16a170s0101 part16a170s1101

theorem part16a170s01 : Part 16 170 [false,true] :=
  @combine 16 170 [false,true] (by decide) part16a170s001 part16a170s101

theorem part16a170s0011 : Part 16 170 [false,false,true,true] :=
  @free_part 170 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0011)

theorem part16a170s1011 : Part 16 170 [true,false,true,true] :=
  @free_part 170 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1011)

theorem part16a170s011 : Part 16 170 [false,true,true] :=
  @combine 16 170 [false,true,true] (by decide) part16a170s0011 part16a170s1011

theorem part16a170s0111 : Part 16 170 [false,true,true,true] :=
  @free_part 170 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s0111)

theorem part16a170s1111 : Part 16 170 [true,true,true,true] :=
  @free_part 170 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a170s1111)

theorem part16a170s111 : Part 16 170 [true,true,true] :=
  @combine 16 170 [true,true,true] (by decide) part16a170s0111 part16a170s1111

theorem part16a170s11 : Part 16 170 [true,true] :=
  @combine 16 170 [true,true] (by decide) part16a170s011 part16a170s111

theorem part16a170s1 : Part 16 170 [true] :=
  @combine 16 170 [true] (by decide) part16a170s01 part16a170s11

theorem part16a170s : Part 16 170 [] :=
  @combine 16 170 [] (by decide) part16a170s0 part16a170s1

theorem row16a170n1 : Block 16 170 1 :=
  by
    intro i hl hu
    rw [show i=170 by omega]
    exact finish part16a170s

theorem row16a169n2 : Block 16 169 2 :=
  @merge 16 169 1 1 row16a169n1 row16a170n1

theorem part16a171s0000 : Part 16 171 [false,false,false,false] :=
  @free_part 171 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0000)

theorem part16a171s1000 : Part 16 171 [true,false,false,false] :=
  @free_part 171 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1000)

theorem part16a171s000 : Part 16 171 [false,false,false] :=
  @combine 16 171 [false,false,false] (by decide) part16a171s0000 part16a171s1000

theorem part16a171s0100 : Part 16 171 [false,true,false,false] :=
  @free_part 171 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0100)

theorem part16a171s1100 : Part 16 171 [true,true,false,false] :=
  @free_part 171 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1100)

theorem part16a171s100 : Part 16 171 [true,false,false] :=
  @combine 16 171 [true,false,false] (by decide) part16a171s0100 part16a171s1100

theorem part16a171s00 : Part 16 171 [false,false] :=
  @combine 16 171 [false,false] (by decide) part16a171s000 part16a171s100

theorem part16a171s0010 : Part 16 171 [false,false,true,false] :=
  @free_part 171 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0010)

theorem part16a171s1010 : Part 16 171 [true,false,true,false] :=
  @free_part 171 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1010)

theorem part16a171s010 : Part 16 171 [false,true,false] :=
  @combine 16 171 [false,true,false] (by decide) part16a171s0010 part16a171s1010

theorem part16a171s0110 : Part 16 171 [false,true,true,false] :=
  @free_part 171 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0110)

theorem part16a171s1110 : Part 16 171 [true,true,true,false] :=
  @free_part 171 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1110)

theorem part16a171s110 : Part 16 171 [true,true,false] :=
  @combine 16 171 [true,true,false] (by decide) part16a171s0110 part16a171s1110

theorem part16a171s10 : Part 16 171 [true,false] :=
  @combine 16 171 [true,false] (by decide) part16a171s010 part16a171s110

theorem part16a171s0 : Part 16 171 [false] :=
  @combine 16 171 [false] (by decide) part16a171s00 part16a171s10

theorem part16a171s0001 : Part 16 171 [false,false,false,true] :=
  @free_part 171 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0001)

theorem part16a171s1001 : Part 16 171 [true,false,false,true] :=
  @free_part 171 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1001)

theorem part16a171s001 : Part 16 171 [false,false,true] :=
  @combine 16 171 [false,false,true] (by decide) part16a171s0001 part16a171s1001

theorem part16a171s0101 : Part 16 171 [false,true,false,true] :=
  @free_part 171 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0101)

theorem part16a171s1101 : Part 16 171 [true,true,false,true] :=
  @free_part 171 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1101)

theorem part16a171s101 : Part 16 171 [true,false,true] :=
  @combine 16 171 [true,false,true] (by decide) part16a171s0101 part16a171s1101

theorem part16a171s01 : Part 16 171 [false,true] :=
  @combine 16 171 [false,true] (by decide) part16a171s001 part16a171s101

theorem part16a171s0011 : Part 16 171 [false,false,true,true] :=
  @free_part 171 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0011)

theorem part16a171s1011 : Part 16 171 [true,false,true,true] :=
  @free_part 171 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1011)

theorem part16a171s011 : Part 16 171 [false,true,true] :=
  @combine 16 171 [false,true,true] (by decide) part16a171s0011 part16a171s1011

theorem part16a171s0111 : Part 16 171 [false,true,true,true] :=
  @free_part 171 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s0111)

theorem part16a171s1111 : Part 16 171 [true,true,true,true] :=
  @free_part 171 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a171s1111)

theorem part16a171s111 : Part 16 171 [true,true,true] :=
  @combine 16 171 [true,true,true] (by decide) part16a171s0111 part16a171s1111

theorem part16a171s11 : Part 16 171 [true,true] :=
  @combine 16 171 [true,true] (by decide) part16a171s011 part16a171s111

theorem part16a171s1 : Part 16 171 [true] :=
  @combine 16 171 [true] (by decide) part16a171s01 part16a171s11

theorem part16a171s : Part 16 171 [] :=
  @combine 16 171 [] (by decide) part16a171s0 part16a171s1

theorem row16a171n1 : Block 16 171 1 :=
  by
    intro i hl hu
    rw [show i=171 by omega]
    exact finish part16a171s

theorem part16a172s0000 : Part 16 172 [false,false,false,false] :=
  @free_part 172 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0000)

theorem part16a172s1000 : Part 16 172 [true,false,false,false] :=
  @free_part 172 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1000)

theorem part16a172s000 : Part 16 172 [false,false,false] :=
  @combine 16 172 [false,false,false] (by decide) part16a172s0000 part16a172s1000

theorem part16a172s0100 : Part 16 172 [false,true,false,false] :=
  @free_part 172 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0100)

theorem part16a172s1100 : Part 16 172 [true,true,false,false] :=
  @free_part 172 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1100)

theorem part16a172s100 : Part 16 172 [true,false,false] :=
  @combine 16 172 [true,false,false] (by decide) part16a172s0100 part16a172s1100

theorem part16a172s00 : Part 16 172 [false,false] :=
  @combine 16 172 [false,false] (by decide) part16a172s000 part16a172s100

theorem part16a172s0010 : Part 16 172 [false,false,true,false] :=
  @free_part 172 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0010)

theorem part16a172s1010 : Part 16 172 [true,false,true,false] :=
  @free_part 172 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1010)

theorem part16a172s010 : Part 16 172 [false,true,false] :=
  @combine 16 172 [false,true,false] (by decide) part16a172s0010 part16a172s1010

theorem part16a172s0110 : Part 16 172 [false,true,true,false] :=
  @free_part 172 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0110)

theorem part16a172s1110 : Part 16 172 [true,true,true,false] :=
  @free_part 172 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1110)

theorem part16a172s110 : Part 16 172 [true,true,false] :=
  @combine 16 172 [true,true,false] (by decide) part16a172s0110 part16a172s1110

theorem part16a172s10 : Part 16 172 [true,false] :=
  @combine 16 172 [true,false] (by decide) part16a172s010 part16a172s110

theorem part16a172s0 : Part 16 172 [false] :=
  @combine 16 172 [false] (by decide) part16a172s00 part16a172s10

theorem part16a172s0001 : Part 16 172 [false,false,false,true] :=
  @free_part 172 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0001)

theorem part16a172s1001 : Part 16 172 [true,false,false,true] :=
  @free_part 172 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1001)

theorem part16a172s001 : Part 16 172 [false,false,true] :=
  @combine 16 172 [false,false,true] (by decide) part16a172s0001 part16a172s1001

theorem part16a172s0101 : Part 16 172 [false,true,false,true] :=
  @free_part 172 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0101)

theorem part16a172s1101 : Part 16 172 [true,true,false,true] :=
  @free_part 172 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1101)

theorem part16a172s101 : Part 16 172 [true,false,true] :=
  @combine 16 172 [true,false,true] (by decide) part16a172s0101 part16a172s1101

theorem part16a172s01 : Part 16 172 [false,true] :=
  @combine 16 172 [false,true] (by decide) part16a172s001 part16a172s101

theorem part16a172s0011 : Part 16 172 [false,false,true,true] :=
  @free_part 172 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0011)

theorem part16a172s1011 : Part 16 172 [true,false,true,true] :=
  @free_part 172 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1011)

theorem part16a172s011 : Part 16 172 [false,true,true] :=
  @combine 16 172 [false,true,true] (by decide) part16a172s0011 part16a172s1011

theorem part16a172s0111 : Part 16 172 [false,true,true,true] :=
  @free_part 172 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s0111)

theorem part16a172s1111 : Part 16 172 [true,true,true,true] :=
  @free_part 172 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a172s1111)

theorem part16a172s111 : Part 16 172 [true,true,true] :=
  @combine 16 172 [true,true,true] (by decide) part16a172s0111 part16a172s1111

theorem part16a172s11 : Part 16 172 [true,true] :=
  @combine 16 172 [true,true] (by decide) part16a172s011 part16a172s111

theorem part16a172s1 : Part 16 172 [true] :=
  @combine 16 172 [true] (by decide) part16a172s01 part16a172s11

theorem part16a172s : Part 16 172 [] :=
  @combine 16 172 [] (by decide) part16a172s0 part16a172s1

theorem row16a172n1 : Block 16 172 1 :=
  by
    intro i hl hu
    rw [show i=172 by omega]
    exact finish part16a172s

theorem row16a171n2 : Block 16 171 2 :=
  @merge 16 171 1 1 row16a171n1 row16a172n1

theorem row16a169n4 : Block 16 169 4 :=
  @merge 16 169 2 2 row16a169n2 row16a171n2

theorem part16a173s0000 : Part 16 173 [false,false,false,false] :=
  @free_part 173 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0000)

theorem part16a173s1000 : Part 16 173 [true,false,false,false] :=
  @free_part 173 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1000)

theorem part16a173s000 : Part 16 173 [false,false,false] :=
  @combine 16 173 [false,false,false] (by decide) part16a173s0000 part16a173s1000

theorem part16a173s0100 : Part 16 173 [false,true,false,false] :=
  @free_part 173 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0100)

theorem part16a173s1100 : Part 16 173 [true,true,false,false] :=
  @free_part 173 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1100)

theorem part16a173s100 : Part 16 173 [true,false,false] :=
  @combine 16 173 [true,false,false] (by decide) part16a173s0100 part16a173s1100

theorem part16a173s00 : Part 16 173 [false,false] :=
  @combine 16 173 [false,false] (by decide) part16a173s000 part16a173s100

theorem part16a173s0010 : Part 16 173 [false,false,true,false] :=
  @free_part 173 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0010)

theorem part16a173s1010 : Part 16 173 [true,false,true,false] :=
  @free_part 173 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1010)

theorem part16a173s010 : Part 16 173 [false,true,false] :=
  @combine 16 173 [false,true,false] (by decide) part16a173s0010 part16a173s1010

theorem part16a173s0110 : Part 16 173 [false,true,true,false] :=
  @free_part 173 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0110)

theorem part16a173s1110 : Part 16 173 [true,true,true,false] :=
  @free_part 173 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1110)

theorem part16a173s110 : Part 16 173 [true,true,false] :=
  @combine 16 173 [true,true,false] (by decide) part16a173s0110 part16a173s1110

theorem part16a173s10 : Part 16 173 [true,false] :=
  @combine 16 173 [true,false] (by decide) part16a173s010 part16a173s110

theorem part16a173s0 : Part 16 173 [false] :=
  @combine 16 173 [false] (by decide) part16a173s00 part16a173s10

theorem part16a173s0001 : Part 16 173 [false,false,false,true] :=
  @free_part 173 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0001)

theorem part16a173s1001 : Part 16 173 [true,false,false,true] :=
  @free_part 173 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1001)

theorem part16a173s001 : Part 16 173 [false,false,true] :=
  @combine 16 173 [false,false,true] (by decide) part16a173s0001 part16a173s1001

theorem part16a173s0101 : Part 16 173 [false,true,false,true] :=
  @free_part 173 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0101)

theorem part16a173s1101 : Part 16 173 [true,true,false,true] :=
  @free_part 173 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1101)

theorem part16a173s101 : Part 16 173 [true,false,true] :=
  @combine 16 173 [true,false,true] (by decide) part16a173s0101 part16a173s1101

theorem part16a173s01 : Part 16 173 [false,true] :=
  @combine 16 173 [false,true] (by decide) part16a173s001 part16a173s101

theorem part16a173s0011 : Part 16 173 [false,false,true,true] :=
  @free_part 173 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0011)

theorem part16a173s1011 : Part 16 173 [true,false,true,true] :=
  @free_part 173 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1011)

theorem part16a173s011 : Part 16 173 [false,true,true] :=
  @combine 16 173 [false,true,true] (by decide) part16a173s0011 part16a173s1011

theorem part16a173s0111 : Part 16 173 [false,true,true,true] :=
  @free_part 173 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s0111)

theorem part16a173s1111 : Part 16 173 [true,true,true,true] :=
  @free_part 173 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a173s1111)

theorem part16a173s111 : Part 16 173 [true,true,true] :=
  @combine 16 173 [true,true,true] (by decide) part16a173s0111 part16a173s1111

theorem part16a173s11 : Part 16 173 [true,true] :=
  @combine 16 173 [true,true] (by decide) part16a173s011 part16a173s111

theorem part16a173s1 : Part 16 173 [true] :=
  @combine 16 173 [true] (by decide) part16a173s01 part16a173s11

theorem part16a173s : Part 16 173 [] :=
  @combine 16 173 [] (by decide) part16a173s0 part16a173s1

theorem row16a173n1 : Block 16 173 1 :=
  by
    intro i hl hu
    rw [show i=173 by omega]
    exact finish part16a173s

theorem part16a174s0000 : Part 16 174 [false,false,false,false] :=
  @free_part 174 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0000)

theorem part16a174s1000 : Part 16 174 [true,false,false,false] :=
  @free_part 174 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1000)

theorem part16a174s000 : Part 16 174 [false,false,false] :=
  @combine 16 174 [false,false,false] (by decide) part16a174s0000 part16a174s1000

theorem part16a174s0100 : Part 16 174 [false,true,false,false] :=
  @free_part 174 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0100)

theorem part16a174s1100 : Part 16 174 [true,true,false,false] :=
  @free_part 174 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1100)

theorem part16a174s100 : Part 16 174 [true,false,false] :=
  @combine 16 174 [true,false,false] (by decide) part16a174s0100 part16a174s1100

theorem part16a174s00 : Part 16 174 [false,false] :=
  @combine 16 174 [false,false] (by decide) part16a174s000 part16a174s100

theorem part16a174s0010 : Part 16 174 [false,false,true,false] :=
  @free_part 174 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0010)

theorem part16a174s1010 : Part 16 174 [true,false,true,false] :=
  @free_part 174 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1010)

theorem part16a174s010 : Part 16 174 [false,true,false] :=
  @combine 16 174 [false,true,false] (by decide) part16a174s0010 part16a174s1010

theorem part16a174s0110 : Part 16 174 [false,true,true,false] :=
  @free_part 174 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0110)

theorem part16a174s1110 : Part 16 174 [true,true,true,false] :=
  @free_part 174 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1110)

theorem part16a174s110 : Part 16 174 [true,true,false] :=
  @combine 16 174 [true,true,false] (by decide) part16a174s0110 part16a174s1110

theorem part16a174s10 : Part 16 174 [true,false] :=
  @combine 16 174 [true,false] (by decide) part16a174s010 part16a174s110

theorem part16a174s0 : Part 16 174 [false] :=
  @combine 16 174 [false] (by decide) part16a174s00 part16a174s10

theorem part16a174s0001 : Part 16 174 [false,false,false,true] :=
  @free_part 174 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0001)

theorem part16a174s1001 : Part 16 174 [true,false,false,true] :=
  @free_part 174 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1001)

theorem part16a174s001 : Part 16 174 [false,false,true] :=
  @combine 16 174 [false,false,true] (by decide) part16a174s0001 part16a174s1001

theorem part16a174s0101 : Part 16 174 [false,true,false,true] :=
  @free_part 174 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0101)

theorem part16a174s1101 : Part 16 174 [true,true,false,true] :=
  @free_part 174 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1101)

theorem part16a174s101 : Part 16 174 [true,false,true] :=
  @combine 16 174 [true,false,true] (by decide) part16a174s0101 part16a174s1101

theorem part16a174s01 : Part 16 174 [false,true] :=
  @combine 16 174 [false,true] (by decide) part16a174s001 part16a174s101

theorem part16a174s0011 : Part 16 174 [false,false,true,true] :=
  @free_part 174 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0011)

theorem part16a174s1011 : Part 16 174 [true,false,true,true] :=
  @free_part 174 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1011)

theorem part16a174s011 : Part 16 174 [false,true,true] :=
  @combine 16 174 [false,true,true] (by decide) part16a174s0011 part16a174s1011

theorem part16a174s0111 : Part 16 174 [false,true,true,true] :=
  @free_part 174 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s0111)

theorem part16a174s1111 : Part 16 174 [true,true,true,true] :=
  @free_part 174 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a174s1111)

theorem part16a174s111 : Part 16 174 [true,true,true] :=
  @combine 16 174 [true,true,true] (by decide) part16a174s0111 part16a174s1111

theorem part16a174s11 : Part 16 174 [true,true] :=
  @combine 16 174 [true,true] (by decide) part16a174s011 part16a174s111

theorem part16a174s1 : Part 16 174 [true] :=
  @combine 16 174 [true] (by decide) part16a174s01 part16a174s11

theorem part16a174s : Part 16 174 [] :=
  @combine 16 174 [] (by decide) part16a174s0 part16a174s1

theorem row16a174n1 : Block 16 174 1 :=
  by
    intro i hl hu
    rw [show i=174 by omega]
    exact finish part16a174s

theorem row16a173n2 : Block 16 173 2 :=
  @merge 16 173 1 1 row16a173n1 row16a174n1

theorem part16a175s0000 : Part 16 175 [false,false,false,false] :=
  @free_part 175 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0000)

theorem part16a175s1000 : Part 16 175 [true,false,false,false] :=
  @free_part 175 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1000)

theorem part16a175s000 : Part 16 175 [false,false,false] :=
  @combine 16 175 [false,false,false] (by decide) part16a175s0000 part16a175s1000

theorem part16a175s0100 : Part 16 175 [false,true,false,false] :=
  @free_part 175 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0100)

theorem part16a175s1100 : Part 16 175 [true,true,false,false] :=
  @free_part 175 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1100)

theorem part16a175s100 : Part 16 175 [true,false,false] :=
  @combine 16 175 [true,false,false] (by decide) part16a175s0100 part16a175s1100

theorem part16a175s00 : Part 16 175 [false,false] :=
  @combine 16 175 [false,false] (by decide) part16a175s000 part16a175s100

theorem part16a175s0010 : Part 16 175 [false,false,true,false] :=
  @free_part 175 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0010)

theorem part16a175s1010 : Part 16 175 [true,false,true,false] :=
  @free_part 175 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1010)

theorem part16a175s010 : Part 16 175 [false,true,false] :=
  @combine 16 175 [false,true,false] (by decide) part16a175s0010 part16a175s1010

theorem part16a175s0110 : Part 16 175 [false,true,true,false] :=
  @free_part 175 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0110)

theorem part16a175s1110 : Part 16 175 [true,true,true,false] :=
  @free_part 175 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1110)

theorem part16a175s110 : Part 16 175 [true,true,false] :=
  @combine 16 175 [true,true,false] (by decide) part16a175s0110 part16a175s1110

theorem part16a175s10 : Part 16 175 [true,false] :=
  @combine 16 175 [true,false] (by decide) part16a175s010 part16a175s110

theorem part16a175s0 : Part 16 175 [false] :=
  @combine 16 175 [false] (by decide) part16a175s00 part16a175s10

theorem part16a175s0001 : Part 16 175 [false,false,false,true] :=
  @free_part 175 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0001)

theorem part16a175s1001 : Part 16 175 [true,false,false,true] :=
  @free_part 175 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1001)

theorem part16a175s001 : Part 16 175 [false,false,true] :=
  @combine 16 175 [false,false,true] (by decide) part16a175s0001 part16a175s1001

theorem part16a175s0101 : Part 16 175 [false,true,false,true] :=
  @free_part 175 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0101)

theorem part16a175s1101 : Part 16 175 [true,true,false,true] :=
  @free_part 175 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1101)

theorem part16a175s101 : Part 16 175 [true,false,true] :=
  @combine 16 175 [true,false,true] (by decide) part16a175s0101 part16a175s1101

theorem part16a175s01 : Part 16 175 [false,true] :=
  @combine 16 175 [false,true] (by decide) part16a175s001 part16a175s101

theorem part16a175s0011 : Part 16 175 [false,false,true,true] :=
  @free_part 175 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0011)

theorem part16a175s1011 : Part 16 175 [true,false,true,true] :=
  @free_part 175 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1011)

theorem part16a175s011 : Part 16 175 [false,true,true] :=
  @combine 16 175 [false,true,true] (by decide) part16a175s0011 part16a175s1011

theorem part16a175s0111 : Part 16 175 [false,true,true,true] :=
  @free_part 175 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s0111)

theorem part16a175s1111 : Part 16 175 [true,true,true,true] :=
  @free_part 175 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a175s1111)

theorem part16a175s111 : Part 16 175 [true,true,true] :=
  @combine 16 175 [true,true,true] (by decide) part16a175s0111 part16a175s1111

theorem part16a175s11 : Part 16 175 [true,true] :=
  @combine 16 175 [true,true] (by decide) part16a175s011 part16a175s111

theorem part16a175s1 : Part 16 175 [true] :=
  @combine 16 175 [true] (by decide) part16a175s01 part16a175s11

theorem part16a175s : Part 16 175 [] :=
  @combine 16 175 [] (by decide) part16a175s0 part16a175s1

theorem row16a175n1 : Block 16 175 1 :=
  by
    intro i hl hu
    rw [show i=175 by omega]
    exact finish part16a175s

theorem part16a176s0000 : Part 16 176 [false,false,false,false] :=
  @free_part 176 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0000)

theorem part16a176s1000 : Part 16 176 [true,false,false,false] :=
  @free_part 176 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1000)

theorem part16a176s000 : Part 16 176 [false,false,false] :=
  @combine 16 176 [false,false,false] (by decide) part16a176s0000 part16a176s1000

theorem part16a176s0100 : Part 16 176 [false,true,false,false] :=
  @free_part 176 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0100)

theorem part16a176s1100 : Part 16 176 [true,true,false,false] :=
  @free_part 176 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1100)

theorem part16a176s100 : Part 16 176 [true,false,false] :=
  @combine 16 176 [true,false,false] (by decide) part16a176s0100 part16a176s1100

theorem part16a176s00 : Part 16 176 [false,false] :=
  @combine 16 176 [false,false] (by decide) part16a176s000 part16a176s100

theorem part16a176s0010 : Part 16 176 [false,false,true,false] :=
  @free_part 176 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0010)

theorem part16a176s1010 : Part 16 176 [true,false,true,false] :=
  @free_part 176 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1010)

theorem part16a176s010 : Part 16 176 [false,true,false] :=
  @combine 16 176 [false,true,false] (by decide) part16a176s0010 part16a176s1010

theorem part16a176s0110 : Part 16 176 [false,true,true,false] :=
  @free_part 176 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0110)

theorem part16a176s1110 : Part 16 176 [true,true,true,false] :=
  @free_part 176 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1110)

theorem part16a176s110 : Part 16 176 [true,true,false] :=
  @combine 16 176 [true,true,false] (by decide) part16a176s0110 part16a176s1110

theorem part16a176s10 : Part 16 176 [true,false] :=
  @combine 16 176 [true,false] (by decide) part16a176s010 part16a176s110

theorem part16a176s0 : Part 16 176 [false] :=
  @combine 16 176 [false] (by decide) part16a176s00 part16a176s10

theorem part16a176s0001 : Part 16 176 [false,false,false,true] :=
  @free_part 176 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0001)

theorem part16a176s1001 : Part 16 176 [true,false,false,true] :=
  @free_part 176 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1001)

theorem part16a176s001 : Part 16 176 [false,false,true] :=
  @combine 16 176 [false,false,true] (by decide) part16a176s0001 part16a176s1001

theorem part16a176s0101 : Part 16 176 [false,true,false,true] :=
  @free_part 176 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0101)

theorem part16a176s1101 : Part 16 176 [true,true,false,true] :=
  @free_part 176 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1101)

theorem part16a176s101 : Part 16 176 [true,false,true] :=
  @combine 16 176 [true,false,true] (by decide) part16a176s0101 part16a176s1101

theorem part16a176s01 : Part 16 176 [false,true] :=
  @combine 16 176 [false,true] (by decide) part16a176s001 part16a176s101

theorem part16a176s0011 : Part 16 176 [false,false,true,true] :=
  @free_part 176 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0011)

theorem part16a176s1011 : Part 16 176 [true,false,true,true] :=
  @free_part 176 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1011)

theorem part16a176s011 : Part 16 176 [false,true,true] :=
  @combine 16 176 [false,true,true] (by decide) part16a176s0011 part16a176s1011

theorem part16a176s0111 : Part 16 176 [false,true,true,true] :=
  @free_part 176 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s0111)

theorem part16a176s1111 : Part 16 176 [true,true,true,true] :=
  @free_part 176 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a176s1111)

theorem part16a176s111 : Part 16 176 [true,true,true] :=
  @combine 16 176 [true,true,true] (by decide) part16a176s0111 part16a176s1111

theorem part16a176s11 : Part 16 176 [true,true] :=
  @combine 16 176 [true,true] (by decide) part16a176s011 part16a176s111

theorem part16a176s1 : Part 16 176 [true] :=
  @combine 16 176 [true] (by decide) part16a176s01 part16a176s11

theorem part16a176s : Part 16 176 [] :=
  @combine 16 176 [] (by decide) part16a176s0 part16a176s1

theorem row16a176n1 : Block 16 176 1 :=
  by
    intro i hl hu
    rw [show i=176 by omega]
    exact finish part16a176s

theorem part16a177s0000 : Part 16 177 [false,false,false,false] :=
  @free_part 177 11 [false,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0000)

theorem part16a177s1000 : Part 16 177 [true,false,false,false] :=
  @free_part 177 11 [true,false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1000)

theorem part16a177s000 : Part 16 177 [false,false,false] :=
  @combine 16 177 [false,false,false] (by decide) part16a177s0000 part16a177s1000

theorem part16a177s0100 : Part 16 177 [false,true,false,false] :=
  @free_part 177 11 [false,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0100)

theorem part16a177s1100 : Part 16 177 [true,true,false,false] :=
  @free_part 177 11 [true,true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1100)

theorem part16a177s100 : Part 16 177 [true,false,false] :=
  @combine 16 177 [true,false,false] (by decide) part16a177s0100 part16a177s1100

theorem part16a177s00 : Part 16 177 [false,false] :=
  @combine 16 177 [false,false] (by decide) part16a177s000 part16a177s100

theorem part16a177s0010 : Part 16 177 [false,false,true,false] :=
  @free_part 177 11 [false,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0010)

theorem part16a177s1010 : Part 16 177 [true,false,true,false] :=
  @free_part 177 11 [true,false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1010)

theorem part16a177s010 : Part 16 177 [false,true,false] :=
  @combine 16 177 [false,true,false] (by decide) part16a177s0010 part16a177s1010

theorem part16a177s0110 : Part 16 177 [false,true,true,false] :=
  @free_part 177 11 [false,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0110)

theorem part16a177s1110 : Part 16 177 [true,true,true,false] :=
  @free_part 177 11 [true,true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1110)

theorem part16a177s110 : Part 16 177 [true,true,false] :=
  @combine 16 177 [true,true,false] (by decide) part16a177s0110 part16a177s1110

theorem part16a177s10 : Part 16 177 [true,false] :=
  @combine 16 177 [true,false] (by decide) part16a177s010 part16a177s110

theorem part16a177s0 : Part 16 177 [false] :=
  @combine 16 177 [false] (by decide) part16a177s00 part16a177s10

theorem part16a177s0001 : Part 16 177 [false,false,false,true] :=
  @free_part 177 11 [false,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0001)

theorem part16a177s1001 : Part 16 177 [true,false,false,true] :=
  @free_part 177 11 [true,false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1001)

theorem part16a177s001 : Part 16 177 [false,false,true] :=
  @combine 16 177 [false,false,true] (by decide) part16a177s0001 part16a177s1001

theorem part16a177s0101 : Part 16 177 [false,true,false,true] :=
  @free_part 177 11 [false,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0101)

theorem part16a177s1101 : Part 16 177 [true,true,false,true] :=
  @free_part 177 11 [true,true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1101)

theorem part16a177s101 : Part 16 177 [true,false,true] :=
  @combine 16 177 [true,false,true] (by decide) part16a177s0101 part16a177s1101

theorem part16a177s01 : Part 16 177 [false,true] :=
  @combine 16 177 [false,true] (by decide) part16a177s001 part16a177s101

theorem part16a177s0011 : Part 16 177 [false,false,true,true] :=
  @free_part 177 11 [false,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0011)

theorem part16a177s1011 : Part 16 177 [true,false,true,true] :=
  @free_part 177 11 [true,false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1011)

theorem part16a177s011 : Part 16 177 [false,true,true] :=
  @combine 16 177 [false,true,true] (by decide) part16a177s0011 part16a177s1011

theorem part16a177s0111 : Part 16 177 [false,true,true,true] :=
  @free_part 177 11 [false,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s0111)

theorem part16a177s1111 : Part 16 177 [true,true,true,true] :=
  @free_part 177 11 [true,true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a177s1111)

theorem part16a177s111 : Part 16 177 [true,true,true] :=
  @combine 16 177 [true,true,true] (by decide) part16a177s0111 part16a177s1111

theorem part16a177s11 : Part 16 177 [true,true] :=
  @combine 16 177 [true,true] (by decide) part16a177s011 part16a177s111

theorem part16a177s1 : Part 16 177 [true] :=
  @combine 16 177 [true] (by decide) part16a177s01 part16a177s11

theorem part16a177s : Part 16 177 [] :=
  @combine 16 177 [] (by decide) part16a177s0 part16a177s1

theorem row16a177n1 : Block 16 177 1 :=
  by
    intro i hl hu
    rw [show i=177 by omega]
    exact finish part16a177s

theorem row16a176n2 : Block 16 176 2 :=
  @merge 16 176 1 1 row16a176n1 row16a177n1

theorem row16a175n3 : Block 16 175 3 :=
  @merge 16 175 1 2 row16a175n1 row16a176n2

theorem row16a173n5 : Block 16 173 5 :=
  @merge 16 173 2 3 row16a173n2 row16a175n3

theorem row16a169n9 : Block 16 169 9 :=
  @merge 16 169 4 5 row16a169n4 row16a173n5

theorem row16a124n18 : Block 16 124 18 :=
  @merge 16 124 9 9 row16a124n9 row16a133n9

theorem row16a115n27 : Block 16 115 27 :=
  @merge 16 115 9 18 row16a115n9 row16a124n18

theorem row16a142n18 : Block 16 142 18 :=
  @merge 16 142 9 9 row16a142n9 row16a151n9

theorem row16a160n18 : Block 16 160 18 :=
  @merge 16 160 9 9 row16a160n9 row16a169n9

theorem row16a142n36 : Block 16 142 36 :=
  @merge 16 142 18 18 row16a142n18 row16a160n18

theorem row16a115n63 : Block 16 115 63 :=
  @merge 16 115 27 36 row16a115n27 row16a142n36

end PathPeriods.SearchBatch
