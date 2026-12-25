module

public import PathPeriods.LightProof
public import PathPeriods.DataM16A34N9
public import PathPeriods.DataM16A43N9
public import PathPeriods.DataM16A52N9
public import PathPeriods.DataM16A61N9
public import PathPeriods.DataM16A70N9
public import PathPeriods.DataM16A79N9
public import PathPeriods.DataM16A88N9
public import PathPeriods.DataM16A97N9
public import PathPeriods.DataM16A106N9

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem part16a34s000 : Part 16 34 [false,false,false] :=
  @free_part 34 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a34s000)

theorem part16a34s100 : Part 16 34 [true,false,false] :=
  @free_part 34 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a34s100)

theorem part16a34s00 : Part 16 34 [false,false] :=
  @combine 16 34 [false,false] (by decide) part16a34s000 part16a34s100

theorem part16a34s010 : Part 16 34 [false,true,false] :=
  @free_part 34 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a34s010)

theorem part16a34s110 : Part 16 34 [true,true,false] :=
  @free_part 34 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a34s110)

theorem part16a34s10 : Part 16 34 [true,false] :=
  @combine 16 34 [true,false] (by decide) part16a34s010 part16a34s110

theorem part16a34s0 : Part 16 34 [false] :=
  @combine 16 34 [false] (by decide) part16a34s00 part16a34s10

theorem part16a34s001 : Part 16 34 [false,false,true] :=
  @free_part 34 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a34s001)

theorem part16a34s101 : Part 16 34 [true,false,true] :=
  @free_part 34 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a34s101)

theorem part16a34s01 : Part 16 34 [false,true] :=
  @combine 16 34 [false,true] (by decide) part16a34s001 part16a34s101

theorem part16a34s011 : Part 16 34 [false,true,true] :=
  @free_part 34 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a34s011)

theorem part16a34s111 : Part 16 34 [true,true,true] :=
  @free_part 34 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a34s111)

theorem part16a34s11 : Part 16 34 [true,true] :=
  @combine 16 34 [true,true] (by decide) part16a34s011 part16a34s111

theorem part16a34s1 : Part 16 34 [true] :=
  @combine 16 34 [true] (by decide) part16a34s01 part16a34s11

theorem part16a34s : Part 16 34 [] :=
  @combine 16 34 [] (by decide) part16a34s0 part16a34s1

theorem row16a34n1 : Block 16 34 1 :=
  by
    intro i hl hu
    rw [show i=34 by omega]
    exact finish part16a34s

theorem part16a35s000 : Part 16 35 [false,false,false] :=
  @free_part 35 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a35s000)

theorem part16a35s100 : Part 16 35 [true,false,false] :=
  @free_part 35 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a35s100)

theorem part16a35s00 : Part 16 35 [false,false] :=
  @combine 16 35 [false,false] (by decide) part16a35s000 part16a35s100

theorem part16a35s010 : Part 16 35 [false,true,false] :=
  @free_part 35 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a35s010)

theorem part16a35s110 : Part 16 35 [true,true,false] :=
  @free_part 35 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a35s110)

theorem part16a35s10 : Part 16 35 [true,false] :=
  @combine 16 35 [true,false] (by decide) part16a35s010 part16a35s110

theorem part16a35s0 : Part 16 35 [false] :=
  @combine 16 35 [false] (by decide) part16a35s00 part16a35s10

theorem part16a35s001 : Part 16 35 [false,false,true] :=
  @free_part 35 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a35s001)

theorem part16a35s101 : Part 16 35 [true,false,true] :=
  @free_part 35 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a35s101)

theorem part16a35s01 : Part 16 35 [false,true] :=
  @combine 16 35 [false,true] (by decide) part16a35s001 part16a35s101

theorem part16a35s011 : Part 16 35 [false,true,true] :=
  @free_part 35 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a35s011)

theorem part16a35s111 : Part 16 35 [true,true,true] :=
  @free_part 35 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a35s111)

theorem part16a35s11 : Part 16 35 [true,true] :=
  @combine 16 35 [true,true] (by decide) part16a35s011 part16a35s111

theorem part16a35s1 : Part 16 35 [true] :=
  @combine 16 35 [true] (by decide) part16a35s01 part16a35s11

theorem part16a35s : Part 16 35 [] :=
  @combine 16 35 [] (by decide) part16a35s0 part16a35s1

theorem row16a35n1 : Block 16 35 1 :=
  by
    intro i hl hu
    rw [show i=35 by omega]
    exact finish part16a35s

theorem row16a34n2 : Block 16 34 2 :=
  @merge 16 34 1 1 row16a34n1 row16a35n1

theorem part16a36s000 : Part 16 36 [false,false,false] :=
  @free_part 36 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a36s000)

theorem part16a36s100 : Part 16 36 [true,false,false] :=
  @free_part 36 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a36s100)

theorem part16a36s00 : Part 16 36 [false,false] :=
  @combine 16 36 [false,false] (by decide) part16a36s000 part16a36s100

theorem part16a36s010 : Part 16 36 [false,true,false] :=
  @free_part 36 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a36s010)

theorem part16a36s110 : Part 16 36 [true,true,false] :=
  @free_part 36 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a36s110)

theorem part16a36s10 : Part 16 36 [true,false] :=
  @combine 16 36 [true,false] (by decide) part16a36s010 part16a36s110

theorem part16a36s0 : Part 16 36 [false] :=
  @combine 16 36 [false] (by decide) part16a36s00 part16a36s10

theorem part16a36s001 : Part 16 36 [false,false,true] :=
  @free_part 36 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a36s001)

theorem part16a36s101 : Part 16 36 [true,false,true] :=
  @free_part 36 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a36s101)

theorem part16a36s01 : Part 16 36 [false,true] :=
  @combine 16 36 [false,true] (by decide) part16a36s001 part16a36s101

theorem part16a36s011 : Part 16 36 [false,true,true] :=
  @free_part 36 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a36s011)

theorem part16a36s111 : Part 16 36 [true,true,true] :=
  @free_part 36 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a36s111)

theorem part16a36s11 : Part 16 36 [true,true] :=
  @combine 16 36 [true,true] (by decide) part16a36s011 part16a36s111

theorem part16a36s1 : Part 16 36 [true] :=
  @combine 16 36 [true] (by decide) part16a36s01 part16a36s11

theorem part16a36s : Part 16 36 [] :=
  @combine 16 36 [] (by decide) part16a36s0 part16a36s1

theorem row16a36n1 : Block 16 36 1 :=
  by
    intro i hl hu
    rw [show i=36 by omega]
    exact finish part16a36s

theorem part16a37s000 : Part 16 37 [false,false,false] :=
  @free_part 37 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a37s000)

theorem part16a37s100 : Part 16 37 [true,false,false] :=
  @free_part 37 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a37s100)

theorem part16a37s00 : Part 16 37 [false,false] :=
  @combine 16 37 [false,false] (by decide) part16a37s000 part16a37s100

theorem part16a37s010 : Part 16 37 [false,true,false] :=
  @free_part 37 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a37s010)

theorem part16a37s110 : Part 16 37 [true,true,false] :=
  @free_part 37 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a37s110)

theorem part16a37s10 : Part 16 37 [true,false] :=
  @combine 16 37 [true,false] (by decide) part16a37s010 part16a37s110

theorem part16a37s0 : Part 16 37 [false] :=
  @combine 16 37 [false] (by decide) part16a37s00 part16a37s10

theorem part16a37s001 : Part 16 37 [false,false,true] :=
  @free_part 37 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a37s001)

theorem part16a37s101 : Part 16 37 [true,false,true] :=
  @free_part 37 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a37s101)

theorem part16a37s01 : Part 16 37 [false,true] :=
  @combine 16 37 [false,true] (by decide) part16a37s001 part16a37s101

theorem part16a37s011 : Part 16 37 [false,true,true] :=
  @free_part 37 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a37s011)

theorem part16a37s111 : Part 16 37 [true,true,true] :=
  @free_part 37 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a37s111)

theorem part16a37s11 : Part 16 37 [true,true] :=
  @combine 16 37 [true,true] (by decide) part16a37s011 part16a37s111

theorem part16a37s1 : Part 16 37 [true] :=
  @combine 16 37 [true] (by decide) part16a37s01 part16a37s11

theorem part16a37s : Part 16 37 [] :=
  @combine 16 37 [] (by decide) part16a37s0 part16a37s1

theorem row16a37n1 : Block 16 37 1 :=
  by
    intro i hl hu
    rw [show i=37 by omega]
    exact finish part16a37s

theorem row16a36n2 : Block 16 36 2 :=
  @merge 16 36 1 1 row16a36n1 row16a37n1

theorem row16a34n4 : Block 16 34 4 :=
  @merge 16 34 2 2 row16a34n2 row16a36n2

theorem part16a38s000 : Part 16 38 [false,false,false] :=
  @free_part 38 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a38s000)

theorem part16a38s100 : Part 16 38 [true,false,false] :=
  @free_part 38 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a38s100)

theorem part16a38s00 : Part 16 38 [false,false] :=
  @combine 16 38 [false,false] (by decide) part16a38s000 part16a38s100

theorem part16a38s010 : Part 16 38 [false,true,false] :=
  @free_part 38 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a38s010)

theorem part16a38s110 : Part 16 38 [true,true,false] :=
  @free_part 38 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a38s110)

theorem part16a38s10 : Part 16 38 [true,false] :=
  @combine 16 38 [true,false] (by decide) part16a38s010 part16a38s110

theorem part16a38s0 : Part 16 38 [false] :=
  @combine 16 38 [false] (by decide) part16a38s00 part16a38s10

theorem part16a38s001 : Part 16 38 [false,false,true] :=
  @free_part 38 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a38s001)

theorem part16a38s101 : Part 16 38 [true,false,true] :=
  @free_part 38 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a38s101)

theorem part16a38s01 : Part 16 38 [false,true] :=
  @combine 16 38 [false,true] (by decide) part16a38s001 part16a38s101

theorem part16a38s011 : Part 16 38 [false,true,true] :=
  @free_part 38 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a38s011)

theorem part16a38s111 : Part 16 38 [true,true,true] :=
  @free_part 38 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a38s111)

theorem part16a38s11 : Part 16 38 [true,true] :=
  @combine 16 38 [true,true] (by decide) part16a38s011 part16a38s111

theorem part16a38s1 : Part 16 38 [true] :=
  @combine 16 38 [true] (by decide) part16a38s01 part16a38s11

theorem part16a38s : Part 16 38 [] :=
  @combine 16 38 [] (by decide) part16a38s0 part16a38s1

theorem row16a38n1 : Block 16 38 1 :=
  by
    intro i hl hu
    rw [show i=38 by omega]
    exact finish part16a38s

theorem part16a39s000 : Part 16 39 [false,false,false] :=
  @free_part 39 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a39s000)

theorem part16a39s100 : Part 16 39 [true,false,false] :=
  @free_part 39 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a39s100)

theorem part16a39s00 : Part 16 39 [false,false] :=
  @combine 16 39 [false,false] (by decide) part16a39s000 part16a39s100

theorem part16a39s010 : Part 16 39 [false,true,false] :=
  @free_part 39 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a39s010)

theorem part16a39s110 : Part 16 39 [true,true,false] :=
  @free_part 39 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a39s110)

theorem part16a39s10 : Part 16 39 [true,false] :=
  @combine 16 39 [true,false] (by decide) part16a39s010 part16a39s110

theorem part16a39s0 : Part 16 39 [false] :=
  @combine 16 39 [false] (by decide) part16a39s00 part16a39s10

theorem part16a39s001 : Part 16 39 [false,false,true] :=
  @free_part 39 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a39s001)

theorem part16a39s101 : Part 16 39 [true,false,true] :=
  @free_part 39 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a39s101)

theorem part16a39s01 : Part 16 39 [false,true] :=
  @combine 16 39 [false,true] (by decide) part16a39s001 part16a39s101

theorem part16a39s011 : Part 16 39 [false,true,true] :=
  @free_part 39 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a39s011)

theorem part16a39s111 : Part 16 39 [true,true,true] :=
  @free_part 39 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a39s111)

theorem part16a39s11 : Part 16 39 [true,true] :=
  @combine 16 39 [true,true] (by decide) part16a39s011 part16a39s111

theorem part16a39s1 : Part 16 39 [true] :=
  @combine 16 39 [true] (by decide) part16a39s01 part16a39s11

theorem part16a39s : Part 16 39 [] :=
  @combine 16 39 [] (by decide) part16a39s0 part16a39s1

theorem row16a39n1 : Block 16 39 1 :=
  by
    intro i hl hu
    rw [show i=39 by omega]
    exact finish part16a39s

theorem row16a38n2 : Block 16 38 2 :=
  @merge 16 38 1 1 row16a38n1 row16a39n1

theorem part16a40s000 : Part 16 40 [false,false,false] :=
  @free_part 40 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a40s000)

theorem part16a40s100 : Part 16 40 [true,false,false] :=
  @free_part 40 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a40s100)

theorem part16a40s00 : Part 16 40 [false,false] :=
  @combine 16 40 [false,false] (by decide) part16a40s000 part16a40s100

theorem part16a40s010 : Part 16 40 [false,true,false] :=
  @free_part 40 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a40s010)

theorem part16a40s110 : Part 16 40 [true,true,false] :=
  @free_part 40 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a40s110)

theorem part16a40s10 : Part 16 40 [true,false] :=
  @combine 16 40 [true,false] (by decide) part16a40s010 part16a40s110

theorem part16a40s0 : Part 16 40 [false] :=
  @combine 16 40 [false] (by decide) part16a40s00 part16a40s10

theorem part16a40s001 : Part 16 40 [false,false,true] :=
  @free_part 40 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a40s001)

theorem part16a40s101 : Part 16 40 [true,false,true] :=
  @free_part 40 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a40s101)

theorem part16a40s01 : Part 16 40 [false,true] :=
  @combine 16 40 [false,true] (by decide) part16a40s001 part16a40s101

theorem part16a40s011 : Part 16 40 [false,true,true] :=
  @free_part 40 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a40s011)

theorem part16a40s111 : Part 16 40 [true,true,true] :=
  @free_part 40 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a40s111)

theorem part16a40s11 : Part 16 40 [true,true] :=
  @combine 16 40 [true,true] (by decide) part16a40s011 part16a40s111

theorem part16a40s1 : Part 16 40 [true] :=
  @combine 16 40 [true] (by decide) part16a40s01 part16a40s11

theorem part16a40s : Part 16 40 [] :=
  @combine 16 40 [] (by decide) part16a40s0 part16a40s1

theorem row16a40n1 : Block 16 40 1 :=
  by
    intro i hl hu
    rw [show i=40 by omega]
    exact finish part16a40s

theorem part16a41s000 : Part 16 41 [false,false,false] :=
  @free_part 41 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a41s000)

theorem part16a41s100 : Part 16 41 [true,false,false] :=
  @free_part 41 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a41s100)

theorem part16a41s00 : Part 16 41 [false,false] :=
  @combine 16 41 [false,false] (by decide) part16a41s000 part16a41s100

theorem part16a41s010 : Part 16 41 [false,true,false] :=
  @free_part 41 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a41s010)

theorem part16a41s110 : Part 16 41 [true,true,false] :=
  @free_part 41 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a41s110)

theorem part16a41s10 : Part 16 41 [true,false] :=
  @combine 16 41 [true,false] (by decide) part16a41s010 part16a41s110

theorem part16a41s0 : Part 16 41 [false] :=
  @combine 16 41 [false] (by decide) part16a41s00 part16a41s10

theorem part16a41s001 : Part 16 41 [false,false,true] :=
  @free_part 41 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a41s001)

theorem part16a41s101 : Part 16 41 [true,false,true] :=
  @free_part 41 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a41s101)

theorem part16a41s01 : Part 16 41 [false,true] :=
  @combine 16 41 [false,true] (by decide) part16a41s001 part16a41s101

theorem part16a41s011 : Part 16 41 [false,true,true] :=
  @free_part 41 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a41s011)

theorem part16a41s111 : Part 16 41 [true,true,true] :=
  @free_part 41 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a41s111)

theorem part16a41s11 : Part 16 41 [true,true] :=
  @combine 16 41 [true,true] (by decide) part16a41s011 part16a41s111

theorem part16a41s1 : Part 16 41 [true] :=
  @combine 16 41 [true] (by decide) part16a41s01 part16a41s11

theorem part16a41s : Part 16 41 [] :=
  @combine 16 41 [] (by decide) part16a41s0 part16a41s1

theorem row16a41n1 : Block 16 41 1 :=
  by
    intro i hl hu
    rw [show i=41 by omega]
    exact finish part16a41s

theorem part16a42s000 : Part 16 42 [false,false,false] :=
  @free_part 42 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a42s000)

theorem part16a42s100 : Part 16 42 [true,false,false] :=
  @free_part 42 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a42s100)

theorem part16a42s00 : Part 16 42 [false,false] :=
  @combine 16 42 [false,false] (by decide) part16a42s000 part16a42s100

theorem part16a42s010 : Part 16 42 [false,true,false] :=
  @free_part 42 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a42s010)

theorem part16a42s110 : Part 16 42 [true,true,false] :=
  @free_part 42 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a42s110)

theorem part16a42s10 : Part 16 42 [true,false] :=
  @combine 16 42 [true,false] (by decide) part16a42s010 part16a42s110

theorem part16a42s0 : Part 16 42 [false] :=
  @combine 16 42 [false] (by decide) part16a42s00 part16a42s10

theorem part16a42s001 : Part 16 42 [false,false,true] :=
  @free_part 42 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a42s001)

theorem part16a42s101 : Part 16 42 [true,false,true] :=
  @free_part 42 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a42s101)

theorem part16a42s01 : Part 16 42 [false,true] :=
  @combine 16 42 [false,true] (by decide) part16a42s001 part16a42s101

theorem part16a42s011 : Part 16 42 [false,true,true] :=
  @free_part 42 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a42s011)

theorem part16a42s111 : Part 16 42 [true,true,true] :=
  @free_part 42 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a42s111)

theorem part16a42s11 : Part 16 42 [true,true] :=
  @combine 16 42 [true,true] (by decide) part16a42s011 part16a42s111

theorem part16a42s1 : Part 16 42 [true] :=
  @combine 16 42 [true] (by decide) part16a42s01 part16a42s11

theorem part16a42s : Part 16 42 [] :=
  @combine 16 42 [] (by decide) part16a42s0 part16a42s1

theorem row16a42n1 : Block 16 42 1 :=
  by
    intro i hl hu
    rw [show i=42 by omega]
    exact finish part16a42s

theorem row16a41n2 : Block 16 41 2 :=
  @merge 16 41 1 1 row16a41n1 row16a42n1

theorem row16a40n3 : Block 16 40 3 :=
  @merge 16 40 1 2 row16a40n1 row16a41n2

theorem row16a38n5 : Block 16 38 5 :=
  @merge 16 38 2 3 row16a38n2 row16a40n3

theorem row16a34n9 : Block 16 34 9 :=
  @merge 16 34 4 5 row16a34n4 row16a38n5

theorem part16a43s000 : Part 16 43 [false,false,false] :=
  @free_part 43 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a43s000)

theorem part16a43s100 : Part 16 43 [true,false,false] :=
  @free_part 43 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a43s100)

theorem part16a43s00 : Part 16 43 [false,false] :=
  @combine 16 43 [false,false] (by decide) part16a43s000 part16a43s100

theorem part16a43s010 : Part 16 43 [false,true,false] :=
  @free_part 43 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a43s010)

theorem part16a43s110 : Part 16 43 [true,true,false] :=
  @free_part 43 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a43s110)

theorem part16a43s10 : Part 16 43 [true,false] :=
  @combine 16 43 [true,false] (by decide) part16a43s010 part16a43s110

theorem part16a43s0 : Part 16 43 [false] :=
  @combine 16 43 [false] (by decide) part16a43s00 part16a43s10

theorem part16a43s001 : Part 16 43 [false,false,true] :=
  @free_part 43 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a43s001)

theorem part16a43s101 : Part 16 43 [true,false,true] :=
  @free_part 43 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a43s101)

theorem part16a43s01 : Part 16 43 [false,true] :=
  @combine 16 43 [false,true] (by decide) part16a43s001 part16a43s101

theorem part16a43s011 : Part 16 43 [false,true,true] :=
  @free_part 43 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a43s011)

theorem part16a43s111 : Part 16 43 [true,true,true] :=
  @free_part 43 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a43s111)

theorem part16a43s11 : Part 16 43 [true,true] :=
  @combine 16 43 [true,true] (by decide) part16a43s011 part16a43s111

theorem part16a43s1 : Part 16 43 [true] :=
  @combine 16 43 [true] (by decide) part16a43s01 part16a43s11

theorem part16a43s : Part 16 43 [] :=
  @combine 16 43 [] (by decide) part16a43s0 part16a43s1

theorem row16a43n1 : Block 16 43 1 :=
  by
    intro i hl hu
    rw [show i=43 by omega]
    exact finish part16a43s

theorem part16a44s000 : Part 16 44 [false,false,false] :=
  @free_part 44 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a44s000)

theorem part16a44s100 : Part 16 44 [true,false,false] :=
  @free_part 44 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a44s100)

theorem part16a44s00 : Part 16 44 [false,false] :=
  @combine 16 44 [false,false] (by decide) part16a44s000 part16a44s100

theorem part16a44s010 : Part 16 44 [false,true,false] :=
  @free_part 44 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a44s010)

theorem part16a44s110 : Part 16 44 [true,true,false] :=
  @free_part 44 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a44s110)

theorem part16a44s10 : Part 16 44 [true,false] :=
  @combine 16 44 [true,false] (by decide) part16a44s010 part16a44s110

theorem part16a44s0 : Part 16 44 [false] :=
  @combine 16 44 [false] (by decide) part16a44s00 part16a44s10

theorem part16a44s001 : Part 16 44 [false,false,true] :=
  @free_part 44 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a44s001)

theorem part16a44s101 : Part 16 44 [true,false,true] :=
  @free_part 44 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a44s101)

theorem part16a44s01 : Part 16 44 [false,true] :=
  @combine 16 44 [false,true] (by decide) part16a44s001 part16a44s101

theorem part16a44s011 : Part 16 44 [false,true,true] :=
  @free_part 44 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a44s011)

theorem part16a44s111 : Part 16 44 [true,true,true] :=
  @free_part 44 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a44s111)

theorem part16a44s11 : Part 16 44 [true,true] :=
  @combine 16 44 [true,true] (by decide) part16a44s011 part16a44s111

theorem part16a44s1 : Part 16 44 [true] :=
  @combine 16 44 [true] (by decide) part16a44s01 part16a44s11

theorem part16a44s : Part 16 44 [] :=
  @combine 16 44 [] (by decide) part16a44s0 part16a44s1

theorem row16a44n1 : Block 16 44 1 :=
  by
    intro i hl hu
    rw [show i=44 by omega]
    exact finish part16a44s

theorem row16a43n2 : Block 16 43 2 :=
  @merge 16 43 1 1 row16a43n1 row16a44n1

theorem part16a45s000 : Part 16 45 [false,false,false] :=
  @free_part 45 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a45s000)

theorem part16a45s100 : Part 16 45 [true,false,false] :=
  @free_part 45 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a45s100)

theorem part16a45s00 : Part 16 45 [false,false] :=
  @combine 16 45 [false,false] (by decide) part16a45s000 part16a45s100

theorem part16a45s010 : Part 16 45 [false,true,false] :=
  @free_part 45 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a45s010)

theorem part16a45s110 : Part 16 45 [true,true,false] :=
  @free_part 45 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a45s110)

theorem part16a45s10 : Part 16 45 [true,false] :=
  @combine 16 45 [true,false] (by decide) part16a45s010 part16a45s110

theorem part16a45s0 : Part 16 45 [false] :=
  @combine 16 45 [false] (by decide) part16a45s00 part16a45s10

theorem part16a45s001 : Part 16 45 [false,false,true] :=
  @free_part 45 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a45s001)

theorem part16a45s101 : Part 16 45 [true,false,true] :=
  @free_part 45 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a45s101)

theorem part16a45s01 : Part 16 45 [false,true] :=
  @combine 16 45 [false,true] (by decide) part16a45s001 part16a45s101

theorem part16a45s011 : Part 16 45 [false,true,true] :=
  @free_part 45 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a45s011)

theorem part16a45s111 : Part 16 45 [true,true,true] :=
  @free_part 45 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a45s111)

theorem part16a45s11 : Part 16 45 [true,true] :=
  @combine 16 45 [true,true] (by decide) part16a45s011 part16a45s111

theorem part16a45s1 : Part 16 45 [true] :=
  @combine 16 45 [true] (by decide) part16a45s01 part16a45s11

theorem part16a45s : Part 16 45 [] :=
  @combine 16 45 [] (by decide) part16a45s0 part16a45s1

theorem row16a45n1 : Block 16 45 1 :=
  by
    intro i hl hu
    rw [show i=45 by omega]
    exact finish part16a45s

theorem part16a46s000 : Part 16 46 [false,false,false] :=
  @free_part 46 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a46s000)

theorem part16a46s100 : Part 16 46 [true,false,false] :=
  @free_part 46 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a46s100)

theorem part16a46s00 : Part 16 46 [false,false] :=
  @combine 16 46 [false,false] (by decide) part16a46s000 part16a46s100

theorem part16a46s010 : Part 16 46 [false,true,false] :=
  @free_part 46 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a46s010)

theorem part16a46s110 : Part 16 46 [true,true,false] :=
  @free_part 46 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a46s110)

theorem part16a46s10 : Part 16 46 [true,false] :=
  @combine 16 46 [true,false] (by decide) part16a46s010 part16a46s110

theorem part16a46s0 : Part 16 46 [false] :=
  @combine 16 46 [false] (by decide) part16a46s00 part16a46s10

theorem part16a46s001 : Part 16 46 [false,false,true] :=
  @free_part 46 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a46s001)

theorem part16a46s101 : Part 16 46 [true,false,true] :=
  @free_part 46 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a46s101)

theorem part16a46s01 : Part 16 46 [false,true] :=
  @combine 16 46 [false,true] (by decide) part16a46s001 part16a46s101

theorem part16a46s011 : Part 16 46 [false,true,true] :=
  @free_part 46 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a46s011)

theorem part16a46s111 : Part 16 46 [true,true,true] :=
  @free_part 46 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a46s111)

theorem part16a46s11 : Part 16 46 [true,true] :=
  @combine 16 46 [true,true] (by decide) part16a46s011 part16a46s111

theorem part16a46s1 : Part 16 46 [true] :=
  @combine 16 46 [true] (by decide) part16a46s01 part16a46s11

theorem part16a46s : Part 16 46 [] :=
  @combine 16 46 [] (by decide) part16a46s0 part16a46s1

theorem row16a46n1 : Block 16 46 1 :=
  by
    intro i hl hu
    rw [show i=46 by omega]
    exact finish part16a46s

theorem row16a45n2 : Block 16 45 2 :=
  @merge 16 45 1 1 row16a45n1 row16a46n1

theorem row16a43n4 : Block 16 43 4 :=
  @merge 16 43 2 2 row16a43n2 row16a45n2

theorem part16a47s000 : Part 16 47 [false,false,false] :=
  @free_part 47 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a47s000)

theorem part16a47s100 : Part 16 47 [true,false,false] :=
  @free_part 47 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a47s100)

theorem part16a47s00 : Part 16 47 [false,false] :=
  @combine 16 47 [false,false] (by decide) part16a47s000 part16a47s100

theorem part16a47s010 : Part 16 47 [false,true,false] :=
  @free_part 47 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a47s010)

theorem part16a47s110 : Part 16 47 [true,true,false] :=
  @free_part 47 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a47s110)

theorem part16a47s10 : Part 16 47 [true,false] :=
  @combine 16 47 [true,false] (by decide) part16a47s010 part16a47s110

theorem part16a47s0 : Part 16 47 [false] :=
  @combine 16 47 [false] (by decide) part16a47s00 part16a47s10

theorem part16a47s001 : Part 16 47 [false,false,true] :=
  @free_part 47 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a47s001)

theorem part16a47s101 : Part 16 47 [true,false,true] :=
  @free_part 47 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a47s101)

theorem part16a47s01 : Part 16 47 [false,true] :=
  @combine 16 47 [false,true] (by decide) part16a47s001 part16a47s101

theorem part16a47s011 : Part 16 47 [false,true,true] :=
  @free_part 47 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a47s011)

theorem part16a47s111 : Part 16 47 [true,true,true] :=
  @free_part 47 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a47s111)

theorem part16a47s11 : Part 16 47 [true,true] :=
  @combine 16 47 [true,true] (by decide) part16a47s011 part16a47s111

theorem part16a47s1 : Part 16 47 [true] :=
  @combine 16 47 [true] (by decide) part16a47s01 part16a47s11

theorem part16a47s : Part 16 47 [] :=
  @combine 16 47 [] (by decide) part16a47s0 part16a47s1

theorem row16a47n1 : Block 16 47 1 :=
  by
    intro i hl hu
    rw [show i=47 by omega]
    exact finish part16a47s

theorem part16a48s000 : Part 16 48 [false,false,false] :=
  @free_part 48 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a48s000)

theorem part16a48s100 : Part 16 48 [true,false,false] :=
  @free_part 48 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a48s100)

theorem part16a48s00 : Part 16 48 [false,false] :=
  @combine 16 48 [false,false] (by decide) part16a48s000 part16a48s100

theorem part16a48s010 : Part 16 48 [false,true,false] :=
  @free_part 48 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a48s010)

theorem part16a48s110 : Part 16 48 [true,true,false] :=
  @free_part 48 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a48s110)

theorem part16a48s10 : Part 16 48 [true,false] :=
  @combine 16 48 [true,false] (by decide) part16a48s010 part16a48s110

theorem part16a48s0 : Part 16 48 [false] :=
  @combine 16 48 [false] (by decide) part16a48s00 part16a48s10

theorem part16a48s001 : Part 16 48 [false,false,true] :=
  @free_part 48 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a48s001)

theorem part16a48s101 : Part 16 48 [true,false,true] :=
  @free_part 48 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a48s101)

theorem part16a48s01 : Part 16 48 [false,true] :=
  @combine 16 48 [false,true] (by decide) part16a48s001 part16a48s101

theorem part16a48s011 : Part 16 48 [false,true,true] :=
  @free_part 48 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a48s011)

theorem part16a48s111 : Part 16 48 [true,true,true] :=
  @free_part 48 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a48s111)

theorem part16a48s11 : Part 16 48 [true,true] :=
  @combine 16 48 [true,true] (by decide) part16a48s011 part16a48s111

theorem part16a48s1 : Part 16 48 [true] :=
  @combine 16 48 [true] (by decide) part16a48s01 part16a48s11

theorem part16a48s : Part 16 48 [] :=
  @combine 16 48 [] (by decide) part16a48s0 part16a48s1

theorem row16a48n1 : Block 16 48 1 :=
  by
    intro i hl hu
    rw [show i=48 by omega]
    exact finish part16a48s

theorem row16a47n2 : Block 16 47 2 :=
  @merge 16 47 1 1 row16a47n1 row16a48n1

theorem part16a49s000 : Part 16 49 [false,false,false] :=
  @free_part 49 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a49s000)

theorem part16a49s100 : Part 16 49 [true,false,false] :=
  @free_part 49 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a49s100)

theorem part16a49s00 : Part 16 49 [false,false] :=
  @combine 16 49 [false,false] (by decide) part16a49s000 part16a49s100

theorem part16a49s010 : Part 16 49 [false,true,false] :=
  @free_part 49 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a49s010)

theorem part16a49s110 : Part 16 49 [true,true,false] :=
  @free_part 49 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a49s110)

theorem part16a49s10 : Part 16 49 [true,false] :=
  @combine 16 49 [true,false] (by decide) part16a49s010 part16a49s110

theorem part16a49s0 : Part 16 49 [false] :=
  @combine 16 49 [false] (by decide) part16a49s00 part16a49s10

theorem part16a49s001 : Part 16 49 [false,false,true] :=
  @free_part 49 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a49s001)

theorem part16a49s101 : Part 16 49 [true,false,true] :=
  @free_part 49 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a49s101)

theorem part16a49s01 : Part 16 49 [false,true] :=
  @combine 16 49 [false,true] (by decide) part16a49s001 part16a49s101

theorem part16a49s011 : Part 16 49 [false,true,true] :=
  @free_part 49 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a49s011)

theorem part16a49s111 : Part 16 49 [true,true,true] :=
  @free_part 49 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a49s111)

theorem part16a49s11 : Part 16 49 [true,true] :=
  @combine 16 49 [true,true] (by decide) part16a49s011 part16a49s111

theorem part16a49s1 : Part 16 49 [true] :=
  @combine 16 49 [true] (by decide) part16a49s01 part16a49s11

theorem part16a49s : Part 16 49 [] :=
  @combine 16 49 [] (by decide) part16a49s0 part16a49s1

theorem row16a49n1 : Block 16 49 1 :=
  by
    intro i hl hu
    rw [show i=49 by omega]
    exact finish part16a49s

theorem part16a50s000 : Part 16 50 [false,false,false] :=
  @free_part 50 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a50s000)

theorem part16a50s100 : Part 16 50 [true,false,false] :=
  @free_part 50 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a50s100)

theorem part16a50s00 : Part 16 50 [false,false] :=
  @combine 16 50 [false,false] (by decide) part16a50s000 part16a50s100

theorem part16a50s010 : Part 16 50 [false,true,false] :=
  @free_part 50 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a50s010)

theorem part16a50s110 : Part 16 50 [true,true,false] :=
  @free_part 50 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a50s110)

theorem part16a50s10 : Part 16 50 [true,false] :=
  @combine 16 50 [true,false] (by decide) part16a50s010 part16a50s110

theorem part16a50s0 : Part 16 50 [false] :=
  @combine 16 50 [false] (by decide) part16a50s00 part16a50s10

theorem part16a50s001 : Part 16 50 [false,false,true] :=
  @free_part 50 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a50s001)

theorem part16a50s101 : Part 16 50 [true,false,true] :=
  @free_part 50 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a50s101)

theorem part16a50s01 : Part 16 50 [false,true] :=
  @combine 16 50 [false,true] (by decide) part16a50s001 part16a50s101

theorem part16a50s011 : Part 16 50 [false,true,true] :=
  @free_part 50 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a50s011)

theorem part16a50s111 : Part 16 50 [true,true,true] :=
  @free_part 50 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a50s111)

theorem part16a50s11 : Part 16 50 [true,true] :=
  @combine 16 50 [true,true] (by decide) part16a50s011 part16a50s111

theorem part16a50s1 : Part 16 50 [true] :=
  @combine 16 50 [true] (by decide) part16a50s01 part16a50s11

theorem part16a50s : Part 16 50 [] :=
  @combine 16 50 [] (by decide) part16a50s0 part16a50s1

theorem row16a50n1 : Block 16 50 1 :=
  by
    intro i hl hu
    rw [show i=50 by omega]
    exact finish part16a50s

theorem part16a51s000 : Part 16 51 [false,false,false] :=
  @free_part 51 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a51s000)

theorem part16a51s100 : Part 16 51 [true,false,false] :=
  @free_part 51 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a51s100)

theorem part16a51s00 : Part 16 51 [false,false] :=
  @combine 16 51 [false,false] (by decide) part16a51s000 part16a51s100

theorem part16a51s010 : Part 16 51 [false,true,false] :=
  @free_part 51 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a51s010)

theorem part16a51s110 : Part 16 51 [true,true,false] :=
  @free_part 51 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a51s110)

theorem part16a51s10 : Part 16 51 [true,false] :=
  @combine 16 51 [true,false] (by decide) part16a51s010 part16a51s110

theorem part16a51s0 : Part 16 51 [false] :=
  @combine 16 51 [false] (by decide) part16a51s00 part16a51s10

theorem part16a51s001 : Part 16 51 [false,false,true] :=
  @free_part 51 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a51s001)

theorem part16a51s101 : Part 16 51 [true,false,true] :=
  @free_part 51 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a51s101)

theorem part16a51s01 : Part 16 51 [false,true] :=
  @combine 16 51 [false,true] (by decide) part16a51s001 part16a51s101

theorem part16a51s011 : Part 16 51 [false,true,true] :=
  @free_part 51 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a51s011)

theorem part16a51s111 : Part 16 51 [true,true,true] :=
  @free_part 51 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a51s111)

theorem part16a51s11 : Part 16 51 [true,true] :=
  @combine 16 51 [true,true] (by decide) part16a51s011 part16a51s111

theorem part16a51s1 : Part 16 51 [true] :=
  @combine 16 51 [true] (by decide) part16a51s01 part16a51s11

theorem part16a51s : Part 16 51 [] :=
  @combine 16 51 [] (by decide) part16a51s0 part16a51s1

theorem row16a51n1 : Block 16 51 1 :=
  by
    intro i hl hu
    rw [show i=51 by omega]
    exact finish part16a51s

theorem row16a50n2 : Block 16 50 2 :=
  @merge 16 50 1 1 row16a50n1 row16a51n1

theorem row16a49n3 : Block 16 49 3 :=
  @merge 16 49 1 2 row16a49n1 row16a50n2

theorem row16a47n5 : Block 16 47 5 :=
  @merge 16 47 2 3 row16a47n2 row16a49n3

theorem row16a43n9 : Block 16 43 9 :=
  @merge 16 43 4 5 row16a43n4 row16a47n5

theorem part16a52s000 : Part 16 52 [false,false,false] :=
  @free_part 52 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a52s000)

theorem part16a52s100 : Part 16 52 [true,false,false] :=
  @free_part 52 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a52s100)

theorem part16a52s00 : Part 16 52 [false,false] :=
  @combine 16 52 [false,false] (by decide) part16a52s000 part16a52s100

theorem part16a52s010 : Part 16 52 [false,true,false] :=
  @free_part 52 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a52s010)

theorem part16a52s110 : Part 16 52 [true,true,false] :=
  @free_part 52 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a52s110)

theorem part16a52s10 : Part 16 52 [true,false] :=
  @combine 16 52 [true,false] (by decide) part16a52s010 part16a52s110

theorem part16a52s0 : Part 16 52 [false] :=
  @combine 16 52 [false] (by decide) part16a52s00 part16a52s10

theorem part16a52s001 : Part 16 52 [false,false,true] :=
  @free_part 52 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a52s001)

theorem part16a52s101 : Part 16 52 [true,false,true] :=
  @free_part 52 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a52s101)

theorem part16a52s01 : Part 16 52 [false,true] :=
  @combine 16 52 [false,true] (by decide) part16a52s001 part16a52s101

theorem part16a52s011 : Part 16 52 [false,true,true] :=
  @free_part 52 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a52s011)

theorem part16a52s111 : Part 16 52 [true,true,true] :=
  @free_part 52 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a52s111)

theorem part16a52s11 : Part 16 52 [true,true] :=
  @combine 16 52 [true,true] (by decide) part16a52s011 part16a52s111

theorem part16a52s1 : Part 16 52 [true] :=
  @combine 16 52 [true] (by decide) part16a52s01 part16a52s11

theorem part16a52s : Part 16 52 [] :=
  @combine 16 52 [] (by decide) part16a52s0 part16a52s1

theorem row16a52n1 : Block 16 52 1 :=
  by
    intro i hl hu
    rw [show i=52 by omega]
    exact finish part16a52s

theorem part16a53s000 : Part 16 53 [false,false,false] :=
  @free_part 53 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a53s000)

theorem part16a53s100 : Part 16 53 [true,false,false] :=
  @free_part 53 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a53s100)

theorem part16a53s00 : Part 16 53 [false,false] :=
  @combine 16 53 [false,false] (by decide) part16a53s000 part16a53s100

theorem part16a53s010 : Part 16 53 [false,true,false] :=
  @free_part 53 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a53s010)

theorem part16a53s110 : Part 16 53 [true,true,false] :=
  @free_part 53 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a53s110)

theorem part16a53s10 : Part 16 53 [true,false] :=
  @combine 16 53 [true,false] (by decide) part16a53s010 part16a53s110

theorem part16a53s0 : Part 16 53 [false] :=
  @combine 16 53 [false] (by decide) part16a53s00 part16a53s10

theorem part16a53s001 : Part 16 53 [false,false,true] :=
  @free_part 53 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a53s001)

theorem part16a53s101 : Part 16 53 [true,false,true] :=
  @free_part 53 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a53s101)

theorem part16a53s01 : Part 16 53 [false,true] :=
  @combine 16 53 [false,true] (by decide) part16a53s001 part16a53s101

theorem part16a53s011 : Part 16 53 [false,true,true] :=
  @free_part 53 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a53s011)

theorem part16a53s111 : Part 16 53 [true,true,true] :=
  @free_part 53 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a53s111)

theorem part16a53s11 : Part 16 53 [true,true] :=
  @combine 16 53 [true,true] (by decide) part16a53s011 part16a53s111

theorem part16a53s1 : Part 16 53 [true] :=
  @combine 16 53 [true] (by decide) part16a53s01 part16a53s11

theorem part16a53s : Part 16 53 [] :=
  @combine 16 53 [] (by decide) part16a53s0 part16a53s1

theorem row16a53n1 : Block 16 53 1 :=
  by
    intro i hl hu
    rw [show i=53 by omega]
    exact finish part16a53s

theorem row16a52n2 : Block 16 52 2 :=
  @merge 16 52 1 1 row16a52n1 row16a53n1

theorem part16a54s000 : Part 16 54 [false,false,false] :=
  @free_part 54 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a54s000)

theorem part16a54s100 : Part 16 54 [true,false,false] :=
  @free_part 54 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a54s100)

theorem part16a54s00 : Part 16 54 [false,false] :=
  @combine 16 54 [false,false] (by decide) part16a54s000 part16a54s100

theorem part16a54s010 : Part 16 54 [false,true,false] :=
  @free_part 54 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a54s010)

theorem part16a54s110 : Part 16 54 [true,true,false] :=
  @free_part 54 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a54s110)

theorem part16a54s10 : Part 16 54 [true,false] :=
  @combine 16 54 [true,false] (by decide) part16a54s010 part16a54s110

theorem part16a54s0 : Part 16 54 [false] :=
  @combine 16 54 [false] (by decide) part16a54s00 part16a54s10

theorem part16a54s001 : Part 16 54 [false,false,true] :=
  @free_part 54 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a54s001)

theorem part16a54s101 : Part 16 54 [true,false,true] :=
  @free_part 54 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a54s101)

theorem part16a54s01 : Part 16 54 [false,true] :=
  @combine 16 54 [false,true] (by decide) part16a54s001 part16a54s101

theorem part16a54s011 : Part 16 54 [false,true,true] :=
  @free_part 54 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a54s011)

theorem part16a54s111 : Part 16 54 [true,true,true] :=
  @free_part 54 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a54s111)

theorem part16a54s11 : Part 16 54 [true,true] :=
  @combine 16 54 [true,true] (by decide) part16a54s011 part16a54s111

theorem part16a54s1 : Part 16 54 [true] :=
  @combine 16 54 [true] (by decide) part16a54s01 part16a54s11

theorem part16a54s : Part 16 54 [] :=
  @combine 16 54 [] (by decide) part16a54s0 part16a54s1

theorem row16a54n1 : Block 16 54 1 :=
  by
    intro i hl hu
    rw [show i=54 by omega]
    exact finish part16a54s

theorem part16a55s000 : Part 16 55 [false,false,false] :=
  @free_part 55 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a55s000)

theorem part16a55s100 : Part 16 55 [true,false,false] :=
  @free_part 55 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a55s100)

theorem part16a55s00 : Part 16 55 [false,false] :=
  @combine 16 55 [false,false] (by decide) part16a55s000 part16a55s100

theorem part16a55s010 : Part 16 55 [false,true,false] :=
  @free_part 55 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a55s010)

theorem part16a55s110 : Part 16 55 [true,true,false] :=
  @free_part 55 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a55s110)

theorem part16a55s10 : Part 16 55 [true,false] :=
  @combine 16 55 [true,false] (by decide) part16a55s010 part16a55s110

theorem part16a55s0 : Part 16 55 [false] :=
  @combine 16 55 [false] (by decide) part16a55s00 part16a55s10

theorem part16a55s001 : Part 16 55 [false,false,true] :=
  @free_part 55 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a55s001)

theorem part16a55s101 : Part 16 55 [true,false,true] :=
  @free_part 55 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a55s101)

theorem part16a55s01 : Part 16 55 [false,true] :=
  @combine 16 55 [false,true] (by decide) part16a55s001 part16a55s101

theorem part16a55s011 : Part 16 55 [false,true,true] :=
  @free_part 55 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a55s011)

theorem part16a55s111 : Part 16 55 [true,true,true] :=
  @free_part 55 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a55s111)

theorem part16a55s11 : Part 16 55 [true,true] :=
  @combine 16 55 [true,true] (by decide) part16a55s011 part16a55s111

theorem part16a55s1 : Part 16 55 [true] :=
  @combine 16 55 [true] (by decide) part16a55s01 part16a55s11

theorem part16a55s : Part 16 55 [] :=
  @combine 16 55 [] (by decide) part16a55s0 part16a55s1

theorem row16a55n1 : Block 16 55 1 :=
  by
    intro i hl hu
    rw [show i=55 by omega]
    exact finish part16a55s

theorem row16a54n2 : Block 16 54 2 :=
  @merge 16 54 1 1 row16a54n1 row16a55n1

theorem row16a52n4 : Block 16 52 4 :=
  @merge 16 52 2 2 row16a52n2 row16a54n2

theorem part16a56s000 : Part 16 56 [false,false,false] :=
  @free_part 56 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a56s000)

theorem part16a56s100 : Part 16 56 [true,false,false] :=
  @free_part 56 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a56s100)

theorem part16a56s00 : Part 16 56 [false,false] :=
  @combine 16 56 [false,false] (by decide) part16a56s000 part16a56s100

theorem part16a56s010 : Part 16 56 [false,true,false] :=
  @free_part 56 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a56s010)

theorem part16a56s110 : Part 16 56 [true,true,false] :=
  @free_part 56 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a56s110)

theorem part16a56s10 : Part 16 56 [true,false] :=
  @combine 16 56 [true,false] (by decide) part16a56s010 part16a56s110

theorem part16a56s0 : Part 16 56 [false] :=
  @combine 16 56 [false] (by decide) part16a56s00 part16a56s10

theorem part16a56s001 : Part 16 56 [false,false,true] :=
  @free_part 56 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a56s001)

theorem part16a56s101 : Part 16 56 [true,false,true] :=
  @free_part 56 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a56s101)

theorem part16a56s01 : Part 16 56 [false,true] :=
  @combine 16 56 [false,true] (by decide) part16a56s001 part16a56s101

theorem part16a56s011 : Part 16 56 [false,true,true] :=
  @free_part 56 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a56s011)

theorem part16a56s111 : Part 16 56 [true,true,true] :=
  @free_part 56 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a56s111)

theorem part16a56s11 : Part 16 56 [true,true] :=
  @combine 16 56 [true,true] (by decide) part16a56s011 part16a56s111

theorem part16a56s1 : Part 16 56 [true] :=
  @combine 16 56 [true] (by decide) part16a56s01 part16a56s11

theorem part16a56s : Part 16 56 [] :=
  @combine 16 56 [] (by decide) part16a56s0 part16a56s1

theorem row16a56n1 : Block 16 56 1 :=
  by
    intro i hl hu
    rw [show i=56 by omega]
    exact finish part16a56s

theorem part16a57s000 : Part 16 57 [false,false,false] :=
  @free_part 57 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a57s000)

theorem part16a57s100 : Part 16 57 [true,false,false] :=
  @free_part 57 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a57s100)

theorem part16a57s00 : Part 16 57 [false,false] :=
  @combine 16 57 [false,false] (by decide) part16a57s000 part16a57s100

theorem part16a57s010 : Part 16 57 [false,true,false] :=
  @free_part 57 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a57s010)

theorem part16a57s110 : Part 16 57 [true,true,false] :=
  @free_part 57 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a57s110)

theorem part16a57s10 : Part 16 57 [true,false] :=
  @combine 16 57 [true,false] (by decide) part16a57s010 part16a57s110

theorem part16a57s0 : Part 16 57 [false] :=
  @combine 16 57 [false] (by decide) part16a57s00 part16a57s10

theorem part16a57s001 : Part 16 57 [false,false,true] :=
  @free_part 57 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a57s001)

theorem part16a57s101 : Part 16 57 [true,false,true] :=
  @free_part 57 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a57s101)

theorem part16a57s01 : Part 16 57 [false,true] :=
  @combine 16 57 [false,true] (by decide) part16a57s001 part16a57s101

theorem part16a57s011 : Part 16 57 [false,true,true] :=
  @free_part 57 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a57s011)

theorem part16a57s111 : Part 16 57 [true,true,true] :=
  @free_part 57 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a57s111)

theorem part16a57s11 : Part 16 57 [true,true] :=
  @combine 16 57 [true,true] (by decide) part16a57s011 part16a57s111

theorem part16a57s1 : Part 16 57 [true] :=
  @combine 16 57 [true] (by decide) part16a57s01 part16a57s11

theorem part16a57s : Part 16 57 [] :=
  @combine 16 57 [] (by decide) part16a57s0 part16a57s1

theorem row16a57n1 : Block 16 57 1 :=
  by
    intro i hl hu
    rw [show i=57 by omega]
    exact finish part16a57s

theorem row16a56n2 : Block 16 56 2 :=
  @merge 16 56 1 1 row16a56n1 row16a57n1

theorem part16a58s000 : Part 16 58 [false,false,false] :=
  @free_part 58 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a58s000)

theorem part16a58s100 : Part 16 58 [true,false,false] :=
  @free_part 58 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a58s100)

theorem part16a58s00 : Part 16 58 [false,false] :=
  @combine 16 58 [false,false] (by decide) part16a58s000 part16a58s100

theorem part16a58s010 : Part 16 58 [false,true,false] :=
  @free_part 58 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a58s010)

theorem part16a58s110 : Part 16 58 [true,true,false] :=
  @free_part 58 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a58s110)

theorem part16a58s10 : Part 16 58 [true,false] :=
  @combine 16 58 [true,false] (by decide) part16a58s010 part16a58s110

theorem part16a58s0 : Part 16 58 [false] :=
  @combine 16 58 [false] (by decide) part16a58s00 part16a58s10

theorem part16a58s001 : Part 16 58 [false,false,true] :=
  @free_part 58 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a58s001)

theorem part16a58s101 : Part 16 58 [true,false,true] :=
  @free_part 58 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a58s101)

theorem part16a58s01 : Part 16 58 [false,true] :=
  @combine 16 58 [false,true] (by decide) part16a58s001 part16a58s101

theorem part16a58s011 : Part 16 58 [false,true,true] :=
  @free_part 58 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a58s011)

theorem part16a58s111 : Part 16 58 [true,true,true] :=
  @free_part 58 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a58s111)

theorem part16a58s11 : Part 16 58 [true,true] :=
  @combine 16 58 [true,true] (by decide) part16a58s011 part16a58s111

theorem part16a58s1 : Part 16 58 [true] :=
  @combine 16 58 [true] (by decide) part16a58s01 part16a58s11

theorem part16a58s : Part 16 58 [] :=
  @combine 16 58 [] (by decide) part16a58s0 part16a58s1

theorem row16a58n1 : Block 16 58 1 :=
  by
    intro i hl hu
    rw [show i=58 by omega]
    exact finish part16a58s

theorem part16a59s000 : Part 16 59 [false,false,false] :=
  @free_part 59 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a59s000)

theorem part16a59s100 : Part 16 59 [true,false,false] :=
  @free_part 59 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a59s100)

theorem part16a59s00 : Part 16 59 [false,false] :=
  @combine 16 59 [false,false] (by decide) part16a59s000 part16a59s100

theorem part16a59s010 : Part 16 59 [false,true,false] :=
  @free_part 59 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a59s010)

theorem part16a59s110 : Part 16 59 [true,true,false] :=
  @free_part 59 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a59s110)

theorem part16a59s10 : Part 16 59 [true,false] :=
  @combine 16 59 [true,false] (by decide) part16a59s010 part16a59s110

theorem part16a59s0 : Part 16 59 [false] :=
  @combine 16 59 [false] (by decide) part16a59s00 part16a59s10

theorem part16a59s001 : Part 16 59 [false,false,true] :=
  @free_part 59 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a59s001)

theorem part16a59s101 : Part 16 59 [true,false,true] :=
  @free_part 59 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a59s101)

theorem part16a59s01 : Part 16 59 [false,true] :=
  @combine 16 59 [false,true] (by decide) part16a59s001 part16a59s101

theorem part16a59s011 : Part 16 59 [false,true,true] :=
  @free_part 59 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a59s011)

theorem part16a59s111 : Part 16 59 [true,true,true] :=
  @free_part 59 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a59s111)

theorem part16a59s11 : Part 16 59 [true,true] :=
  @combine 16 59 [true,true] (by decide) part16a59s011 part16a59s111

theorem part16a59s1 : Part 16 59 [true] :=
  @combine 16 59 [true] (by decide) part16a59s01 part16a59s11

theorem part16a59s : Part 16 59 [] :=
  @combine 16 59 [] (by decide) part16a59s0 part16a59s1

theorem row16a59n1 : Block 16 59 1 :=
  by
    intro i hl hu
    rw [show i=59 by omega]
    exact finish part16a59s

theorem part16a60s000 : Part 16 60 [false,false,false] :=
  @free_part 60 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a60s000)

theorem part16a60s100 : Part 16 60 [true,false,false] :=
  @free_part 60 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a60s100)

theorem part16a60s00 : Part 16 60 [false,false] :=
  @combine 16 60 [false,false] (by decide) part16a60s000 part16a60s100

theorem part16a60s010 : Part 16 60 [false,true,false] :=
  @free_part 60 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a60s010)

theorem part16a60s110 : Part 16 60 [true,true,false] :=
  @free_part 60 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a60s110)

theorem part16a60s10 : Part 16 60 [true,false] :=
  @combine 16 60 [true,false] (by decide) part16a60s010 part16a60s110

theorem part16a60s0 : Part 16 60 [false] :=
  @combine 16 60 [false] (by decide) part16a60s00 part16a60s10

theorem part16a60s001 : Part 16 60 [false,false,true] :=
  @free_part 60 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a60s001)

theorem part16a60s101 : Part 16 60 [true,false,true] :=
  @free_part 60 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a60s101)

theorem part16a60s01 : Part 16 60 [false,true] :=
  @combine 16 60 [false,true] (by decide) part16a60s001 part16a60s101

theorem part16a60s011 : Part 16 60 [false,true,true] :=
  @free_part 60 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a60s011)

theorem part16a60s111 : Part 16 60 [true,true,true] :=
  @free_part 60 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a60s111)

theorem part16a60s11 : Part 16 60 [true,true] :=
  @combine 16 60 [true,true] (by decide) part16a60s011 part16a60s111

theorem part16a60s1 : Part 16 60 [true] :=
  @combine 16 60 [true] (by decide) part16a60s01 part16a60s11

theorem part16a60s : Part 16 60 [] :=
  @combine 16 60 [] (by decide) part16a60s0 part16a60s1

theorem row16a60n1 : Block 16 60 1 :=
  by
    intro i hl hu
    rw [show i=60 by omega]
    exact finish part16a60s

theorem row16a59n2 : Block 16 59 2 :=
  @merge 16 59 1 1 row16a59n1 row16a60n1

theorem row16a58n3 : Block 16 58 3 :=
  @merge 16 58 1 2 row16a58n1 row16a59n2

theorem row16a56n5 : Block 16 56 5 :=
  @merge 16 56 2 3 row16a56n2 row16a58n3

theorem row16a52n9 : Block 16 52 9 :=
  @merge 16 52 4 5 row16a52n4 row16a56n5

theorem part16a61s000 : Part 16 61 [false,false,false] :=
  @free_part 61 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a61s000)

theorem part16a61s100 : Part 16 61 [true,false,false] :=
  @free_part 61 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a61s100)

theorem part16a61s00 : Part 16 61 [false,false] :=
  @combine 16 61 [false,false] (by decide) part16a61s000 part16a61s100

theorem part16a61s010 : Part 16 61 [false,true,false] :=
  @free_part 61 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a61s010)

theorem part16a61s110 : Part 16 61 [true,true,false] :=
  @free_part 61 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a61s110)

theorem part16a61s10 : Part 16 61 [true,false] :=
  @combine 16 61 [true,false] (by decide) part16a61s010 part16a61s110

theorem part16a61s0 : Part 16 61 [false] :=
  @combine 16 61 [false] (by decide) part16a61s00 part16a61s10

theorem part16a61s001 : Part 16 61 [false,false,true] :=
  @free_part 61 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a61s001)

theorem part16a61s101 : Part 16 61 [true,false,true] :=
  @free_part 61 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a61s101)

theorem part16a61s01 : Part 16 61 [false,true] :=
  @combine 16 61 [false,true] (by decide) part16a61s001 part16a61s101

theorem part16a61s011 : Part 16 61 [false,true,true] :=
  @free_part 61 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a61s011)

theorem part16a61s111 : Part 16 61 [true,true,true] :=
  @free_part 61 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a61s111)

theorem part16a61s11 : Part 16 61 [true,true] :=
  @combine 16 61 [true,true] (by decide) part16a61s011 part16a61s111

theorem part16a61s1 : Part 16 61 [true] :=
  @combine 16 61 [true] (by decide) part16a61s01 part16a61s11

theorem part16a61s : Part 16 61 [] :=
  @combine 16 61 [] (by decide) part16a61s0 part16a61s1

theorem row16a61n1 : Block 16 61 1 :=
  by
    intro i hl hu
    rw [show i=61 by omega]
    exact finish part16a61s

theorem part16a62s000 : Part 16 62 [false,false,false] :=
  @free_part 62 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a62s000)

theorem part16a62s100 : Part 16 62 [true,false,false] :=
  @free_part 62 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a62s100)

theorem part16a62s00 : Part 16 62 [false,false] :=
  @combine 16 62 [false,false] (by decide) part16a62s000 part16a62s100

theorem part16a62s010 : Part 16 62 [false,true,false] :=
  @free_part 62 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a62s010)

theorem part16a62s110 : Part 16 62 [true,true,false] :=
  @free_part 62 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a62s110)

theorem part16a62s10 : Part 16 62 [true,false] :=
  @combine 16 62 [true,false] (by decide) part16a62s010 part16a62s110

theorem part16a62s0 : Part 16 62 [false] :=
  @combine 16 62 [false] (by decide) part16a62s00 part16a62s10

theorem part16a62s001 : Part 16 62 [false,false,true] :=
  @free_part 62 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a62s001)

theorem part16a62s101 : Part 16 62 [true,false,true] :=
  @free_part 62 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a62s101)

theorem part16a62s01 : Part 16 62 [false,true] :=
  @combine 16 62 [false,true] (by decide) part16a62s001 part16a62s101

theorem part16a62s011 : Part 16 62 [false,true,true] :=
  @free_part 62 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a62s011)

theorem part16a62s111 : Part 16 62 [true,true,true] :=
  @free_part 62 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a62s111)

theorem part16a62s11 : Part 16 62 [true,true] :=
  @combine 16 62 [true,true] (by decide) part16a62s011 part16a62s111

theorem part16a62s1 : Part 16 62 [true] :=
  @combine 16 62 [true] (by decide) part16a62s01 part16a62s11

theorem part16a62s : Part 16 62 [] :=
  @combine 16 62 [] (by decide) part16a62s0 part16a62s1

theorem row16a62n1 : Block 16 62 1 :=
  by
    intro i hl hu
    rw [show i=62 by omega]
    exact finish part16a62s

theorem row16a61n2 : Block 16 61 2 :=
  @merge 16 61 1 1 row16a61n1 row16a62n1

theorem part16a63s000 : Part 16 63 [false,false,false] :=
  @free_part 63 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a63s000)

theorem part16a63s100 : Part 16 63 [true,false,false] :=
  @free_part 63 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a63s100)

theorem part16a63s00 : Part 16 63 [false,false] :=
  @combine 16 63 [false,false] (by decide) part16a63s000 part16a63s100

theorem part16a63s010 : Part 16 63 [false,true,false] :=
  @free_part 63 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a63s010)

theorem part16a63s110 : Part 16 63 [true,true,false] :=
  @free_part 63 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a63s110)

theorem part16a63s10 : Part 16 63 [true,false] :=
  @combine 16 63 [true,false] (by decide) part16a63s010 part16a63s110

theorem part16a63s0 : Part 16 63 [false] :=
  @combine 16 63 [false] (by decide) part16a63s00 part16a63s10

theorem part16a63s001 : Part 16 63 [false,false,true] :=
  @free_part 63 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a63s001)

theorem part16a63s101 : Part 16 63 [true,false,true] :=
  @free_part 63 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a63s101)

theorem part16a63s01 : Part 16 63 [false,true] :=
  @combine 16 63 [false,true] (by decide) part16a63s001 part16a63s101

theorem part16a63s011 : Part 16 63 [false,true,true] :=
  @free_part 63 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a63s011)

theorem part16a63s111 : Part 16 63 [true,true,true] :=
  @free_part 63 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a63s111)

theorem part16a63s11 : Part 16 63 [true,true] :=
  @combine 16 63 [true,true] (by decide) part16a63s011 part16a63s111

theorem part16a63s1 : Part 16 63 [true] :=
  @combine 16 63 [true] (by decide) part16a63s01 part16a63s11

theorem part16a63s : Part 16 63 [] :=
  @combine 16 63 [] (by decide) part16a63s0 part16a63s1

theorem row16a63n1 : Block 16 63 1 :=
  by
    intro i hl hu
    rw [show i=63 by omega]
    exact finish part16a63s

theorem part16a64s000 : Part 16 64 [false,false,false] :=
  @free_part 64 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a64s000)

theorem part16a64s100 : Part 16 64 [true,false,false] :=
  @free_part 64 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a64s100)

theorem part16a64s00 : Part 16 64 [false,false] :=
  @combine 16 64 [false,false] (by decide) part16a64s000 part16a64s100

theorem part16a64s010 : Part 16 64 [false,true,false] :=
  @free_part 64 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a64s010)

theorem part16a64s110 : Part 16 64 [true,true,false] :=
  @free_part 64 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a64s110)

theorem part16a64s10 : Part 16 64 [true,false] :=
  @combine 16 64 [true,false] (by decide) part16a64s010 part16a64s110

theorem part16a64s0 : Part 16 64 [false] :=
  @combine 16 64 [false] (by decide) part16a64s00 part16a64s10

theorem part16a64s001 : Part 16 64 [false,false,true] :=
  @free_part 64 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a64s001)

theorem part16a64s101 : Part 16 64 [true,false,true] :=
  @free_part 64 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a64s101)

theorem part16a64s01 : Part 16 64 [false,true] :=
  @combine 16 64 [false,true] (by decide) part16a64s001 part16a64s101

theorem part16a64s011 : Part 16 64 [false,true,true] :=
  @free_part 64 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a64s011)

theorem part16a64s111 : Part 16 64 [true,true,true] :=
  @free_part 64 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a64s111)

theorem part16a64s11 : Part 16 64 [true,true] :=
  @combine 16 64 [true,true] (by decide) part16a64s011 part16a64s111

theorem part16a64s1 : Part 16 64 [true] :=
  @combine 16 64 [true] (by decide) part16a64s01 part16a64s11

theorem part16a64s : Part 16 64 [] :=
  @combine 16 64 [] (by decide) part16a64s0 part16a64s1

theorem row16a64n1 : Block 16 64 1 :=
  by
    intro i hl hu
    rw [show i=64 by omega]
    exact finish part16a64s

theorem row16a63n2 : Block 16 63 2 :=
  @merge 16 63 1 1 row16a63n1 row16a64n1

theorem row16a61n4 : Block 16 61 4 :=
  @merge 16 61 2 2 row16a61n2 row16a63n2

theorem part16a65s000 : Part 16 65 [false,false,false] :=
  @free_part 65 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a65s000)

theorem part16a65s100 : Part 16 65 [true,false,false] :=
  @free_part 65 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a65s100)

theorem part16a65s00 : Part 16 65 [false,false] :=
  @combine 16 65 [false,false] (by decide) part16a65s000 part16a65s100

theorem part16a65s010 : Part 16 65 [false,true,false] :=
  @free_part 65 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a65s010)

theorem part16a65s110 : Part 16 65 [true,true,false] :=
  @free_part 65 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a65s110)

theorem part16a65s10 : Part 16 65 [true,false] :=
  @combine 16 65 [true,false] (by decide) part16a65s010 part16a65s110

theorem part16a65s0 : Part 16 65 [false] :=
  @combine 16 65 [false] (by decide) part16a65s00 part16a65s10

theorem part16a65s001 : Part 16 65 [false,false,true] :=
  @free_part 65 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a65s001)

theorem part16a65s101 : Part 16 65 [true,false,true] :=
  @free_part 65 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a65s101)

theorem part16a65s01 : Part 16 65 [false,true] :=
  @combine 16 65 [false,true] (by decide) part16a65s001 part16a65s101

theorem part16a65s011 : Part 16 65 [false,true,true] :=
  @free_part 65 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a65s011)

theorem part16a65s111 : Part 16 65 [true,true,true] :=
  @free_part 65 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a65s111)

theorem part16a65s11 : Part 16 65 [true,true] :=
  @combine 16 65 [true,true] (by decide) part16a65s011 part16a65s111

theorem part16a65s1 : Part 16 65 [true] :=
  @combine 16 65 [true] (by decide) part16a65s01 part16a65s11

theorem part16a65s : Part 16 65 [] :=
  @combine 16 65 [] (by decide) part16a65s0 part16a65s1

theorem row16a65n1 : Block 16 65 1 :=
  by
    intro i hl hu
    rw [show i=65 by omega]
    exact finish part16a65s

theorem part16a66s000 : Part 16 66 [false,false,false] :=
  @free_part 66 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a66s000)

theorem part16a66s100 : Part 16 66 [true,false,false] :=
  @free_part 66 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a66s100)

theorem part16a66s00 : Part 16 66 [false,false] :=
  @combine 16 66 [false,false] (by decide) part16a66s000 part16a66s100

theorem part16a66s010 : Part 16 66 [false,true,false] :=
  @free_part 66 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a66s010)

theorem part16a66s110 : Part 16 66 [true,true,false] :=
  @free_part 66 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a66s110)

theorem part16a66s10 : Part 16 66 [true,false] :=
  @combine 16 66 [true,false] (by decide) part16a66s010 part16a66s110

theorem part16a66s0 : Part 16 66 [false] :=
  @combine 16 66 [false] (by decide) part16a66s00 part16a66s10

theorem part16a66s001 : Part 16 66 [false,false,true] :=
  @free_part 66 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a66s001)

theorem part16a66s101 : Part 16 66 [true,false,true] :=
  @free_part 66 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a66s101)

theorem part16a66s01 : Part 16 66 [false,true] :=
  @combine 16 66 [false,true] (by decide) part16a66s001 part16a66s101

theorem part16a66s011 : Part 16 66 [false,true,true] :=
  @free_part 66 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a66s011)

theorem part16a66s111 : Part 16 66 [true,true,true] :=
  @free_part 66 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a66s111)

theorem part16a66s11 : Part 16 66 [true,true] :=
  @combine 16 66 [true,true] (by decide) part16a66s011 part16a66s111

theorem part16a66s1 : Part 16 66 [true] :=
  @combine 16 66 [true] (by decide) part16a66s01 part16a66s11

theorem part16a66s : Part 16 66 [] :=
  @combine 16 66 [] (by decide) part16a66s0 part16a66s1

theorem row16a66n1 : Block 16 66 1 :=
  by
    intro i hl hu
    rw [show i=66 by omega]
    exact finish part16a66s

theorem row16a65n2 : Block 16 65 2 :=
  @merge 16 65 1 1 row16a65n1 row16a66n1

theorem part16a67s000 : Part 16 67 [false,false,false] :=
  @free_part 67 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a67s000)

theorem part16a67s100 : Part 16 67 [true,false,false] :=
  @free_part 67 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a67s100)

theorem part16a67s00 : Part 16 67 [false,false] :=
  @combine 16 67 [false,false] (by decide) part16a67s000 part16a67s100

theorem part16a67s010 : Part 16 67 [false,true,false] :=
  @free_part 67 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a67s010)

theorem part16a67s110 : Part 16 67 [true,true,false] :=
  @free_part 67 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a67s110)

theorem part16a67s10 : Part 16 67 [true,false] :=
  @combine 16 67 [true,false] (by decide) part16a67s010 part16a67s110

theorem part16a67s0 : Part 16 67 [false] :=
  @combine 16 67 [false] (by decide) part16a67s00 part16a67s10

theorem part16a67s001 : Part 16 67 [false,false,true] :=
  @free_part 67 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a67s001)

theorem part16a67s101 : Part 16 67 [true,false,true] :=
  @free_part 67 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a67s101)

theorem part16a67s01 : Part 16 67 [false,true] :=
  @combine 16 67 [false,true] (by decide) part16a67s001 part16a67s101

theorem part16a67s011 : Part 16 67 [false,true,true] :=
  @free_part 67 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a67s011)

theorem part16a67s111 : Part 16 67 [true,true,true] :=
  @free_part 67 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a67s111)

theorem part16a67s11 : Part 16 67 [true,true] :=
  @combine 16 67 [true,true] (by decide) part16a67s011 part16a67s111

theorem part16a67s1 : Part 16 67 [true] :=
  @combine 16 67 [true] (by decide) part16a67s01 part16a67s11

theorem part16a67s : Part 16 67 [] :=
  @combine 16 67 [] (by decide) part16a67s0 part16a67s1

theorem row16a67n1 : Block 16 67 1 :=
  by
    intro i hl hu
    rw [show i=67 by omega]
    exact finish part16a67s

theorem part16a68s000 : Part 16 68 [false,false,false] :=
  @free_part 68 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a68s000)

theorem part16a68s100 : Part 16 68 [true,false,false] :=
  @free_part 68 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a68s100)

theorem part16a68s00 : Part 16 68 [false,false] :=
  @combine 16 68 [false,false] (by decide) part16a68s000 part16a68s100

theorem part16a68s010 : Part 16 68 [false,true,false] :=
  @free_part 68 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a68s010)

theorem part16a68s110 : Part 16 68 [true,true,false] :=
  @free_part 68 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a68s110)

theorem part16a68s10 : Part 16 68 [true,false] :=
  @combine 16 68 [true,false] (by decide) part16a68s010 part16a68s110

theorem part16a68s0 : Part 16 68 [false] :=
  @combine 16 68 [false] (by decide) part16a68s00 part16a68s10

theorem part16a68s001 : Part 16 68 [false,false,true] :=
  @free_part 68 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a68s001)

theorem part16a68s101 : Part 16 68 [true,false,true] :=
  @free_part 68 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a68s101)

theorem part16a68s01 : Part 16 68 [false,true] :=
  @combine 16 68 [false,true] (by decide) part16a68s001 part16a68s101

theorem part16a68s011 : Part 16 68 [false,true,true] :=
  @free_part 68 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a68s011)

theorem part16a68s111 : Part 16 68 [true,true,true] :=
  @free_part 68 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a68s111)

theorem part16a68s11 : Part 16 68 [true,true] :=
  @combine 16 68 [true,true] (by decide) part16a68s011 part16a68s111

theorem part16a68s1 : Part 16 68 [true] :=
  @combine 16 68 [true] (by decide) part16a68s01 part16a68s11

theorem part16a68s : Part 16 68 [] :=
  @combine 16 68 [] (by decide) part16a68s0 part16a68s1

theorem row16a68n1 : Block 16 68 1 :=
  by
    intro i hl hu
    rw [show i=68 by omega]
    exact finish part16a68s

theorem part16a69s000 : Part 16 69 [false,false,false] :=
  @free_part 69 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a69s000)

theorem part16a69s100 : Part 16 69 [true,false,false] :=
  @free_part 69 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a69s100)

theorem part16a69s00 : Part 16 69 [false,false] :=
  @combine 16 69 [false,false] (by decide) part16a69s000 part16a69s100

theorem part16a69s010 : Part 16 69 [false,true,false] :=
  @free_part 69 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a69s010)

theorem part16a69s110 : Part 16 69 [true,true,false] :=
  @free_part 69 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a69s110)

theorem part16a69s10 : Part 16 69 [true,false] :=
  @combine 16 69 [true,false] (by decide) part16a69s010 part16a69s110

theorem part16a69s0 : Part 16 69 [false] :=
  @combine 16 69 [false] (by decide) part16a69s00 part16a69s10

theorem part16a69s001 : Part 16 69 [false,false,true] :=
  @free_part 69 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a69s001)

theorem part16a69s101 : Part 16 69 [true,false,true] :=
  @free_part 69 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a69s101)

theorem part16a69s01 : Part 16 69 [false,true] :=
  @combine 16 69 [false,true] (by decide) part16a69s001 part16a69s101

theorem part16a69s011 : Part 16 69 [false,true,true] :=
  @free_part 69 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a69s011)

theorem part16a69s111 : Part 16 69 [true,true,true] :=
  @free_part 69 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a69s111)

theorem part16a69s11 : Part 16 69 [true,true] :=
  @combine 16 69 [true,true] (by decide) part16a69s011 part16a69s111

theorem part16a69s1 : Part 16 69 [true] :=
  @combine 16 69 [true] (by decide) part16a69s01 part16a69s11

theorem part16a69s : Part 16 69 [] :=
  @combine 16 69 [] (by decide) part16a69s0 part16a69s1

theorem row16a69n1 : Block 16 69 1 :=
  by
    intro i hl hu
    rw [show i=69 by omega]
    exact finish part16a69s

theorem row16a68n2 : Block 16 68 2 :=
  @merge 16 68 1 1 row16a68n1 row16a69n1

theorem row16a67n3 : Block 16 67 3 :=
  @merge 16 67 1 2 row16a67n1 row16a68n2

theorem row16a65n5 : Block 16 65 5 :=
  @merge 16 65 2 3 row16a65n2 row16a67n3

theorem row16a61n9 : Block 16 61 9 :=
  @merge 16 61 4 5 row16a61n4 row16a65n5

theorem part16a70s000 : Part 16 70 [false,false,false] :=
  @free_part 70 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a70s000)

theorem part16a70s100 : Part 16 70 [true,false,false] :=
  @free_part 70 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a70s100)

theorem part16a70s00 : Part 16 70 [false,false] :=
  @combine 16 70 [false,false] (by decide) part16a70s000 part16a70s100

theorem part16a70s010 : Part 16 70 [false,true,false] :=
  @free_part 70 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a70s010)

theorem part16a70s110 : Part 16 70 [true,true,false] :=
  @free_part 70 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a70s110)

theorem part16a70s10 : Part 16 70 [true,false] :=
  @combine 16 70 [true,false] (by decide) part16a70s010 part16a70s110

theorem part16a70s0 : Part 16 70 [false] :=
  @combine 16 70 [false] (by decide) part16a70s00 part16a70s10

theorem part16a70s001 : Part 16 70 [false,false,true] :=
  @free_part 70 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a70s001)

theorem part16a70s101 : Part 16 70 [true,false,true] :=
  @free_part 70 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a70s101)

theorem part16a70s01 : Part 16 70 [false,true] :=
  @combine 16 70 [false,true] (by decide) part16a70s001 part16a70s101

theorem part16a70s011 : Part 16 70 [false,true,true] :=
  @free_part 70 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a70s011)

theorem part16a70s111 : Part 16 70 [true,true,true] :=
  @free_part 70 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a70s111)

theorem part16a70s11 : Part 16 70 [true,true] :=
  @combine 16 70 [true,true] (by decide) part16a70s011 part16a70s111

theorem part16a70s1 : Part 16 70 [true] :=
  @combine 16 70 [true] (by decide) part16a70s01 part16a70s11

theorem part16a70s : Part 16 70 [] :=
  @combine 16 70 [] (by decide) part16a70s0 part16a70s1

theorem row16a70n1 : Block 16 70 1 :=
  by
    intro i hl hu
    rw [show i=70 by omega]
    exact finish part16a70s

theorem part16a71s000 : Part 16 71 [false,false,false] :=
  @free_part 71 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a71s000)

theorem part16a71s100 : Part 16 71 [true,false,false] :=
  @free_part 71 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a71s100)

theorem part16a71s00 : Part 16 71 [false,false] :=
  @combine 16 71 [false,false] (by decide) part16a71s000 part16a71s100

theorem part16a71s010 : Part 16 71 [false,true,false] :=
  @free_part 71 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a71s010)

theorem part16a71s110 : Part 16 71 [true,true,false] :=
  @free_part 71 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a71s110)

theorem part16a71s10 : Part 16 71 [true,false] :=
  @combine 16 71 [true,false] (by decide) part16a71s010 part16a71s110

theorem part16a71s0 : Part 16 71 [false] :=
  @combine 16 71 [false] (by decide) part16a71s00 part16a71s10

theorem part16a71s001 : Part 16 71 [false,false,true] :=
  @free_part 71 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a71s001)

theorem part16a71s101 : Part 16 71 [true,false,true] :=
  @free_part 71 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a71s101)

theorem part16a71s01 : Part 16 71 [false,true] :=
  @combine 16 71 [false,true] (by decide) part16a71s001 part16a71s101

theorem part16a71s011 : Part 16 71 [false,true,true] :=
  @free_part 71 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a71s011)

theorem part16a71s111 : Part 16 71 [true,true,true] :=
  @free_part 71 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a71s111)

theorem part16a71s11 : Part 16 71 [true,true] :=
  @combine 16 71 [true,true] (by decide) part16a71s011 part16a71s111

theorem part16a71s1 : Part 16 71 [true] :=
  @combine 16 71 [true] (by decide) part16a71s01 part16a71s11

theorem part16a71s : Part 16 71 [] :=
  @combine 16 71 [] (by decide) part16a71s0 part16a71s1

theorem row16a71n1 : Block 16 71 1 :=
  by
    intro i hl hu
    rw [show i=71 by omega]
    exact finish part16a71s

theorem row16a70n2 : Block 16 70 2 :=
  @merge 16 70 1 1 row16a70n1 row16a71n1

theorem part16a72s000 : Part 16 72 [false,false,false] :=
  @free_part 72 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a72s000)

theorem part16a72s100 : Part 16 72 [true,false,false] :=
  @free_part 72 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a72s100)

theorem part16a72s00 : Part 16 72 [false,false] :=
  @combine 16 72 [false,false] (by decide) part16a72s000 part16a72s100

theorem part16a72s010 : Part 16 72 [false,true,false] :=
  @free_part 72 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a72s010)

theorem part16a72s110 : Part 16 72 [true,true,false] :=
  @free_part 72 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a72s110)

theorem part16a72s10 : Part 16 72 [true,false] :=
  @combine 16 72 [true,false] (by decide) part16a72s010 part16a72s110

theorem part16a72s0 : Part 16 72 [false] :=
  @combine 16 72 [false] (by decide) part16a72s00 part16a72s10

theorem part16a72s001 : Part 16 72 [false,false,true] :=
  @free_part 72 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a72s001)

theorem part16a72s101 : Part 16 72 [true,false,true] :=
  @free_part 72 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a72s101)

theorem part16a72s01 : Part 16 72 [false,true] :=
  @combine 16 72 [false,true] (by decide) part16a72s001 part16a72s101

theorem part16a72s011 : Part 16 72 [false,true,true] :=
  @free_part 72 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a72s011)

theorem part16a72s111 : Part 16 72 [true,true,true] :=
  @free_part 72 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a72s111)

theorem part16a72s11 : Part 16 72 [true,true] :=
  @combine 16 72 [true,true] (by decide) part16a72s011 part16a72s111

theorem part16a72s1 : Part 16 72 [true] :=
  @combine 16 72 [true] (by decide) part16a72s01 part16a72s11

theorem part16a72s : Part 16 72 [] :=
  @combine 16 72 [] (by decide) part16a72s0 part16a72s1

theorem row16a72n1 : Block 16 72 1 :=
  by
    intro i hl hu
    rw [show i=72 by omega]
    exact finish part16a72s

theorem part16a73s000 : Part 16 73 [false,false,false] :=
  @free_part 73 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a73s000)

theorem part16a73s100 : Part 16 73 [true,false,false] :=
  @free_part 73 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a73s100)

theorem part16a73s00 : Part 16 73 [false,false] :=
  @combine 16 73 [false,false] (by decide) part16a73s000 part16a73s100

theorem part16a73s010 : Part 16 73 [false,true,false] :=
  @free_part 73 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a73s010)

theorem part16a73s110 : Part 16 73 [true,true,false] :=
  @free_part 73 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a73s110)

theorem part16a73s10 : Part 16 73 [true,false] :=
  @combine 16 73 [true,false] (by decide) part16a73s010 part16a73s110

theorem part16a73s0 : Part 16 73 [false] :=
  @combine 16 73 [false] (by decide) part16a73s00 part16a73s10

theorem part16a73s001 : Part 16 73 [false,false,true] :=
  @free_part 73 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a73s001)

theorem part16a73s101 : Part 16 73 [true,false,true] :=
  @free_part 73 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a73s101)

theorem part16a73s01 : Part 16 73 [false,true] :=
  @combine 16 73 [false,true] (by decide) part16a73s001 part16a73s101

theorem part16a73s011 : Part 16 73 [false,true,true] :=
  @free_part 73 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a73s011)

theorem part16a73s111 : Part 16 73 [true,true,true] :=
  @free_part 73 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a73s111)

theorem part16a73s11 : Part 16 73 [true,true] :=
  @combine 16 73 [true,true] (by decide) part16a73s011 part16a73s111

theorem part16a73s1 : Part 16 73 [true] :=
  @combine 16 73 [true] (by decide) part16a73s01 part16a73s11

theorem part16a73s : Part 16 73 [] :=
  @combine 16 73 [] (by decide) part16a73s0 part16a73s1

theorem row16a73n1 : Block 16 73 1 :=
  by
    intro i hl hu
    rw [show i=73 by omega]
    exact finish part16a73s

theorem row16a72n2 : Block 16 72 2 :=
  @merge 16 72 1 1 row16a72n1 row16a73n1

theorem row16a70n4 : Block 16 70 4 :=
  @merge 16 70 2 2 row16a70n2 row16a72n2

theorem part16a74s000 : Part 16 74 [false,false,false] :=
  @free_part 74 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a74s000)

theorem part16a74s100 : Part 16 74 [true,false,false] :=
  @free_part 74 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a74s100)

theorem part16a74s00 : Part 16 74 [false,false] :=
  @combine 16 74 [false,false] (by decide) part16a74s000 part16a74s100

theorem part16a74s010 : Part 16 74 [false,true,false] :=
  @free_part 74 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a74s010)

theorem part16a74s110 : Part 16 74 [true,true,false] :=
  @free_part 74 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a74s110)

theorem part16a74s10 : Part 16 74 [true,false] :=
  @combine 16 74 [true,false] (by decide) part16a74s010 part16a74s110

theorem part16a74s0 : Part 16 74 [false] :=
  @combine 16 74 [false] (by decide) part16a74s00 part16a74s10

theorem part16a74s001 : Part 16 74 [false,false,true] :=
  @free_part 74 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a74s001)

theorem part16a74s101 : Part 16 74 [true,false,true] :=
  @free_part 74 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a74s101)

theorem part16a74s01 : Part 16 74 [false,true] :=
  @combine 16 74 [false,true] (by decide) part16a74s001 part16a74s101

theorem part16a74s011 : Part 16 74 [false,true,true] :=
  @free_part 74 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a74s011)

theorem part16a74s111 : Part 16 74 [true,true,true] :=
  @free_part 74 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a74s111)

theorem part16a74s11 : Part 16 74 [true,true] :=
  @combine 16 74 [true,true] (by decide) part16a74s011 part16a74s111

theorem part16a74s1 : Part 16 74 [true] :=
  @combine 16 74 [true] (by decide) part16a74s01 part16a74s11

theorem part16a74s : Part 16 74 [] :=
  @combine 16 74 [] (by decide) part16a74s0 part16a74s1

theorem row16a74n1 : Block 16 74 1 :=
  by
    intro i hl hu
    rw [show i=74 by omega]
    exact finish part16a74s

theorem part16a75s000 : Part 16 75 [false,false,false] :=
  @free_part 75 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a75s000)

theorem part16a75s100 : Part 16 75 [true,false,false] :=
  @free_part 75 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a75s100)

theorem part16a75s00 : Part 16 75 [false,false] :=
  @combine 16 75 [false,false] (by decide) part16a75s000 part16a75s100

theorem part16a75s010 : Part 16 75 [false,true,false] :=
  @free_part 75 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a75s010)

theorem part16a75s110 : Part 16 75 [true,true,false] :=
  @free_part 75 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a75s110)

theorem part16a75s10 : Part 16 75 [true,false] :=
  @combine 16 75 [true,false] (by decide) part16a75s010 part16a75s110

theorem part16a75s0 : Part 16 75 [false] :=
  @combine 16 75 [false] (by decide) part16a75s00 part16a75s10

theorem part16a75s001 : Part 16 75 [false,false,true] :=
  @free_part 75 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a75s001)

theorem part16a75s101 : Part 16 75 [true,false,true] :=
  @free_part 75 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a75s101)

theorem part16a75s01 : Part 16 75 [false,true] :=
  @combine 16 75 [false,true] (by decide) part16a75s001 part16a75s101

theorem part16a75s011 : Part 16 75 [false,true,true] :=
  @free_part 75 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a75s011)

theorem part16a75s111 : Part 16 75 [true,true,true] :=
  @free_part 75 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a75s111)

theorem part16a75s11 : Part 16 75 [true,true] :=
  @combine 16 75 [true,true] (by decide) part16a75s011 part16a75s111

theorem part16a75s1 : Part 16 75 [true] :=
  @combine 16 75 [true] (by decide) part16a75s01 part16a75s11

theorem part16a75s : Part 16 75 [] :=
  @combine 16 75 [] (by decide) part16a75s0 part16a75s1

theorem row16a75n1 : Block 16 75 1 :=
  by
    intro i hl hu
    rw [show i=75 by omega]
    exact finish part16a75s

theorem row16a74n2 : Block 16 74 2 :=
  @merge 16 74 1 1 row16a74n1 row16a75n1

theorem part16a76s000 : Part 16 76 [false,false,false] :=
  @free_part 76 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a76s000)

theorem part16a76s100 : Part 16 76 [true,false,false] :=
  @free_part 76 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a76s100)

theorem part16a76s00 : Part 16 76 [false,false] :=
  @combine 16 76 [false,false] (by decide) part16a76s000 part16a76s100

theorem part16a76s010 : Part 16 76 [false,true,false] :=
  @free_part 76 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a76s010)

theorem part16a76s110 : Part 16 76 [true,true,false] :=
  @free_part 76 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a76s110)

theorem part16a76s10 : Part 16 76 [true,false] :=
  @combine 16 76 [true,false] (by decide) part16a76s010 part16a76s110

theorem part16a76s0 : Part 16 76 [false] :=
  @combine 16 76 [false] (by decide) part16a76s00 part16a76s10

theorem part16a76s001 : Part 16 76 [false,false,true] :=
  @free_part 76 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a76s001)

theorem part16a76s101 : Part 16 76 [true,false,true] :=
  @free_part 76 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a76s101)

theorem part16a76s01 : Part 16 76 [false,true] :=
  @combine 16 76 [false,true] (by decide) part16a76s001 part16a76s101

theorem part16a76s011 : Part 16 76 [false,true,true] :=
  @free_part 76 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a76s011)

theorem part16a76s111 : Part 16 76 [true,true,true] :=
  @free_part 76 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a76s111)

theorem part16a76s11 : Part 16 76 [true,true] :=
  @combine 16 76 [true,true] (by decide) part16a76s011 part16a76s111

theorem part16a76s1 : Part 16 76 [true] :=
  @combine 16 76 [true] (by decide) part16a76s01 part16a76s11

theorem part16a76s : Part 16 76 [] :=
  @combine 16 76 [] (by decide) part16a76s0 part16a76s1

theorem row16a76n1 : Block 16 76 1 :=
  by
    intro i hl hu
    rw [show i=76 by omega]
    exact finish part16a76s

theorem part16a77s000 : Part 16 77 [false,false,false] :=
  @free_part 77 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a77s000)

theorem part16a77s100 : Part 16 77 [true,false,false] :=
  @free_part 77 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a77s100)

theorem part16a77s00 : Part 16 77 [false,false] :=
  @combine 16 77 [false,false] (by decide) part16a77s000 part16a77s100

theorem part16a77s010 : Part 16 77 [false,true,false] :=
  @free_part 77 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a77s010)

theorem part16a77s110 : Part 16 77 [true,true,false] :=
  @free_part 77 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a77s110)

theorem part16a77s10 : Part 16 77 [true,false] :=
  @combine 16 77 [true,false] (by decide) part16a77s010 part16a77s110

theorem part16a77s0 : Part 16 77 [false] :=
  @combine 16 77 [false] (by decide) part16a77s00 part16a77s10

theorem part16a77s001 : Part 16 77 [false,false,true] :=
  @free_part 77 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a77s001)

theorem part16a77s101 : Part 16 77 [true,false,true] :=
  @free_part 77 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a77s101)

theorem part16a77s01 : Part 16 77 [false,true] :=
  @combine 16 77 [false,true] (by decide) part16a77s001 part16a77s101

theorem part16a77s011 : Part 16 77 [false,true,true] :=
  @free_part 77 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a77s011)

theorem part16a77s111 : Part 16 77 [true,true,true] :=
  @free_part 77 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a77s111)

theorem part16a77s11 : Part 16 77 [true,true] :=
  @combine 16 77 [true,true] (by decide) part16a77s011 part16a77s111

theorem part16a77s1 : Part 16 77 [true] :=
  @combine 16 77 [true] (by decide) part16a77s01 part16a77s11

theorem part16a77s : Part 16 77 [] :=
  @combine 16 77 [] (by decide) part16a77s0 part16a77s1

theorem row16a77n1 : Block 16 77 1 :=
  by
    intro i hl hu
    rw [show i=77 by omega]
    exact finish part16a77s

theorem part16a78s000 : Part 16 78 [false,false,false] :=
  @free_part 78 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a78s000)

theorem part16a78s100 : Part 16 78 [true,false,false] :=
  @free_part 78 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a78s100)

theorem part16a78s00 : Part 16 78 [false,false] :=
  @combine 16 78 [false,false] (by decide) part16a78s000 part16a78s100

theorem part16a78s010 : Part 16 78 [false,true,false] :=
  @free_part 78 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a78s010)

theorem part16a78s110 : Part 16 78 [true,true,false] :=
  @free_part 78 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a78s110)

theorem part16a78s10 : Part 16 78 [true,false] :=
  @combine 16 78 [true,false] (by decide) part16a78s010 part16a78s110

theorem part16a78s0 : Part 16 78 [false] :=
  @combine 16 78 [false] (by decide) part16a78s00 part16a78s10

theorem part16a78s001 : Part 16 78 [false,false,true] :=
  @free_part 78 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a78s001)

theorem part16a78s101 : Part 16 78 [true,false,true] :=
  @free_part 78 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a78s101)

theorem part16a78s01 : Part 16 78 [false,true] :=
  @combine 16 78 [false,true] (by decide) part16a78s001 part16a78s101

theorem part16a78s011 : Part 16 78 [false,true,true] :=
  @free_part 78 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a78s011)

theorem part16a78s111 : Part 16 78 [true,true,true] :=
  @free_part 78 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a78s111)

theorem part16a78s11 : Part 16 78 [true,true] :=
  @combine 16 78 [true,true] (by decide) part16a78s011 part16a78s111

theorem part16a78s1 : Part 16 78 [true] :=
  @combine 16 78 [true] (by decide) part16a78s01 part16a78s11

theorem part16a78s : Part 16 78 [] :=
  @combine 16 78 [] (by decide) part16a78s0 part16a78s1

theorem row16a78n1 : Block 16 78 1 :=
  by
    intro i hl hu
    rw [show i=78 by omega]
    exact finish part16a78s

theorem row16a77n2 : Block 16 77 2 :=
  @merge 16 77 1 1 row16a77n1 row16a78n1

theorem row16a76n3 : Block 16 76 3 :=
  @merge 16 76 1 2 row16a76n1 row16a77n2

theorem row16a74n5 : Block 16 74 5 :=
  @merge 16 74 2 3 row16a74n2 row16a76n3

theorem row16a70n9 : Block 16 70 9 :=
  @merge 16 70 4 5 row16a70n4 row16a74n5

theorem part16a79s000 : Part 16 79 [false,false,false] :=
  @free_part 79 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a79s000)

theorem part16a79s100 : Part 16 79 [true,false,false] :=
  @free_part 79 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a79s100)

theorem part16a79s00 : Part 16 79 [false,false] :=
  @combine 16 79 [false,false] (by decide) part16a79s000 part16a79s100

theorem part16a79s010 : Part 16 79 [false,true,false] :=
  @free_part 79 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a79s010)

theorem part16a79s110 : Part 16 79 [true,true,false] :=
  @free_part 79 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a79s110)

theorem part16a79s10 : Part 16 79 [true,false] :=
  @combine 16 79 [true,false] (by decide) part16a79s010 part16a79s110

theorem part16a79s0 : Part 16 79 [false] :=
  @combine 16 79 [false] (by decide) part16a79s00 part16a79s10

theorem part16a79s001 : Part 16 79 [false,false,true] :=
  @free_part 79 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a79s001)

theorem part16a79s101 : Part 16 79 [true,false,true] :=
  @free_part 79 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a79s101)

theorem part16a79s01 : Part 16 79 [false,true] :=
  @combine 16 79 [false,true] (by decide) part16a79s001 part16a79s101

theorem part16a79s011 : Part 16 79 [false,true,true] :=
  @free_part 79 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a79s011)

theorem part16a79s111 : Part 16 79 [true,true,true] :=
  @free_part 79 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a79s111)

theorem part16a79s11 : Part 16 79 [true,true] :=
  @combine 16 79 [true,true] (by decide) part16a79s011 part16a79s111

theorem part16a79s1 : Part 16 79 [true] :=
  @combine 16 79 [true] (by decide) part16a79s01 part16a79s11

theorem part16a79s : Part 16 79 [] :=
  @combine 16 79 [] (by decide) part16a79s0 part16a79s1

theorem row16a79n1 : Block 16 79 1 :=
  by
    intro i hl hu
    rw [show i=79 by omega]
    exact finish part16a79s

theorem part16a80s000 : Part 16 80 [false,false,false] :=
  @free_part 80 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a80s000)

theorem part16a80s100 : Part 16 80 [true,false,false] :=
  @free_part 80 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a80s100)

theorem part16a80s00 : Part 16 80 [false,false] :=
  @combine 16 80 [false,false] (by decide) part16a80s000 part16a80s100

theorem part16a80s010 : Part 16 80 [false,true,false] :=
  @free_part 80 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a80s010)

theorem part16a80s110 : Part 16 80 [true,true,false] :=
  @free_part 80 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a80s110)

theorem part16a80s10 : Part 16 80 [true,false] :=
  @combine 16 80 [true,false] (by decide) part16a80s010 part16a80s110

theorem part16a80s0 : Part 16 80 [false] :=
  @combine 16 80 [false] (by decide) part16a80s00 part16a80s10

theorem part16a80s001 : Part 16 80 [false,false,true] :=
  @free_part 80 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a80s001)

theorem part16a80s101 : Part 16 80 [true,false,true] :=
  @free_part 80 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a80s101)

theorem part16a80s01 : Part 16 80 [false,true] :=
  @combine 16 80 [false,true] (by decide) part16a80s001 part16a80s101

theorem part16a80s011 : Part 16 80 [false,true,true] :=
  @free_part 80 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a80s011)

theorem part16a80s111 : Part 16 80 [true,true,true] :=
  @free_part 80 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a80s111)

theorem part16a80s11 : Part 16 80 [true,true] :=
  @combine 16 80 [true,true] (by decide) part16a80s011 part16a80s111

theorem part16a80s1 : Part 16 80 [true] :=
  @combine 16 80 [true] (by decide) part16a80s01 part16a80s11

theorem part16a80s : Part 16 80 [] :=
  @combine 16 80 [] (by decide) part16a80s0 part16a80s1

theorem row16a80n1 : Block 16 80 1 :=
  by
    intro i hl hu
    rw [show i=80 by omega]
    exact finish part16a80s

theorem row16a79n2 : Block 16 79 2 :=
  @merge 16 79 1 1 row16a79n1 row16a80n1

theorem part16a81s000 : Part 16 81 [false,false,false] :=
  @free_part 81 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a81s000)

theorem part16a81s100 : Part 16 81 [true,false,false] :=
  @free_part 81 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a81s100)

theorem part16a81s00 : Part 16 81 [false,false] :=
  @combine 16 81 [false,false] (by decide) part16a81s000 part16a81s100

theorem part16a81s010 : Part 16 81 [false,true,false] :=
  @free_part 81 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a81s010)

theorem part16a81s110 : Part 16 81 [true,true,false] :=
  @free_part 81 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a81s110)

theorem part16a81s10 : Part 16 81 [true,false] :=
  @combine 16 81 [true,false] (by decide) part16a81s010 part16a81s110

theorem part16a81s0 : Part 16 81 [false] :=
  @combine 16 81 [false] (by decide) part16a81s00 part16a81s10

theorem part16a81s001 : Part 16 81 [false,false,true] :=
  @free_part 81 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a81s001)

theorem part16a81s101 : Part 16 81 [true,false,true] :=
  @free_part 81 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a81s101)

theorem part16a81s01 : Part 16 81 [false,true] :=
  @combine 16 81 [false,true] (by decide) part16a81s001 part16a81s101

theorem part16a81s011 : Part 16 81 [false,true,true] :=
  @free_part 81 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a81s011)

theorem part16a81s111 : Part 16 81 [true,true,true] :=
  @free_part 81 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a81s111)

theorem part16a81s11 : Part 16 81 [true,true] :=
  @combine 16 81 [true,true] (by decide) part16a81s011 part16a81s111

theorem part16a81s1 : Part 16 81 [true] :=
  @combine 16 81 [true] (by decide) part16a81s01 part16a81s11

theorem part16a81s : Part 16 81 [] :=
  @combine 16 81 [] (by decide) part16a81s0 part16a81s1

theorem row16a81n1 : Block 16 81 1 :=
  by
    intro i hl hu
    rw [show i=81 by omega]
    exact finish part16a81s

theorem part16a82s000 : Part 16 82 [false,false,false] :=
  @free_part 82 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a82s000)

theorem part16a82s100 : Part 16 82 [true,false,false] :=
  @free_part 82 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a82s100)

theorem part16a82s00 : Part 16 82 [false,false] :=
  @combine 16 82 [false,false] (by decide) part16a82s000 part16a82s100

theorem part16a82s010 : Part 16 82 [false,true,false] :=
  @free_part 82 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a82s010)

theorem part16a82s110 : Part 16 82 [true,true,false] :=
  @free_part 82 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a82s110)

theorem part16a82s10 : Part 16 82 [true,false] :=
  @combine 16 82 [true,false] (by decide) part16a82s010 part16a82s110

theorem part16a82s0 : Part 16 82 [false] :=
  @combine 16 82 [false] (by decide) part16a82s00 part16a82s10

theorem part16a82s001 : Part 16 82 [false,false,true] :=
  @free_part 82 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a82s001)

theorem part16a82s101 : Part 16 82 [true,false,true] :=
  @free_part 82 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a82s101)

theorem part16a82s01 : Part 16 82 [false,true] :=
  @combine 16 82 [false,true] (by decide) part16a82s001 part16a82s101

theorem part16a82s011 : Part 16 82 [false,true,true] :=
  @free_part 82 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a82s011)

theorem part16a82s111 : Part 16 82 [true,true,true] :=
  @free_part 82 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a82s111)

theorem part16a82s11 : Part 16 82 [true,true] :=
  @combine 16 82 [true,true] (by decide) part16a82s011 part16a82s111

theorem part16a82s1 : Part 16 82 [true] :=
  @combine 16 82 [true] (by decide) part16a82s01 part16a82s11

theorem part16a82s : Part 16 82 [] :=
  @combine 16 82 [] (by decide) part16a82s0 part16a82s1

theorem row16a82n1 : Block 16 82 1 :=
  by
    intro i hl hu
    rw [show i=82 by omega]
    exact finish part16a82s

theorem row16a81n2 : Block 16 81 2 :=
  @merge 16 81 1 1 row16a81n1 row16a82n1

theorem row16a79n4 : Block 16 79 4 :=
  @merge 16 79 2 2 row16a79n2 row16a81n2

theorem part16a83s000 : Part 16 83 [false,false,false] :=
  @free_part 83 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a83s000)

theorem part16a83s100 : Part 16 83 [true,false,false] :=
  @free_part 83 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a83s100)

theorem part16a83s00 : Part 16 83 [false,false] :=
  @combine 16 83 [false,false] (by decide) part16a83s000 part16a83s100

theorem part16a83s010 : Part 16 83 [false,true,false] :=
  @free_part 83 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a83s010)

theorem part16a83s110 : Part 16 83 [true,true,false] :=
  @free_part 83 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a83s110)

theorem part16a83s10 : Part 16 83 [true,false] :=
  @combine 16 83 [true,false] (by decide) part16a83s010 part16a83s110

theorem part16a83s0 : Part 16 83 [false] :=
  @combine 16 83 [false] (by decide) part16a83s00 part16a83s10

theorem part16a83s001 : Part 16 83 [false,false,true] :=
  @free_part 83 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a83s001)

theorem part16a83s101 : Part 16 83 [true,false,true] :=
  @free_part 83 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a83s101)

theorem part16a83s01 : Part 16 83 [false,true] :=
  @combine 16 83 [false,true] (by decide) part16a83s001 part16a83s101

theorem part16a83s011 : Part 16 83 [false,true,true] :=
  @free_part 83 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a83s011)

theorem part16a83s111 : Part 16 83 [true,true,true] :=
  @free_part 83 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a83s111)

theorem part16a83s11 : Part 16 83 [true,true] :=
  @combine 16 83 [true,true] (by decide) part16a83s011 part16a83s111

theorem part16a83s1 : Part 16 83 [true] :=
  @combine 16 83 [true] (by decide) part16a83s01 part16a83s11

theorem part16a83s : Part 16 83 [] :=
  @combine 16 83 [] (by decide) part16a83s0 part16a83s1

theorem row16a83n1 : Block 16 83 1 :=
  by
    intro i hl hu
    rw [show i=83 by omega]
    exact finish part16a83s

theorem part16a84s000 : Part 16 84 [false,false,false] :=
  @free_part 84 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a84s000)

theorem part16a84s100 : Part 16 84 [true,false,false] :=
  @free_part 84 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a84s100)

theorem part16a84s00 : Part 16 84 [false,false] :=
  @combine 16 84 [false,false] (by decide) part16a84s000 part16a84s100

theorem part16a84s010 : Part 16 84 [false,true,false] :=
  @free_part 84 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a84s010)

theorem part16a84s110 : Part 16 84 [true,true,false] :=
  @free_part 84 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a84s110)

theorem part16a84s10 : Part 16 84 [true,false] :=
  @combine 16 84 [true,false] (by decide) part16a84s010 part16a84s110

theorem part16a84s0 : Part 16 84 [false] :=
  @combine 16 84 [false] (by decide) part16a84s00 part16a84s10

theorem part16a84s001 : Part 16 84 [false,false,true] :=
  @free_part 84 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a84s001)

theorem part16a84s101 : Part 16 84 [true,false,true] :=
  @free_part 84 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a84s101)

theorem part16a84s01 : Part 16 84 [false,true] :=
  @combine 16 84 [false,true] (by decide) part16a84s001 part16a84s101

theorem part16a84s011 : Part 16 84 [false,true,true] :=
  @free_part 84 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a84s011)

theorem part16a84s111 : Part 16 84 [true,true,true] :=
  @free_part 84 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a84s111)

theorem part16a84s11 : Part 16 84 [true,true] :=
  @combine 16 84 [true,true] (by decide) part16a84s011 part16a84s111

theorem part16a84s1 : Part 16 84 [true] :=
  @combine 16 84 [true] (by decide) part16a84s01 part16a84s11

theorem part16a84s : Part 16 84 [] :=
  @combine 16 84 [] (by decide) part16a84s0 part16a84s1

theorem row16a84n1 : Block 16 84 1 :=
  by
    intro i hl hu
    rw [show i=84 by omega]
    exact finish part16a84s

theorem row16a83n2 : Block 16 83 2 :=
  @merge 16 83 1 1 row16a83n1 row16a84n1

theorem part16a85s000 : Part 16 85 [false,false,false] :=
  @free_part 85 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a85s000)

theorem part16a85s100 : Part 16 85 [true,false,false] :=
  @free_part 85 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a85s100)

theorem part16a85s00 : Part 16 85 [false,false] :=
  @combine 16 85 [false,false] (by decide) part16a85s000 part16a85s100

theorem part16a85s010 : Part 16 85 [false,true,false] :=
  @free_part 85 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a85s010)

theorem part16a85s110 : Part 16 85 [true,true,false] :=
  @free_part 85 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a85s110)

theorem part16a85s10 : Part 16 85 [true,false] :=
  @combine 16 85 [true,false] (by decide) part16a85s010 part16a85s110

theorem part16a85s0 : Part 16 85 [false] :=
  @combine 16 85 [false] (by decide) part16a85s00 part16a85s10

theorem part16a85s001 : Part 16 85 [false,false,true] :=
  @free_part 85 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a85s001)

theorem part16a85s101 : Part 16 85 [true,false,true] :=
  @free_part 85 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a85s101)

theorem part16a85s01 : Part 16 85 [false,true] :=
  @combine 16 85 [false,true] (by decide) part16a85s001 part16a85s101

theorem part16a85s011 : Part 16 85 [false,true,true] :=
  @free_part 85 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a85s011)

theorem part16a85s111 : Part 16 85 [true,true,true] :=
  @free_part 85 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a85s111)

theorem part16a85s11 : Part 16 85 [true,true] :=
  @combine 16 85 [true,true] (by decide) part16a85s011 part16a85s111

theorem part16a85s1 : Part 16 85 [true] :=
  @combine 16 85 [true] (by decide) part16a85s01 part16a85s11

theorem part16a85s : Part 16 85 [] :=
  @combine 16 85 [] (by decide) part16a85s0 part16a85s1

theorem row16a85n1 : Block 16 85 1 :=
  by
    intro i hl hu
    rw [show i=85 by omega]
    exact finish part16a85s

theorem part16a86s000 : Part 16 86 [false,false,false] :=
  @free_part 86 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a86s000)

theorem part16a86s100 : Part 16 86 [true,false,false] :=
  @free_part 86 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a86s100)

theorem part16a86s00 : Part 16 86 [false,false] :=
  @combine 16 86 [false,false] (by decide) part16a86s000 part16a86s100

theorem part16a86s010 : Part 16 86 [false,true,false] :=
  @free_part 86 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a86s010)

theorem part16a86s110 : Part 16 86 [true,true,false] :=
  @free_part 86 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a86s110)

theorem part16a86s10 : Part 16 86 [true,false] :=
  @combine 16 86 [true,false] (by decide) part16a86s010 part16a86s110

theorem part16a86s0 : Part 16 86 [false] :=
  @combine 16 86 [false] (by decide) part16a86s00 part16a86s10

theorem part16a86s001 : Part 16 86 [false,false,true] :=
  @free_part 86 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a86s001)

theorem part16a86s101 : Part 16 86 [true,false,true] :=
  @free_part 86 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a86s101)

theorem part16a86s01 : Part 16 86 [false,true] :=
  @combine 16 86 [false,true] (by decide) part16a86s001 part16a86s101

theorem part16a86s011 : Part 16 86 [false,true,true] :=
  @free_part 86 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a86s011)

theorem part16a86s111 : Part 16 86 [true,true,true] :=
  @free_part 86 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a86s111)

theorem part16a86s11 : Part 16 86 [true,true] :=
  @combine 16 86 [true,true] (by decide) part16a86s011 part16a86s111

theorem part16a86s1 : Part 16 86 [true] :=
  @combine 16 86 [true] (by decide) part16a86s01 part16a86s11

theorem part16a86s : Part 16 86 [] :=
  @combine 16 86 [] (by decide) part16a86s0 part16a86s1

theorem row16a86n1 : Block 16 86 1 :=
  by
    intro i hl hu
    rw [show i=86 by omega]
    exact finish part16a86s

theorem part16a87s000 : Part 16 87 [false,false,false] :=
  @free_part 87 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a87s000)

theorem part16a87s100 : Part 16 87 [true,false,false] :=
  @free_part 87 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a87s100)

theorem part16a87s00 : Part 16 87 [false,false] :=
  @combine 16 87 [false,false] (by decide) part16a87s000 part16a87s100

theorem part16a87s010 : Part 16 87 [false,true,false] :=
  @free_part 87 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a87s010)

theorem part16a87s110 : Part 16 87 [true,true,false] :=
  @free_part 87 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a87s110)

theorem part16a87s10 : Part 16 87 [true,false] :=
  @combine 16 87 [true,false] (by decide) part16a87s010 part16a87s110

theorem part16a87s0 : Part 16 87 [false] :=
  @combine 16 87 [false] (by decide) part16a87s00 part16a87s10

theorem part16a87s001 : Part 16 87 [false,false,true] :=
  @free_part 87 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a87s001)

theorem part16a87s101 : Part 16 87 [true,false,true] :=
  @free_part 87 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a87s101)

theorem part16a87s01 : Part 16 87 [false,true] :=
  @combine 16 87 [false,true] (by decide) part16a87s001 part16a87s101

theorem part16a87s011 : Part 16 87 [false,true,true] :=
  @free_part 87 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a87s011)

theorem part16a87s111 : Part 16 87 [true,true,true] :=
  @free_part 87 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a87s111)

theorem part16a87s11 : Part 16 87 [true,true] :=
  @combine 16 87 [true,true] (by decide) part16a87s011 part16a87s111

theorem part16a87s1 : Part 16 87 [true] :=
  @combine 16 87 [true] (by decide) part16a87s01 part16a87s11

theorem part16a87s : Part 16 87 [] :=
  @combine 16 87 [] (by decide) part16a87s0 part16a87s1

theorem row16a87n1 : Block 16 87 1 :=
  by
    intro i hl hu
    rw [show i=87 by omega]
    exact finish part16a87s

theorem row16a86n2 : Block 16 86 2 :=
  @merge 16 86 1 1 row16a86n1 row16a87n1

theorem row16a85n3 : Block 16 85 3 :=
  @merge 16 85 1 2 row16a85n1 row16a86n2

theorem row16a83n5 : Block 16 83 5 :=
  @merge 16 83 2 3 row16a83n2 row16a85n3

theorem row16a79n9 : Block 16 79 9 :=
  @merge 16 79 4 5 row16a79n4 row16a83n5

theorem part16a88s000 : Part 16 88 [false,false,false] :=
  @free_part 88 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a88s000)

theorem part16a88s100 : Part 16 88 [true,false,false] :=
  @free_part 88 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a88s100)

theorem part16a88s00 : Part 16 88 [false,false] :=
  @combine 16 88 [false,false] (by decide) part16a88s000 part16a88s100

theorem part16a88s010 : Part 16 88 [false,true,false] :=
  @free_part 88 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a88s010)

theorem part16a88s110 : Part 16 88 [true,true,false] :=
  @free_part 88 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a88s110)

theorem part16a88s10 : Part 16 88 [true,false] :=
  @combine 16 88 [true,false] (by decide) part16a88s010 part16a88s110

theorem part16a88s0 : Part 16 88 [false] :=
  @combine 16 88 [false] (by decide) part16a88s00 part16a88s10

theorem part16a88s001 : Part 16 88 [false,false,true] :=
  @free_part 88 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a88s001)

theorem part16a88s101 : Part 16 88 [true,false,true] :=
  @free_part 88 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a88s101)

theorem part16a88s01 : Part 16 88 [false,true] :=
  @combine 16 88 [false,true] (by decide) part16a88s001 part16a88s101

theorem part16a88s011 : Part 16 88 [false,true,true] :=
  @free_part 88 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a88s011)

theorem part16a88s111 : Part 16 88 [true,true,true] :=
  @free_part 88 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a88s111)

theorem part16a88s11 : Part 16 88 [true,true] :=
  @combine 16 88 [true,true] (by decide) part16a88s011 part16a88s111

theorem part16a88s1 : Part 16 88 [true] :=
  @combine 16 88 [true] (by decide) part16a88s01 part16a88s11

theorem part16a88s : Part 16 88 [] :=
  @combine 16 88 [] (by decide) part16a88s0 part16a88s1

theorem row16a88n1 : Block 16 88 1 :=
  by
    intro i hl hu
    rw [show i=88 by omega]
    exact finish part16a88s

theorem part16a89s000 : Part 16 89 [false,false,false] :=
  @free_part 89 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a89s000)

theorem part16a89s100 : Part 16 89 [true,false,false] :=
  @free_part 89 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a89s100)

theorem part16a89s00 : Part 16 89 [false,false] :=
  @combine 16 89 [false,false] (by decide) part16a89s000 part16a89s100

theorem part16a89s010 : Part 16 89 [false,true,false] :=
  @free_part 89 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a89s010)

theorem part16a89s110 : Part 16 89 [true,true,false] :=
  @free_part 89 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a89s110)

theorem part16a89s10 : Part 16 89 [true,false] :=
  @combine 16 89 [true,false] (by decide) part16a89s010 part16a89s110

theorem part16a89s0 : Part 16 89 [false] :=
  @combine 16 89 [false] (by decide) part16a89s00 part16a89s10

theorem part16a89s001 : Part 16 89 [false,false,true] :=
  @free_part 89 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a89s001)

theorem part16a89s101 : Part 16 89 [true,false,true] :=
  @free_part 89 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a89s101)

theorem part16a89s01 : Part 16 89 [false,true] :=
  @combine 16 89 [false,true] (by decide) part16a89s001 part16a89s101

theorem part16a89s011 : Part 16 89 [false,true,true] :=
  @free_part 89 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a89s011)

theorem part16a89s111 : Part 16 89 [true,true,true] :=
  @free_part 89 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a89s111)

theorem part16a89s11 : Part 16 89 [true,true] :=
  @combine 16 89 [true,true] (by decide) part16a89s011 part16a89s111

theorem part16a89s1 : Part 16 89 [true] :=
  @combine 16 89 [true] (by decide) part16a89s01 part16a89s11

theorem part16a89s : Part 16 89 [] :=
  @combine 16 89 [] (by decide) part16a89s0 part16a89s1

theorem row16a89n1 : Block 16 89 1 :=
  by
    intro i hl hu
    rw [show i=89 by omega]
    exact finish part16a89s

theorem row16a88n2 : Block 16 88 2 :=
  @merge 16 88 1 1 row16a88n1 row16a89n1

theorem part16a90s000 : Part 16 90 [false,false,false] :=
  @free_part 90 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a90s000)

theorem part16a90s100 : Part 16 90 [true,false,false] :=
  @free_part 90 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a90s100)

theorem part16a90s00 : Part 16 90 [false,false] :=
  @combine 16 90 [false,false] (by decide) part16a90s000 part16a90s100

theorem part16a90s010 : Part 16 90 [false,true,false] :=
  @free_part 90 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a90s010)

theorem part16a90s110 : Part 16 90 [true,true,false] :=
  @free_part 90 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a90s110)

theorem part16a90s10 : Part 16 90 [true,false] :=
  @combine 16 90 [true,false] (by decide) part16a90s010 part16a90s110

theorem part16a90s0 : Part 16 90 [false] :=
  @combine 16 90 [false] (by decide) part16a90s00 part16a90s10

theorem part16a90s001 : Part 16 90 [false,false,true] :=
  @free_part 90 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a90s001)

theorem part16a90s101 : Part 16 90 [true,false,true] :=
  @free_part 90 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a90s101)

theorem part16a90s01 : Part 16 90 [false,true] :=
  @combine 16 90 [false,true] (by decide) part16a90s001 part16a90s101

theorem part16a90s011 : Part 16 90 [false,true,true] :=
  @free_part 90 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a90s011)

theorem part16a90s111 : Part 16 90 [true,true,true] :=
  @free_part 90 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a90s111)

theorem part16a90s11 : Part 16 90 [true,true] :=
  @combine 16 90 [true,true] (by decide) part16a90s011 part16a90s111

theorem part16a90s1 : Part 16 90 [true] :=
  @combine 16 90 [true] (by decide) part16a90s01 part16a90s11

theorem part16a90s : Part 16 90 [] :=
  @combine 16 90 [] (by decide) part16a90s0 part16a90s1

theorem row16a90n1 : Block 16 90 1 :=
  by
    intro i hl hu
    rw [show i=90 by omega]
    exact finish part16a90s

theorem part16a91s000 : Part 16 91 [false,false,false] :=
  @free_part 91 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a91s000)

theorem part16a91s100 : Part 16 91 [true,false,false] :=
  @free_part 91 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a91s100)

theorem part16a91s00 : Part 16 91 [false,false] :=
  @combine 16 91 [false,false] (by decide) part16a91s000 part16a91s100

theorem part16a91s010 : Part 16 91 [false,true,false] :=
  @free_part 91 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a91s010)

theorem part16a91s110 : Part 16 91 [true,true,false] :=
  @free_part 91 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a91s110)

theorem part16a91s10 : Part 16 91 [true,false] :=
  @combine 16 91 [true,false] (by decide) part16a91s010 part16a91s110

theorem part16a91s0 : Part 16 91 [false] :=
  @combine 16 91 [false] (by decide) part16a91s00 part16a91s10

theorem part16a91s001 : Part 16 91 [false,false,true] :=
  @free_part 91 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a91s001)

theorem part16a91s101 : Part 16 91 [true,false,true] :=
  @free_part 91 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a91s101)

theorem part16a91s01 : Part 16 91 [false,true] :=
  @combine 16 91 [false,true] (by decide) part16a91s001 part16a91s101

theorem part16a91s011 : Part 16 91 [false,true,true] :=
  @free_part 91 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a91s011)

theorem part16a91s111 : Part 16 91 [true,true,true] :=
  @free_part 91 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a91s111)

theorem part16a91s11 : Part 16 91 [true,true] :=
  @combine 16 91 [true,true] (by decide) part16a91s011 part16a91s111

theorem part16a91s1 : Part 16 91 [true] :=
  @combine 16 91 [true] (by decide) part16a91s01 part16a91s11

theorem part16a91s : Part 16 91 [] :=
  @combine 16 91 [] (by decide) part16a91s0 part16a91s1

theorem row16a91n1 : Block 16 91 1 :=
  by
    intro i hl hu
    rw [show i=91 by omega]
    exact finish part16a91s

theorem row16a90n2 : Block 16 90 2 :=
  @merge 16 90 1 1 row16a90n1 row16a91n1

theorem row16a88n4 : Block 16 88 4 :=
  @merge 16 88 2 2 row16a88n2 row16a90n2

theorem part16a92s000 : Part 16 92 [false,false,false] :=
  @free_part 92 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a92s000)

theorem part16a92s100 : Part 16 92 [true,false,false] :=
  @free_part 92 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a92s100)

theorem part16a92s00 : Part 16 92 [false,false] :=
  @combine 16 92 [false,false] (by decide) part16a92s000 part16a92s100

theorem part16a92s010 : Part 16 92 [false,true,false] :=
  @free_part 92 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a92s010)

theorem part16a92s110 : Part 16 92 [true,true,false] :=
  @free_part 92 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a92s110)

theorem part16a92s10 : Part 16 92 [true,false] :=
  @combine 16 92 [true,false] (by decide) part16a92s010 part16a92s110

theorem part16a92s0 : Part 16 92 [false] :=
  @combine 16 92 [false] (by decide) part16a92s00 part16a92s10

theorem part16a92s001 : Part 16 92 [false,false,true] :=
  @free_part 92 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a92s001)

theorem part16a92s101 : Part 16 92 [true,false,true] :=
  @free_part 92 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a92s101)

theorem part16a92s01 : Part 16 92 [false,true] :=
  @combine 16 92 [false,true] (by decide) part16a92s001 part16a92s101

theorem part16a92s011 : Part 16 92 [false,true,true] :=
  @free_part 92 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a92s011)

theorem part16a92s111 : Part 16 92 [true,true,true] :=
  @free_part 92 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a92s111)

theorem part16a92s11 : Part 16 92 [true,true] :=
  @combine 16 92 [true,true] (by decide) part16a92s011 part16a92s111

theorem part16a92s1 : Part 16 92 [true] :=
  @combine 16 92 [true] (by decide) part16a92s01 part16a92s11

theorem part16a92s : Part 16 92 [] :=
  @combine 16 92 [] (by decide) part16a92s0 part16a92s1

theorem row16a92n1 : Block 16 92 1 :=
  by
    intro i hl hu
    rw [show i=92 by omega]
    exact finish part16a92s

theorem part16a93s000 : Part 16 93 [false,false,false] :=
  @free_part 93 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a93s000)

theorem part16a93s100 : Part 16 93 [true,false,false] :=
  @free_part 93 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a93s100)

theorem part16a93s00 : Part 16 93 [false,false] :=
  @combine 16 93 [false,false] (by decide) part16a93s000 part16a93s100

theorem part16a93s010 : Part 16 93 [false,true,false] :=
  @free_part 93 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a93s010)

theorem part16a93s110 : Part 16 93 [true,true,false] :=
  @free_part 93 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a93s110)

theorem part16a93s10 : Part 16 93 [true,false] :=
  @combine 16 93 [true,false] (by decide) part16a93s010 part16a93s110

theorem part16a93s0 : Part 16 93 [false] :=
  @combine 16 93 [false] (by decide) part16a93s00 part16a93s10

theorem part16a93s001 : Part 16 93 [false,false,true] :=
  @free_part 93 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a93s001)

theorem part16a93s101 : Part 16 93 [true,false,true] :=
  @free_part 93 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a93s101)

theorem part16a93s01 : Part 16 93 [false,true] :=
  @combine 16 93 [false,true] (by decide) part16a93s001 part16a93s101

theorem part16a93s011 : Part 16 93 [false,true,true] :=
  @free_part 93 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a93s011)

theorem part16a93s111 : Part 16 93 [true,true,true] :=
  @free_part 93 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a93s111)

theorem part16a93s11 : Part 16 93 [true,true] :=
  @combine 16 93 [true,true] (by decide) part16a93s011 part16a93s111

theorem part16a93s1 : Part 16 93 [true] :=
  @combine 16 93 [true] (by decide) part16a93s01 part16a93s11

theorem part16a93s : Part 16 93 [] :=
  @combine 16 93 [] (by decide) part16a93s0 part16a93s1

theorem row16a93n1 : Block 16 93 1 :=
  by
    intro i hl hu
    rw [show i=93 by omega]
    exact finish part16a93s

theorem row16a92n2 : Block 16 92 2 :=
  @merge 16 92 1 1 row16a92n1 row16a93n1

theorem part16a94s000 : Part 16 94 [false,false,false] :=
  @free_part 94 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a94s000)

theorem part16a94s100 : Part 16 94 [true,false,false] :=
  @free_part 94 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a94s100)

theorem part16a94s00 : Part 16 94 [false,false] :=
  @combine 16 94 [false,false] (by decide) part16a94s000 part16a94s100

theorem part16a94s010 : Part 16 94 [false,true,false] :=
  @free_part 94 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a94s010)

theorem part16a94s110 : Part 16 94 [true,true,false] :=
  @free_part 94 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a94s110)

theorem part16a94s10 : Part 16 94 [true,false] :=
  @combine 16 94 [true,false] (by decide) part16a94s010 part16a94s110

theorem part16a94s0 : Part 16 94 [false] :=
  @combine 16 94 [false] (by decide) part16a94s00 part16a94s10

theorem part16a94s001 : Part 16 94 [false,false,true] :=
  @free_part 94 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a94s001)

theorem part16a94s101 : Part 16 94 [true,false,true] :=
  @free_part 94 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a94s101)

theorem part16a94s01 : Part 16 94 [false,true] :=
  @combine 16 94 [false,true] (by decide) part16a94s001 part16a94s101

theorem part16a94s011 : Part 16 94 [false,true,true] :=
  @free_part 94 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a94s011)

theorem part16a94s111 : Part 16 94 [true,true,true] :=
  @free_part 94 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a94s111)

theorem part16a94s11 : Part 16 94 [true,true] :=
  @combine 16 94 [true,true] (by decide) part16a94s011 part16a94s111

theorem part16a94s1 : Part 16 94 [true] :=
  @combine 16 94 [true] (by decide) part16a94s01 part16a94s11

theorem part16a94s : Part 16 94 [] :=
  @combine 16 94 [] (by decide) part16a94s0 part16a94s1

theorem row16a94n1 : Block 16 94 1 :=
  by
    intro i hl hu
    rw [show i=94 by omega]
    exact finish part16a94s

theorem part16a95s000 : Part 16 95 [false,false,false] :=
  @free_part 95 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a95s000)

theorem part16a95s100 : Part 16 95 [true,false,false] :=
  @free_part 95 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a95s100)

theorem part16a95s00 : Part 16 95 [false,false] :=
  @combine 16 95 [false,false] (by decide) part16a95s000 part16a95s100

theorem part16a95s010 : Part 16 95 [false,true,false] :=
  @free_part 95 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a95s010)

theorem part16a95s110 : Part 16 95 [true,true,false] :=
  @free_part 95 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a95s110)

theorem part16a95s10 : Part 16 95 [true,false] :=
  @combine 16 95 [true,false] (by decide) part16a95s010 part16a95s110

theorem part16a95s0 : Part 16 95 [false] :=
  @combine 16 95 [false] (by decide) part16a95s00 part16a95s10

theorem part16a95s001 : Part 16 95 [false,false,true] :=
  @free_part 95 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a95s001)

theorem part16a95s101 : Part 16 95 [true,false,true] :=
  @free_part 95 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a95s101)

theorem part16a95s01 : Part 16 95 [false,true] :=
  @combine 16 95 [false,true] (by decide) part16a95s001 part16a95s101

theorem part16a95s011 : Part 16 95 [false,true,true] :=
  @free_part 95 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a95s011)

theorem part16a95s111 : Part 16 95 [true,true,true] :=
  @free_part 95 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a95s111)

theorem part16a95s11 : Part 16 95 [true,true] :=
  @combine 16 95 [true,true] (by decide) part16a95s011 part16a95s111

theorem part16a95s1 : Part 16 95 [true] :=
  @combine 16 95 [true] (by decide) part16a95s01 part16a95s11

theorem part16a95s : Part 16 95 [] :=
  @combine 16 95 [] (by decide) part16a95s0 part16a95s1

theorem row16a95n1 : Block 16 95 1 :=
  by
    intro i hl hu
    rw [show i=95 by omega]
    exact finish part16a95s

theorem part16a96s000 : Part 16 96 [false,false,false] :=
  @free_part 96 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a96s000)

theorem part16a96s100 : Part 16 96 [true,false,false] :=
  @free_part 96 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a96s100)

theorem part16a96s00 : Part 16 96 [false,false] :=
  @combine 16 96 [false,false] (by decide) part16a96s000 part16a96s100

theorem part16a96s010 : Part 16 96 [false,true,false] :=
  @free_part 96 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a96s010)

theorem part16a96s110 : Part 16 96 [true,true,false] :=
  @free_part 96 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a96s110)

theorem part16a96s10 : Part 16 96 [true,false] :=
  @combine 16 96 [true,false] (by decide) part16a96s010 part16a96s110

theorem part16a96s0 : Part 16 96 [false] :=
  @combine 16 96 [false] (by decide) part16a96s00 part16a96s10

theorem part16a96s001 : Part 16 96 [false,false,true] :=
  @free_part 96 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a96s001)

theorem part16a96s101 : Part 16 96 [true,false,true] :=
  @free_part 96 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a96s101)

theorem part16a96s01 : Part 16 96 [false,true] :=
  @combine 16 96 [false,true] (by decide) part16a96s001 part16a96s101

theorem part16a96s011 : Part 16 96 [false,true,true] :=
  @free_part 96 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a96s011)

theorem part16a96s111 : Part 16 96 [true,true,true] :=
  @free_part 96 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a96s111)

theorem part16a96s11 : Part 16 96 [true,true] :=
  @combine 16 96 [true,true] (by decide) part16a96s011 part16a96s111

theorem part16a96s1 : Part 16 96 [true] :=
  @combine 16 96 [true] (by decide) part16a96s01 part16a96s11

theorem part16a96s : Part 16 96 [] :=
  @combine 16 96 [] (by decide) part16a96s0 part16a96s1

theorem row16a96n1 : Block 16 96 1 :=
  by
    intro i hl hu
    rw [show i=96 by omega]
    exact finish part16a96s

theorem row16a95n2 : Block 16 95 2 :=
  @merge 16 95 1 1 row16a95n1 row16a96n1

theorem row16a94n3 : Block 16 94 3 :=
  @merge 16 94 1 2 row16a94n1 row16a95n2

theorem row16a92n5 : Block 16 92 5 :=
  @merge 16 92 2 3 row16a92n2 row16a94n3

theorem row16a88n9 : Block 16 88 9 :=
  @merge 16 88 4 5 row16a88n4 row16a92n5

theorem part16a97s000 : Part 16 97 [false,false,false] :=
  @free_part 97 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a97s000)

theorem part16a97s100 : Part 16 97 [true,false,false] :=
  @free_part 97 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a97s100)

theorem part16a97s00 : Part 16 97 [false,false] :=
  @combine 16 97 [false,false] (by decide) part16a97s000 part16a97s100

theorem part16a97s010 : Part 16 97 [false,true,false] :=
  @free_part 97 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a97s010)

theorem part16a97s110 : Part 16 97 [true,true,false] :=
  @free_part 97 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a97s110)

theorem part16a97s10 : Part 16 97 [true,false] :=
  @combine 16 97 [true,false] (by decide) part16a97s010 part16a97s110

theorem part16a97s0 : Part 16 97 [false] :=
  @combine 16 97 [false] (by decide) part16a97s00 part16a97s10

theorem part16a97s001 : Part 16 97 [false,false,true] :=
  @free_part 97 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a97s001)

theorem part16a97s101 : Part 16 97 [true,false,true] :=
  @free_part 97 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a97s101)

theorem part16a97s01 : Part 16 97 [false,true] :=
  @combine 16 97 [false,true] (by decide) part16a97s001 part16a97s101

theorem part16a97s011 : Part 16 97 [false,true,true] :=
  @free_part 97 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a97s011)

theorem part16a97s111 : Part 16 97 [true,true,true] :=
  @free_part 97 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a97s111)

theorem part16a97s11 : Part 16 97 [true,true] :=
  @combine 16 97 [true,true] (by decide) part16a97s011 part16a97s111

theorem part16a97s1 : Part 16 97 [true] :=
  @combine 16 97 [true] (by decide) part16a97s01 part16a97s11

theorem part16a97s : Part 16 97 [] :=
  @combine 16 97 [] (by decide) part16a97s0 part16a97s1

theorem row16a97n1 : Block 16 97 1 :=
  by
    intro i hl hu
    rw [show i=97 by omega]
    exact finish part16a97s

theorem part16a98s000 : Part 16 98 [false,false,false] :=
  @free_part 98 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a98s000)

theorem part16a98s100 : Part 16 98 [true,false,false] :=
  @free_part 98 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a98s100)

theorem part16a98s00 : Part 16 98 [false,false] :=
  @combine 16 98 [false,false] (by decide) part16a98s000 part16a98s100

theorem part16a98s010 : Part 16 98 [false,true,false] :=
  @free_part 98 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a98s010)

theorem part16a98s110 : Part 16 98 [true,true,false] :=
  @free_part 98 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a98s110)

theorem part16a98s10 : Part 16 98 [true,false] :=
  @combine 16 98 [true,false] (by decide) part16a98s010 part16a98s110

theorem part16a98s0 : Part 16 98 [false] :=
  @combine 16 98 [false] (by decide) part16a98s00 part16a98s10

theorem part16a98s001 : Part 16 98 [false,false,true] :=
  @free_part 98 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a98s001)

theorem part16a98s101 : Part 16 98 [true,false,true] :=
  @free_part 98 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a98s101)

theorem part16a98s01 : Part 16 98 [false,true] :=
  @combine 16 98 [false,true] (by decide) part16a98s001 part16a98s101

theorem part16a98s011 : Part 16 98 [false,true,true] :=
  @free_part 98 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a98s011)

theorem part16a98s111 : Part 16 98 [true,true,true] :=
  @free_part 98 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a98s111)

theorem part16a98s11 : Part 16 98 [true,true] :=
  @combine 16 98 [true,true] (by decide) part16a98s011 part16a98s111

theorem part16a98s1 : Part 16 98 [true] :=
  @combine 16 98 [true] (by decide) part16a98s01 part16a98s11

theorem part16a98s : Part 16 98 [] :=
  @combine 16 98 [] (by decide) part16a98s0 part16a98s1

theorem row16a98n1 : Block 16 98 1 :=
  by
    intro i hl hu
    rw [show i=98 by omega]
    exact finish part16a98s

theorem row16a97n2 : Block 16 97 2 :=
  @merge 16 97 1 1 row16a97n1 row16a98n1

theorem part16a99s000 : Part 16 99 [false,false,false] :=
  @free_part 99 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a99s000)

theorem part16a99s100 : Part 16 99 [true,false,false] :=
  @free_part 99 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a99s100)

theorem part16a99s00 : Part 16 99 [false,false] :=
  @combine 16 99 [false,false] (by decide) part16a99s000 part16a99s100

theorem part16a99s010 : Part 16 99 [false,true,false] :=
  @free_part 99 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a99s010)

theorem part16a99s110 : Part 16 99 [true,true,false] :=
  @free_part 99 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a99s110)

theorem part16a99s10 : Part 16 99 [true,false] :=
  @combine 16 99 [true,false] (by decide) part16a99s010 part16a99s110

theorem part16a99s0 : Part 16 99 [false] :=
  @combine 16 99 [false] (by decide) part16a99s00 part16a99s10

theorem part16a99s001 : Part 16 99 [false,false,true] :=
  @free_part 99 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a99s001)

theorem part16a99s101 : Part 16 99 [true,false,true] :=
  @free_part 99 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a99s101)

theorem part16a99s01 : Part 16 99 [false,true] :=
  @combine 16 99 [false,true] (by decide) part16a99s001 part16a99s101

theorem part16a99s011 : Part 16 99 [false,true,true] :=
  @free_part 99 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a99s011)

theorem part16a99s111 : Part 16 99 [true,true,true] :=
  @free_part 99 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a99s111)

theorem part16a99s11 : Part 16 99 [true,true] :=
  @combine 16 99 [true,true] (by decide) part16a99s011 part16a99s111

theorem part16a99s1 : Part 16 99 [true] :=
  @combine 16 99 [true] (by decide) part16a99s01 part16a99s11

theorem part16a99s : Part 16 99 [] :=
  @combine 16 99 [] (by decide) part16a99s0 part16a99s1

theorem row16a99n1 : Block 16 99 1 :=
  by
    intro i hl hu
    rw [show i=99 by omega]
    exact finish part16a99s

theorem part16a100s000 : Part 16 100 [false,false,false] :=
  @free_part 100 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a100s000)

theorem part16a100s100 : Part 16 100 [true,false,false] :=
  @free_part 100 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a100s100)

theorem part16a100s00 : Part 16 100 [false,false] :=
  @combine 16 100 [false,false] (by decide) part16a100s000 part16a100s100

theorem part16a100s010 : Part 16 100 [false,true,false] :=
  @free_part 100 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a100s010)

theorem part16a100s110 : Part 16 100 [true,true,false] :=
  @free_part 100 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a100s110)

theorem part16a100s10 : Part 16 100 [true,false] :=
  @combine 16 100 [true,false] (by decide) part16a100s010 part16a100s110

theorem part16a100s0 : Part 16 100 [false] :=
  @combine 16 100 [false] (by decide) part16a100s00 part16a100s10

theorem part16a100s001 : Part 16 100 [false,false,true] :=
  @free_part 100 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a100s001)

theorem part16a100s101 : Part 16 100 [true,false,true] :=
  @free_part 100 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a100s101)

theorem part16a100s01 : Part 16 100 [false,true] :=
  @combine 16 100 [false,true] (by decide) part16a100s001 part16a100s101

theorem part16a100s011 : Part 16 100 [false,true,true] :=
  @free_part 100 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a100s011)

theorem part16a100s111 : Part 16 100 [true,true,true] :=
  @free_part 100 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a100s111)

theorem part16a100s11 : Part 16 100 [true,true] :=
  @combine 16 100 [true,true] (by decide) part16a100s011 part16a100s111

theorem part16a100s1 : Part 16 100 [true] :=
  @combine 16 100 [true] (by decide) part16a100s01 part16a100s11

theorem part16a100s : Part 16 100 [] :=
  @combine 16 100 [] (by decide) part16a100s0 part16a100s1

theorem row16a100n1 : Block 16 100 1 :=
  by
    intro i hl hu
    rw [show i=100 by omega]
    exact finish part16a100s

theorem row16a99n2 : Block 16 99 2 :=
  @merge 16 99 1 1 row16a99n1 row16a100n1

theorem row16a97n4 : Block 16 97 4 :=
  @merge 16 97 2 2 row16a97n2 row16a99n2

theorem part16a101s000 : Part 16 101 [false,false,false] :=
  @free_part 101 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a101s000)

theorem part16a101s100 : Part 16 101 [true,false,false] :=
  @free_part 101 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a101s100)

theorem part16a101s00 : Part 16 101 [false,false] :=
  @combine 16 101 [false,false] (by decide) part16a101s000 part16a101s100

theorem part16a101s010 : Part 16 101 [false,true,false] :=
  @free_part 101 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a101s010)

theorem part16a101s110 : Part 16 101 [true,true,false] :=
  @free_part 101 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a101s110)

theorem part16a101s10 : Part 16 101 [true,false] :=
  @combine 16 101 [true,false] (by decide) part16a101s010 part16a101s110

theorem part16a101s0 : Part 16 101 [false] :=
  @combine 16 101 [false] (by decide) part16a101s00 part16a101s10

theorem part16a101s001 : Part 16 101 [false,false,true] :=
  @free_part 101 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a101s001)

theorem part16a101s101 : Part 16 101 [true,false,true] :=
  @free_part 101 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a101s101)

theorem part16a101s01 : Part 16 101 [false,true] :=
  @combine 16 101 [false,true] (by decide) part16a101s001 part16a101s101

theorem part16a101s011 : Part 16 101 [false,true,true] :=
  @free_part 101 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a101s011)

theorem part16a101s111 : Part 16 101 [true,true,true] :=
  @free_part 101 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a101s111)

theorem part16a101s11 : Part 16 101 [true,true] :=
  @combine 16 101 [true,true] (by decide) part16a101s011 part16a101s111

theorem part16a101s1 : Part 16 101 [true] :=
  @combine 16 101 [true] (by decide) part16a101s01 part16a101s11

theorem part16a101s : Part 16 101 [] :=
  @combine 16 101 [] (by decide) part16a101s0 part16a101s1

theorem row16a101n1 : Block 16 101 1 :=
  by
    intro i hl hu
    rw [show i=101 by omega]
    exact finish part16a101s

theorem part16a102s000 : Part 16 102 [false,false,false] :=
  @free_part 102 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a102s000)

theorem part16a102s100 : Part 16 102 [true,false,false] :=
  @free_part 102 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a102s100)

theorem part16a102s00 : Part 16 102 [false,false] :=
  @combine 16 102 [false,false] (by decide) part16a102s000 part16a102s100

theorem part16a102s010 : Part 16 102 [false,true,false] :=
  @free_part 102 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a102s010)

theorem part16a102s110 : Part 16 102 [true,true,false] :=
  @free_part 102 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a102s110)

theorem part16a102s10 : Part 16 102 [true,false] :=
  @combine 16 102 [true,false] (by decide) part16a102s010 part16a102s110

theorem part16a102s0 : Part 16 102 [false] :=
  @combine 16 102 [false] (by decide) part16a102s00 part16a102s10

theorem part16a102s001 : Part 16 102 [false,false,true] :=
  @free_part 102 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a102s001)

theorem part16a102s101 : Part 16 102 [true,false,true] :=
  @free_part 102 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a102s101)

theorem part16a102s01 : Part 16 102 [false,true] :=
  @combine 16 102 [false,true] (by decide) part16a102s001 part16a102s101

theorem part16a102s011 : Part 16 102 [false,true,true] :=
  @free_part 102 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a102s011)

theorem part16a102s111 : Part 16 102 [true,true,true] :=
  @free_part 102 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a102s111)

theorem part16a102s11 : Part 16 102 [true,true] :=
  @combine 16 102 [true,true] (by decide) part16a102s011 part16a102s111

theorem part16a102s1 : Part 16 102 [true] :=
  @combine 16 102 [true] (by decide) part16a102s01 part16a102s11

theorem part16a102s : Part 16 102 [] :=
  @combine 16 102 [] (by decide) part16a102s0 part16a102s1

theorem row16a102n1 : Block 16 102 1 :=
  by
    intro i hl hu
    rw [show i=102 by omega]
    exact finish part16a102s

theorem row16a101n2 : Block 16 101 2 :=
  @merge 16 101 1 1 row16a101n1 row16a102n1

theorem part16a103s000 : Part 16 103 [false,false,false] :=
  @free_part 103 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a103s000)

theorem part16a103s100 : Part 16 103 [true,false,false] :=
  @free_part 103 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a103s100)

theorem part16a103s00 : Part 16 103 [false,false] :=
  @combine 16 103 [false,false] (by decide) part16a103s000 part16a103s100

theorem part16a103s010 : Part 16 103 [false,true,false] :=
  @free_part 103 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a103s010)

theorem part16a103s110 : Part 16 103 [true,true,false] :=
  @free_part 103 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a103s110)

theorem part16a103s10 : Part 16 103 [true,false] :=
  @combine 16 103 [true,false] (by decide) part16a103s010 part16a103s110

theorem part16a103s0 : Part 16 103 [false] :=
  @combine 16 103 [false] (by decide) part16a103s00 part16a103s10

theorem part16a103s001 : Part 16 103 [false,false,true] :=
  @free_part 103 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a103s001)

theorem part16a103s101 : Part 16 103 [true,false,true] :=
  @free_part 103 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a103s101)

theorem part16a103s01 : Part 16 103 [false,true] :=
  @combine 16 103 [false,true] (by decide) part16a103s001 part16a103s101

theorem part16a103s011 : Part 16 103 [false,true,true] :=
  @free_part 103 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a103s011)

theorem part16a103s111 : Part 16 103 [true,true,true] :=
  @free_part 103 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a103s111)

theorem part16a103s11 : Part 16 103 [true,true] :=
  @combine 16 103 [true,true] (by decide) part16a103s011 part16a103s111

theorem part16a103s1 : Part 16 103 [true] :=
  @combine 16 103 [true] (by decide) part16a103s01 part16a103s11

theorem part16a103s : Part 16 103 [] :=
  @combine 16 103 [] (by decide) part16a103s0 part16a103s1

theorem row16a103n1 : Block 16 103 1 :=
  by
    intro i hl hu
    rw [show i=103 by omega]
    exact finish part16a103s

theorem part16a104s000 : Part 16 104 [false,false,false] :=
  @free_part 104 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a104s000)

theorem part16a104s100 : Part 16 104 [true,false,false] :=
  @free_part 104 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a104s100)

theorem part16a104s00 : Part 16 104 [false,false] :=
  @combine 16 104 [false,false] (by decide) part16a104s000 part16a104s100

theorem part16a104s010 : Part 16 104 [false,true,false] :=
  @free_part 104 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a104s010)

theorem part16a104s110 : Part 16 104 [true,true,false] :=
  @free_part 104 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a104s110)

theorem part16a104s10 : Part 16 104 [true,false] :=
  @combine 16 104 [true,false] (by decide) part16a104s010 part16a104s110

theorem part16a104s0 : Part 16 104 [false] :=
  @combine 16 104 [false] (by decide) part16a104s00 part16a104s10

theorem part16a104s001 : Part 16 104 [false,false,true] :=
  @free_part 104 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a104s001)

theorem part16a104s101 : Part 16 104 [true,false,true] :=
  @free_part 104 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a104s101)

theorem part16a104s01 : Part 16 104 [false,true] :=
  @combine 16 104 [false,true] (by decide) part16a104s001 part16a104s101

theorem part16a104s011 : Part 16 104 [false,true,true] :=
  @free_part 104 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a104s011)

theorem part16a104s111 : Part 16 104 [true,true,true] :=
  @free_part 104 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a104s111)

theorem part16a104s11 : Part 16 104 [true,true] :=
  @combine 16 104 [true,true] (by decide) part16a104s011 part16a104s111

theorem part16a104s1 : Part 16 104 [true] :=
  @combine 16 104 [true] (by decide) part16a104s01 part16a104s11

theorem part16a104s : Part 16 104 [] :=
  @combine 16 104 [] (by decide) part16a104s0 part16a104s1

theorem row16a104n1 : Block 16 104 1 :=
  by
    intro i hl hu
    rw [show i=104 by omega]
    exact finish part16a104s

theorem part16a105s000 : Part 16 105 [false,false,false] :=
  @free_part 105 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a105s000)

theorem part16a105s100 : Part 16 105 [true,false,false] :=
  @free_part 105 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a105s100)

theorem part16a105s00 : Part 16 105 [false,false] :=
  @combine 16 105 [false,false] (by decide) part16a105s000 part16a105s100

theorem part16a105s010 : Part 16 105 [false,true,false] :=
  @free_part 105 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a105s010)

theorem part16a105s110 : Part 16 105 [true,true,false] :=
  @free_part 105 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a105s110)

theorem part16a105s10 : Part 16 105 [true,false] :=
  @combine 16 105 [true,false] (by decide) part16a105s010 part16a105s110

theorem part16a105s0 : Part 16 105 [false] :=
  @combine 16 105 [false] (by decide) part16a105s00 part16a105s10

theorem part16a105s001 : Part 16 105 [false,false,true] :=
  @free_part 105 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a105s001)

theorem part16a105s101 : Part 16 105 [true,false,true] :=
  @free_part 105 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a105s101)

theorem part16a105s01 : Part 16 105 [false,true] :=
  @combine 16 105 [false,true] (by decide) part16a105s001 part16a105s101

theorem part16a105s011 : Part 16 105 [false,true,true] :=
  @free_part 105 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a105s011)

theorem part16a105s111 : Part 16 105 [true,true,true] :=
  @free_part 105 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a105s111)

theorem part16a105s11 : Part 16 105 [true,true] :=
  @combine 16 105 [true,true] (by decide) part16a105s011 part16a105s111

theorem part16a105s1 : Part 16 105 [true] :=
  @combine 16 105 [true] (by decide) part16a105s01 part16a105s11

theorem part16a105s : Part 16 105 [] :=
  @combine 16 105 [] (by decide) part16a105s0 part16a105s1

theorem row16a105n1 : Block 16 105 1 :=
  by
    intro i hl hu
    rw [show i=105 by omega]
    exact finish part16a105s

theorem row16a104n2 : Block 16 104 2 :=
  @merge 16 104 1 1 row16a104n1 row16a105n1

theorem row16a103n3 : Block 16 103 3 :=
  @merge 16 103 1 2 row16a103n1 row16a104n2

theorem row16a101n5 : Block 16 101 5 :=
  @merge 16 101 2 3 row16a101n2 row16a103n3

theorem row16a97n9 : Block 16 97 9 :=
  @merge 16 97 4 5 row16a97n4 row16a101n5

theorem part16a106s000 : Part 16 106 [false,false,false] :=
  @free_part 106 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a106s000)

theorem part16a106s100 : Part 16 106 [true,false,false] :=
  @free_part 106 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a106s100)

theorem part16a106s00 : Part 16 106 [false,false] :=
  @combine 16 106 [false,false] (by decide) part16a106s000 part16a106s100

theorem part16a106s010 : Part 16 106 [false,true,false] :=
  @free_part 106 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a106s010)

theorem part16a106s110 : Part 16 106 [true,true,false] :=
  @free_part 106 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a106s110)

theorem part16a106s10 : Part 16 106 [true,false] :=
  @combine 16 106 [true,false] (by decide) part16a106s010 part16a106s110

theorem part16a106s0 : Part 16 106 [false] :=
  @combine 16 106 [false] (by decide) part16a106s00 part16a106s10

theorem part16a106s001 : Part 16 106 [false,false,true] :=
  @free_part 106 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a106s001)

theorem part16a106s101 : Part 16 106 [true,false,true] :=
  @free_part 106 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a106s101)

theorem part16a106s01 : Part 16 106 [false,true] :=
  @combine 16 106 [false,true] (by decide) part16a106s001 part16a106s101

theorem part16a106s011 : Part 16 106 [false,true,true] :=
  @free_part 106 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a106s011)

theorem part16a106s111 : Part 16 106 [true,true,true] :=
  @free_part 106 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a106s111)

theorem part16a106s11 : Part 16 106 [true,true] :=
  @combine 16 106 [true,true] (by decide) part16a106s011 part16a106s111

theorem part16a106s1 : Part 16 106 [true] :=
  @combine 16 106 [true] (by decide) part16a106s01 part16a106s11

theorem part16a106s : Part 16 106 [] :=
  @combine 16 106 [] (by decide) part16a106s0 part16a106s1

theorem row16a106n1 : Block 16 106 1 :=
  by
    intro i hl hu
    rw [show i=106 by omega]
    exact finish part16a106s

theorem part16a107s000 : Part 16 107 [false,false,false] :=
  @free_part 107 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a107s000)

theorem part16a107s100 : Part 16 107 [true,false,false] :=
  @free_part 107 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a107s100)

theorem part16a107s00 : Part 16 107 [false,false] :=
  @combine 16 107 [false,false] (by decide) part16a107s000 part16a107s100

theorem part16a107s010 : Part 16 107 [false,true,false] :=
  @free_part 107 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a107s010)

theorem part16a107s110 : Part 16 107 [true,true,false] :=
  @free_part 107 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a107s110)

theorem part16a107s10 : Part 16 107 [true,false] :=
  @combine 16 107 [true,false] (by decide) part16a107s010 part16a107s110

theorem part16a107s0 : Part 16 107 [false] :=
  @combine 16 107 [false] (by decide) part16a107s00 part16a107s10

theorem part16a107s001 : Part 16 107 [false,false,true] :=
  @free_part 107 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a107s001)

theorem part16a107s101 : Part 16 107 [true,false,true] :=
  @free_part 107 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a107s101)

theorem part16a107s01 : Part 16 107 [false,true] :=
  @combine 16 107 [false,true] (by decide) part16a107s001 part16a107s101

theorem part16a107s011 : Part 16 107 [false,true,true] :=
  @free_part 107 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a107s011)

theorem part16a107s111 : Part 16 107 [true,true,true] :=
  @free_part 107 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a107s111)

theorem part16a107s11 : Part 16 107 [true,true] :=
  @combine 16 107 [true,true] (by decide) part16a107s011 part16a107s111

theorem part16a107s1 : Part 16 107 [true] :=
  @combine 16 107 [true] (by decide) part16a107s01 part16a107s11

theorem part16a107s : Part 16 107 [] :=
  @combine 16 107 [] (by decide) part16a107s0 part16a107s1

theorem row16a107n1 : Block 16 107 1 :=
  by
    intro i hl hu
    rw [show i=107 by omega]
    exact finish part16a107s

theorem row16a106n2 : Block 16 106 2 :=
  @merge 16 106 1 1 row16a106n1 row16a107n1

theorem part16a108s000 : Part 16 108 [false,false,false] :=
  @free_part 108 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a108s000)

theorem part16a108s100 : Part 16 108 [true,false,false] :=
  @free_part 108 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a108s100)

theorem part16a108s00 : Part 16 108 [false,false] :=
  @combine 16 108 [false,false] (by decide) part16a108s000 part16a108s100

theorem part16a108s010 : Part 16 108 [false,true,false] :=
  @free_part 108 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a108s010)

theorem part16a108s110 : Part 16 108 [true,true,false] :=
  @free_part 108 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a108s110)

theorem part16a108s10 : Part 16 108 [true,false] :=
  @combine 16 108 [true,false] (by decide) part16a108s010 part16a108s110

theorem part16a108s0 : Part 16 108 [false] :=
  @combine 16 108 [false] (by decide) part16a108s00 part16a108s10

theorem part16a108s001 : Part 16 108 [false,false,true] :=
  @free_part 108 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a108s001)

theorem part16a108s101 : Part 16 108 [true,false,true] :=
  @free_part 108 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a108s101)

theorem part16a108s01 : Part 16 108 [false,true] :=
  @combine 16 108 [false,true] (by decide) part16a108s001 part16a108s101

theorem part16a108s011 : Part 16 108 [false,true,true] :=
  @free_part 108 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a108s011)

theorem part16a108s111 : Part 16 108 [true,true,true] :=
  @free_part 108 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a108s111)

theorem part16a108s11 : Part 16 108 [true,true] :=
  @combine 16 108 [true,true] (by decide) part16a108s011 part16a108s111

theorem part16a108s1 : Part 16 108 [true] :=
  @combine 16 108 [true] (by decide) part16a108s01 part16a108s11

theorem part16a108s : Part 16 108 [] :=
  @combine 16 108 [] (by decide) part16a108s0 part16a108s1

theorem row16a108n1 : Block 16 108 1 :=
  by
    intro i hl hu
    rw [show i=108 by omega]
    exact finish part16a108s

theorem part16a109s000 : Part 16 109 [false,false,false] :=
  @free_part 109 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a109s000)

theorem part16a109s100 : Part 16 109 [true,false,false] :=
  @free_part 109 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a109s100)

theorem part16a109s00 : Part 16 109 [false,false] :=
  @combine 16 109 [false,false] (by decide) part16a109s000 part16a109s100

theorem part16a109s010 : Part 16 109 [false,true,false] :=
  @free_part 109 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a109s010)

theorem part16a109s110 : Part 16 109 [true,true,false] :=
  @free_part 109 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a109s110)

theorem part16a109s10 : Part 16 109 [true,false] :=
  @combine 16 109 [true,false] (by decide) part16a109s010 part16a109s110

theorem part16a109s0 : Part 16 109 [false] :=
  @combine 16 109 [false] (by decide) part16a109s00 part16a109s10

theorem part16a109s001 : Part 16 109 [false,false,true] :=
  @free_part 109 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a109s001)

theorem part16a109s101 : Part 16 109 [true,false,true] :=
  @free_part 109 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a109s101)

theorem part16a109s01 : Part 16 109 [false,true] :=
  @combine 16 109 [false,true] (by decide) part16a109s001 part16a109s101

theorem part16a109s011 : Part 16 109 [false,true,true] :=
  @free_part 109 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a109s011)

theorem part16a109s111 : Part 16 109 [true,true,true] :=
  @free_part 109 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a109s111)

theorem part16a109s11 : Part 16 109 [true,true] :=
  @combine 16 109 [true,true] (by decide) part16a109s011 part16a109s111

theorem part16a109s1 : Part 16 109 [true] :=
  @combine 16 109 [true] (by decide) part16a109s01 part16a109s11

theorem part16a109s : Part 16 109 [] :=
  @combine 16 109 [] (by decide) part16a109s0 part16a109s1

theorem row16a109n1 : Block 16 109 1 :=
  by
    intro i hl hu
    rw [show i=109 by omega]
    exact finish part16a109s

theorem row16a108n2 : Block 16 108 2 :=
  @merge 16 108 1 1 row16a108n1 row16a109n1

theorem row16a106n4 : Block 16 106 4 :=
  @merge 16 106 2 2 row16a106n2 row16a108n2

theorem part16a110s000 : Part 16 110 [false,false,false] :=
  @free_part 110 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a110s000)

theorem part16a110s100 : Part 16 110 [true,false,false] :=
  @free_part 110 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a110s100)

theorem part16a110s00 : Part 16 110 [false,false] :=
  @combine 16 110 [false,false] (by decide) part16a110s000 part16a110s100

theorem part16a110s010 : Part 16 110 [false,true,false] :=
  @free_part 110 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a110s010)

theorem part16a110s110 : Part 16 110 [true,true,false] :=
  @free_part 110 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a110s110)

theorem part16a110s10 : Part 16 110 [true,false] :=
  @combine 16 110 [true,false] (by decide) part16a110s010 part16a110s110

theorem part16a110s0 : Part 16 110 [false] :=
  @combine 16 110 [false] (by decide) part16a110s00 part16a110s10

theorem part16a110s001 : Part 16 110 [false,false,true] :=
  @free_part 110 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a110s001)

theorem part16a110s101 : Part 16 110 [true,false,true] :=
  @free_part 110 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a110s101)

theorem part16a110s01 : Part 16 110 [false,true] :=
  @combine 16 110 [false,true] (by decide) part16a110s001 part16a110s101

theorem part16a110s011 : Part 16 110 [false,true,true] :=
  @free_part 110 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a110s011)

theorem part16a110s111 : Part 16 110 [true,true,true] :=
  @free_part 110 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a110s111)

theorem part16a110s11 : Part 16 110 [true,true] :=
  @combine 16 110 [true,true] (by decide) part16a110s011 part16a110s111

theorem part16a110s1 : Part 16 110 [true] :=
  @combine 16 110 [true] (by decide) part16a110s01 part16a110s11

theorem part16a110s : Part 16 110 [] :=
  @combine 16 110 [] (by decide) part16a110s0 part16a110s1

theorem row16a110n1 : Block 16 110 1 :=
  by
    intro i hl hu
    rw [show i=110 by omega]
    exact finish part16a110s

theorem part16a111s000 : Part 16 111 [false,false,false] :=
  @free_part 111 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a111s000)

theorem part16a111s100 : Part 16 111 [true,false,false] :=
  @free_part 111 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a111s100)

theorem part16a111s00 : Part 16 111 [false,false] :=
  @combine 16 111 [false,false] (by decide) part16a111s000 part16a111s100

theorem part16a111s010 : Part 16 111 [false,true,false] :=
  @free_part 111 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a111s010)

theorem part16a111s110 : Part 16 111 [true,true,false] :=
  @free_part 111 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a111s110)

theorem part16a111s10 : Part 16 111 [true,false] :=
  @combine 16 111 [true,false] (by decide) part16a111s010 part16a111s110

theorem part16a111s0 : Part 16 111 [false] :=
  @combine 16 111 [false] (by decide) part16a111s00 part16a111s10

theorem part16a111s001 : Part 16 111 [false,false,true] :=
  @free_part 111 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a111s001)

theorem part16a111s101 : Part 16 111 [true,false,true] :=
  @free_part 111 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a111s101)

theorem part16a111s01 : Part 16 111 [false,true] :=
  @combine 16 111 [false,true] (by decide) part16a111s001 part16a111s101

theorem part16a111s011 : Part 16 111 [false,true,true] :=
  @free_part 111 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a111s011)

theorem part16a111s111 : Part 16 111 [true,true,true] :=
  @free_part 111 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a111s111)

theorem part16a111s11 : Part 16 111 [true,true] :=
  @combine 16 111 [true,true] (by decide) part16a111s011 part16a111s111

theorem part16a111s1 : Part 16 111 [true] :=
  @combine 16 111 [true] (by decide) part16a111s01 part16a111s11

theorem part16a111s : Part 16 111 [] :=
  @combine 16 111 [] (by decide) part16a111s0 part16a111s1

theorem row16a111n1 : Block 16 111 1 :=
  by
    intro i hl hu
    rw [show i=111 by omega]
    exact finish part16a111s

theorem row16a110n2 : Block 16 110 2 :=
  @merge 16 110 1 1 row16a110n1 row16a111n1

theorem part16a112s000 : Part 16 112 [false,false,false] :=
  @free_part 112 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a112s000)

theorem part16a112s100 : Part 16 112 [true,false,false] :=
  @free_part 112 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a112s100)

theorem part16a112s00 : Part 16 112 [false,false] :=
  @combine 16 112 [false,false] (by decide) part16a112s000 part16a112s100

theorem part16a112s010 : Part 16 112 [false,true,false] :=
  @free_part 112 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a112s010)

theorem part16a112s110 : Part 16 112 [true,true,false] :=
  @free_part 112 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a112s110)

theorem part16a112s10 : Part 16 112 [true,false] :=
  @combine 16 112 [true,false] (by decide) part16a112s010 part16a112s110

theorem part16a112s0 : Part 16 112 [false] :=
  @combine 16 112 [false] (by decide) part16a112s00 part16a112s10

theorem part16a112s001 : Part 16 112 [false,false,true] :=
  @free_part 112 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a112s001)

theorem part16a112s101 : Part 16 112 [true,false,true] :=
  @free_part 112 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a112s101)

theorem part16a112s01 : Part 16 112 [false,true] :=
  @combine 16 112 [false,true] (by decide) part16a112s001 part16a112s101

theorem part16a112s011 : Part 16 112 [false,true,true] :=
  @free_part 112 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a112s011)

theorem part16a112s111 : Part 16 112 [true,true,true] :=
  @free_part 112 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a112s111)

theorem part16a112s11 : Part 16 112 [true,true] :=
  @combine 16 112 [true,true] (by decide) part16a112s011 part16a112s111

theorem part16a112s1 : Part 16 112 [true] :=
  @combine 16 112 [true] (by decide) part16a112s01 part16a112s11

theorem part16a112s : Part 16 112 [] :=
  @combine 16 112 [] (by decide) part16a112s0 part16a112s1

theorem row16a112n1 : Block 16 112 1 :=
  by
    intro i hl hu
    rw [show i=112 by omega]
    exact finish part16a112s

theorem part16a113s000 : Part 16 113 [false,false,false] :=
  @free_part 113 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a113s000)

theorem part16a113s100 : Part 16 113 [true,false,false] :=
  @free_part 113 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a113s100)

theorem part16a113s00 : Part 16 113 [false,false] :=
  @combine 16 113 [false,false] (by decide) part16a113s000 part16a113s100

theorem part16a113s010 : Part 16 113 [false,true,false] :=
  @free_part 113 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a113s010)

theorem part16a113s110 : Part 16 113 [true,true,false] :=
  @free_part 113 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a113s110)

theorem part16a113s10 : Part 16 113 [true,false] :=
  @combine 16 113 [true,false] (by decide) part16a113s010 part16a113s110

theorem part16a113s0 : Part 16 113 [false] :=
  @combine 16 113 [false] (by decide) part16a113s00 part16a113s10

theorem part16a113s001 : Part 16 113 [false,false,true] :=
  @free_part 113 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a113s001)

theorem part16a113s101 : Part 16 113 [true,false,true] :=
  @free_part 113 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a113s101)

theorem part16a113s01 : Part 16 113 [false,true] :=
  @combine 16 113 [false,true] (by decide) part16a113s001 part16a113s101

theorem part16a113s011 : Part 16 113 [false,true,true] :=
  @free_part 113 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a113s011)

theorem part16a113s111 : Part 16 113 [true,true,true] :=
  @free_part 113 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a113s111)

theorem part16a113s11 : Part 16 113 [true,true] :=
  @combine 16 113 [true,true] (by decide) part16a113s011 part16a113s111

theorem part16a113s1 : Part 16 113 [true] :=
  @combine 16 113 [true] (by decide) part16a113s01 part16a113s11

theorem part16a113s : Part 16 113 [] :=
  @combine 16 113 [] (by decide) part16a113s0 part16a113s1

theorem row16a113n1 : Block 16 113 1 :=
  by
    intro i hl hu
    rw [show i=113 by omega]
    exact finish part16a113s

theorem part16a114s000 : Part 16 114 [false,false,false] :=
  @free_part 114 12 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a114s000)

theorem part16a114s100 : Part 16 114 [true,false,false] :=
  @free_part 114 12 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart16a114s100)

theorem part16a114s00 : Part 16 114 [false,false] :=
  @combine 16 114 [false,false] (by decide) part16a114s000 part16a114s100

theorem part16a114s010 : Part 16 114 [false,true,false] :=
  @free_part 114 12 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a114s010)

theorem part16a114s110 : Part 16 114 [true,true,false] :=
  @free_part 114 12 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart16a114s110)

theorem part16a114s10 : Part 16 114 [true,false] :=
  @combine 16 114 [true,false] (by decide) part16a114s010 part16a114s110

theorem part16a114s0 : Part 16 114 [false] :=
  @combine 16 114 [false] (by decide) part16a114s00 part16a114s10

theorem part16a114s001 : Part 16 114 [false,false,true] :=
  @free_part 114 12 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a114s001)

theorem part16a114s101 : Part 16 114 [true,false,true] :=
  @free_part 114 12 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart16a114s101)

theorem part16a114s01 : Part 16 114 [false,true] :=
  @combine 16 114 [false,true] (by decide) part16a114s001 part16a114s101

theorem part16a114s011 : Part 16 114 [false,true,true] :=
  @free_part 114 12 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a114s011)

theorem part16a114s111 : Part 16 114 [true,true,true] :=
  @free_part 114 12 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart16a114s111)

theorem part16a114s11 : Part 16 114 [true,true] :=
  @combine 16 114 [true,true] (by decide) part16a114s011 part16a114s111

theorem part16a114s1 : Part 16 114 [true] :=
  @combine 16 114 [true] (by decide) part16a114s01 part16a114s11

theorem part16a114s : Part 16 114 [] :=
  @combine 16 114 [] (by decide) part16a114s0 part16a114s1

theorem row16a114n1 : Block 16 114 1 :=
  by
    intro i hl hu
    rw [show i=114 by omega]
    exact finish part16a114s

theorem row16a113n2 : Block 16 113 2 :=
  @merge 16 113 1 1 row16a113n1 row16a114n1

theorem row16a112n3 : Block 16 112 3 :=
  @merge 16 112 1 2 row16a112n1 row16a113n2

theorem row16a110n5 : Block 16 110 5 :=
  @merge 16 110 2 3 row16a110n2 row16a112n3

theorem row16a106n9 : Block 16 106 9 :=
  @merge 16 106 4 5 row16a106n4 row16a110n5

theorem row16a34n18 : Block 16 34 18 :=
  @merge 16 34 9 9 row16a34n9 row16a43n9

theorem row16a52n18 : Block 16 52 18 :=
  @merge 16 52 9 9 row16a52n9 row16a61n9

theorem row16a34n36 : Block 16 34 36 :=
  @merge 16 34 18 18 row16a34n18 row16a52n18

theorem row16a70n18 : Block 16 70 18 :=
  @merge 16 70 9 9 row16a70n9 row16a79n9

theorem row16a97n18 : Block 16 97 18 :=
  @merge 16 97 9 9 row16a97n9 row16a106n9

theorem row16a88n27 : Block 16 88 27 :=
  @merge 16 88 9 18 row16a88n9 row16a97n18

theorem row16a70n45 : Block 16 70 45 :=
  @merge 16 70 18 27 row16a70n18 row16a88n27

theorem row16a34n81 : Block 16 34 81 :=
  @merge 16 34 36 45 row16a34n36 row16a70n45

end PathPeriods.SearchBatch
