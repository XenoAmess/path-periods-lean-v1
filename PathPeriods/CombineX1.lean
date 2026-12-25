module

public import PathPeriods.LightProof
public import PathPeriods.DataM15A32N15
public import PathPeriods.DataM15A47N15
public import PathPeriods.DataM15A62N15
public import PathPeriods.DataM15A77N15
public import PathPeriods.DataM15A92N15
public import PathPeriods.DataM15A107N15
public import PathPeriods.DataM15A122N15
public import PathPeriods.DataM15A137N15
public import PathPeriods.DataM15A152N15
public import PathPeriods.DataM15A167N15
public import PathPeriods.DataM15A182N15
public import PathPeriods.DataM15A197N14

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem part15a32s00 : Part 15 32 [false,false] :=
  @free_part 32 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a32s00)

theorem part15a32s10 : Part 15 32 [true,false] :=
  @free_part 32 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a32s10)

theorem part15a32s0 : Part 15 32 [false] :=
  @combine 15 32 [false] (by decide) part15a32s00 part15a32s10

theorem part15a32s01 : Part 15 32 [false,true] :=
  @free_part 32 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a32s01)

theorem part15a32s11 : Part 15 32 [true,true] :=
  @free_part 32 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a32s11)

theorem part15a32s1 : Part 15 32 [true] :=
  @combine 15 32 [true] (by decide) part15a32s01 part15a32s11

theorem part15a32s : Part 15 32 [] :=
  @combine 15 32 [] (by decide) part15a32s0 part15a32s1

theorem row15a32n1 : Block 15 32 1 :=
  by
    intro i hl hu
    rw [show i=32 by omega]
    exact finish part15a32s

theorem part15a33s00 : Part 15 33 [false,false] :=
  @free_part 33 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a33s00)

theorem part15a33s10 : Part 15 33 [true,false] :=
  @free_part 33 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a33s10)

theorem part15a33s0 : Part 15 33 [false] :=
  @combine 15 33 [false] (by decide) part15a33s00 part15a33s10

theorem part15a33s01 : Part 15 33 [false,true] :=
  @free_part 33 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a33s01)

theorem part15a33s11 : Part 15 33 [true,true] :=
  @free_part 33 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a33s11)

theorem part15a33s1 : Part 15 33 [true] :=
  @combine 15 33 [true] (by decide) part15a33s01 part15a33s11

theorem part15a33s : Part 15 33 [] :=
  @combine 15 33 [] (by decide) part15a33s0 part15a33s1

theorem row15a33n1 : Block 15 33 1 :=
  by
    intro i hl hu
    rw [show i=33 by omega]
    exact finish part15a33s

theorem part15a34s00 : Part 15 34 [false,false] :=
  @free_part 34 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a34s00)

theorem part15a34s10 : Part 15 34 [true,false] :=
  @free_part 34 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a34s10)

theorem part15a34s0 : Part 15 34 [false] :=
  @combine 15 34 [false] (by decide) part15a34s00 part15a34s10

theorem part15a34s01 : Part 15 34 [false,true] :=
  @free_part 34 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a34s01)

theorem part15a34s11 : Part 15 34 [true,true] :=
  @free_part 34 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a34s11)

theorem part15a34s1 : Part 15 34 [true] :=
  @combine 15 34 [true] (by decide) part15a34s01 part15a34s11

theorem part15a34s : Part 15 34 [] :=
  @combine 15 34 [] (by decide) part15a34s0 part15a34s1

theorem row15a34n1 : Block 15 34 1 :=
  by
    intro i hl hu
    rw [show i=34 by omega]
    exact finish part15a34s

theorem row15a33n2 : Block 15 33 2 :=
  @merge 15 33 1 1 row15a33n1 row15a34n1

theorem row15a32n3 : Block 15 32 3 :=
  @merge 15 32 1 2 row15a32n1 row15a33n2

theorem part15a35s00 : Part 15 35 [false,false] :=
  @free_part 35 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a35s00)

theorem part15a35s10 : Part 15 35 [true,false] :=
  @free_part 35 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a35s10)

theorem part15a35s0 : Part 15 35 [false] :=
  @combine 15 35 [false] (by decide) part15a35s00 part15a35s10

theorem part15a35s01 : Part 15 35 [false,true] :=
  @free_part 35 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a35s01)

theorem part15a35s11 : Part 15 35 [true,true] :=
  @free_part 35 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a35s11)

theorem part15a35s1 : Part 15 35 [true] :=
  @combine 15 35 [true] (by decide) part15a35s01 part15a35s11

theorem part15a35s : Part 15 35 [] :=
  @combine 15 35 [] (by decide) part15a35s0 part15a35s1

theorem row15a35n1 : Block 15 35 1 :=
  by
    intro i hl hu
    rw [show i=35 by omega]
    exact finish part15a35s

theorem part15a36s00 : Part 15 36 [false,false] :=
  @free_part 36 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a36s00)

theorem part15a36s10 : Part 15 36 [true,false] :=
  @free_part 36 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a36s10)

theorem part15a36s0 : Part 15 36 [false] :=
  @combine 15 36 [false] (by decide) part15a36s00 part15a36s10

theorem part15a36s01 : Part 15 36 [false,true] :=
  @free_part 36 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a36s01)

theorem part15a36s11 : Part 15 36 [true,true] :=
  @free_part 36 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a36s11)

theorem part15a36s1 : Part 15 36 [true] :=
  @combine 15 36 [true] (by decide) part15a36s01 part15a36s11

theorem part15a36s : Part 15 36 [] :=
  @combine 15 36 [] (by decide) part15a36s0 part15a36s1

theorem row15a36n1 : Block 15 36 1 :=
  by
    intro i hl hu
    rw [show i=36 by omega]
    exact finish part15a36s

theorem row15a35n2 : Block 15 35 2 :=
  @merge 15 35 1 1 row15a35n1 row15a36n1

theorem part15a37s00 : Part 15 37 [false,false] :=
  @free_part 37 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a37s00)

theorem part15a37s10 : Part 15 37 [true,false] :=
  @free_part 37 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a37s10)

theorem part15a37s0 : Part 15 37 [false] :=
  @combine 15 37 [false] (by decide) part15a37s00 part15a37s10

theorem part15a37s01 : Part 15 37 [false,true] :=
  @free_part 37 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a37s01)

theorem part15a37s11 : Part 15 37 [true,true] :=
  @free_part 37 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a37s11)

theorem part15a37s1 : Part 15 37 [true] :=
  @combine 15 37 [true] (by decide) part15a37s01 part15a37s11

theorem part15a37s : Part 15 37 [] :=
  @combine 15 37 [] (by decide) part15a37s0 part15a37s1

theorem row15a37n1 : Block 15 37 1 :=
  by
    intro i hl hu
    rw [show i=37 by omega]
    exact finish part15a37s

theorem part15a38s00 : Part 15 38 [false,false] :=
  @free_part 38 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a38s00)

theorem part15a38s10 : Part 15 38 [true,false] :=
  @free_part 38 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a38s10)

theorem part15a38s0 : Part 15 38 [false] :=
  @combine 15 38 [false] (by decide) part15a38s00 part15a38s10

theorem part15a38s01 : Part 15 38 [false,true] :=
  @free_part 38 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a38s01)

theorem part15a38s11 : Part 15 38 [true,true] :=
  @free_part 38 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a38s11)

theorem part15a38s1 : Part 15 38 [true] :=
  @combine 15 38 [true] (by decide) part15a38s01 part15a38s11

theorem part15a38s : Part 15 38 [] :=
  @combine 15 38 [] (by decide) part15a38s0 part15a38s1

theorem row15a38n1 : Block 15 38 1 :=
  by
    intro i hl hu
    rw [show i=38 by omega]
    exact finish part15a38s

theorem row15a37n2 : Block 15 37 2 :=
  @merge 15 37 1 1 row15a37n1 row15a38n1

theorem row15a35n4 : Block 15 35 4 :=
  @merge 15 35 2 2 row15a35n2 row15a37n2

theorem row15a32n7 : Block 15 32 7 :=
  @merge 15 32 3 4 row15a32n3 row15a35n4

theorem part15a39s00 : Part 15 39 [false,false] :=
  @free_part 39 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a39s00)

theorem part15a39s10 : Part 15 39 [true,false] :=
  @free_part 39 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a39s10)

theorem part15a39s0 : Part 15 39 [false] :=
  @combine 15 39 [false] (by decide) part15a39s00 part15a39s10

theorem part15a39s01 : Part 15 39 [false,true] :=
  @free_part 39 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a39s01)

theorem part15a39s11 : Part 15 39 [true,true] :=
  @free_part 39 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a39s11)

theorem part15a39s1 : Part 15 39 [true] :=
  @combine 15 39 [true] (by decide) part15a39s01 part15a39s11

theorem part15a39s : Part 15 39 [] :=
  @combine 15 39 [] (by decide) part15a39s0 part15a39s1

theorem row15a39n1 : Block 15 39 1 :=
  by
    intro i hl hu
    rw [show i=39 by omega]
    exact finish part15a39s

theorem part15a40s00 : Part 15 40 [false,false] :=
  @free_part 40 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a40s00)

theorem part15a40s10 : Part 15 40 [true,false] :=
  @free_part 40 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a40s10)

theorem part15a40s0 : Part 15 40 [false] :=
  @combine 15 40 [false] (by decide) part15a40s00 part15a40s10

theorem part15a40s01 : Part 15 40 [false,true] :=
  @free_part 40 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a40s01)

theorem part15a40s11 : Part 15 40 [true,true] :=
  @free_part 40 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a40s11)

theorem part15a40s1 : Part 15 40 [true] :=
  @combine 15 40 [true] (by decide) part15a40s01 part15a40s11

theorem part15a40s : Part 15 40 [] :=
  @combine 15 40 [] (by decide) part15a40s0 part15a40s1

theorem row15a40n1 : Block 15 40 1 :=
  by
    intro i hl hu
    rw [show i=40 by omega]
    exact finish part15a40s

theorem row15a39n2 : Block 15 39 2 :=
  @merge 15 39 1 1 row15a39n1 row15a40n1

theorem part15a41s00 : Part 15 41 [false,false] :=
  @free_part 41 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a41s00)

theorem part15a41s10 : Part 15 41 [true,false] :=
  @free_part 41 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a41s10)

theorem part15a41s0 : Part 15 41 [false] :=
  @combine 15 41 [false] (by decide) part15a41s00 part15a41s10

theorem part15a41s01 : Part 15 41 [false,true] :=
  @free_part 41 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a41s01)

theorem part15a41s11 : Part 15 41 [true,true] :=
  @free_part 41 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a41s11)

theorem part15a41s1 : Part 15 41 [true] :=
  @combine 15 41 [true] (by decide) part15a41s01 part15a41s11

theorem part15a41s : Part 15 41 [] :=
  @combine 15 41 [] (by decide) part15a41s0 part15a41s1

theorem row15a41n1 : Block 15 41 1 :=
  by
    intro i hl hu
    rw [show i=41 by omega]
    exact finish part15a41s

theorem part15a42s00 : Part 15 42 [false,false] :=
  @free_part 42 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a42s00)

theorem part15a42s10 : Part 15 42 [true,false] :=
  @free_part 42 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a42s10)

theorem part15a42s0 : Part 15 42 [false] :=
  @combine 15 42 [false] (by decide) part15a42s00 part15a42s10

theorem part15a42s01 : Part 15 42 [false,true] :=
  @free_part 42 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a42s01)

theorem part15a42s11 : Part 15 42 [true,true] :=
  @free_part 42 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a42s11)

theorem part15a42s1 : Part 15 42 [true] :=
  @combine 15 42 [true] (by decide) part15a42s01 part15a42s11

theorem part15a42s : Part 15 42 [] :=
  @combine 15 42 [] (by decide) part15a42s0 part15a42s1

theorem row15a42n1 : Block 15 42 1 :=
  by
    intro i hl hu
    rw [show i=42 by omega]
    exact finish part15a42s

theorem row15a41n2 : Block 15 41 2 :=
  @merge 15 41 1 1 row15a41n1 row15a42n1

theorem row15a39n4 : Block 15 39 4 :=
  @merge 15 39 2 2 row15a39n2 row15a41n2

theorem part15a43s00 : Part 15 43 [false,false] :=
  @free_part 43 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a43s00)

theorem part15a43s10 : Part 15 43 [true,false] :=
  @free_part 43 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a43s10)

theorem part15a43s0 : Part 15 43 [false] :=
  @combine 15 43 [false] (by decide) part15a43s00 part15a43s10

theorem part15a43s01 : Part 15 43 [false,true] :=
  @free_part 43 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a43s01)

theorem part15a43s11 : Part 15 43 [true,true] :=
  @free_part 43 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a43s11)

theorem part15a43s1 : Part 15 43 [true] :=
  @combine 15 43 [true] (by decide) part15a43s01 part15a43s11

theorem part15a43s : Part 15 43 [] :=
  @combine 15 43 [] (by decide) part15a43s0 part15a43s1

theorem row15a43n1 : Block 15 43 1 :=
  by
    intro i hl hu
    rw [show i=43 by omega]
    exact finish part15a43s

theorem part15a44s00 : Part 15 44 [false,false] :=
  @free_part 44 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a44s00)

theorem part15a44s10 : Part 15 44 [true,false] :=
  @free_part 44 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a44s10)

theorem part15a44s0 : Part 15 44 [false] :=
  @combine 15 44 [false] (by decide) part15a44s00 part15a44s10

theorem part15a44s01 : Part 15 44 [false,true] :=
  @free_part 44 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a44s01)

theorem part15a44s11 : Part 15 44 [true,true] :=
  @free_part 44 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a44s11)

theorem part15a44s1 : Part 15 44 [true] :=
  @combine 15 44 [true] (by decide) part15a44s01 part15a44s11

theorem part15a44s : Part 15 44 [] :=
  @combine 15 44 [] (by decide) part15a44s0 part15a44s1

theorem row15a44n1 : Block 15 44 1 :=
  by
    intro i hl hu
    rw [show i=44 by omega]
    exact finish part15a44s

theorem row15a43n2 : Block 15 43 2 :=
  @merge 15 43 1 1 row15a43n1 row15a44n1

theorem part15a45s00 : Part 15 45 [false,false] :=
  @free_part 45 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a45s00)

theorem part15a45s10 : Part 15 45 [true,false] :=
  @free_part 45 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a45s10)

theorem part15a45s0 : Part 15 45 [false] :=
  @combine 15 45 [false] (by decide) part15a45s00 part15a45s10

theorem part15a45s01 : Part 15 45 [false,true] :=
  @free_part 45 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a45s01)

theorem part15a45s11 : Part 15 45 [true,true] :=
  @free_part 45 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a45s11)

theorem part15a45s1 : Part 15 45 [true] :=
  @combine 15 45 [true] (by decide) part15a45s01 part15a45s11

theorem part15a45s : Part 15 45 [] :=
  @combine 15 45 [] (by decide) part15a45s0 part15a45s1

theorem row15a45n1 : Block 15 45 1 :=
  by
    intro i hl hu
    rw [show i=45 by omega]
    exact finish part15a45s

theorem part15a46s00 : Part 15 46 [false,false] :=
  @free_part 46 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a46s00)

theorem part15a46s10 : Part 15 46 [true,false] :=
  @free_part 46 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a46s10)

theorem part15a46s0 : Part 15 46 [false] :=
  @combine 15 46 [false] (by decide) part15a46s00 part15a46s10

theorem part15a46s01 : Part 15 46 [false,true] :=
  @free_part 46 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a46s01)

theorem part15a46s11 : Part 15 46 [true,true] :=
  @free_part 46 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a46s11)

theorem part15a46s1 : Part 15 46 [true] :=
  @combine 15 46 [true] (by decide) part15a46s01 part15a46s11

theorem part15a46s : Part 15 46 [] :=
  @combine 15 46 [] (by decide) part15a46s0 part15a46s1

theorem row15a46n1 : Block 15 46 1 :=
  by
    intro i hl hu
    rw [show i=46 by omega]
    exact finish part15a46s

theorem row15a45n2 : Block 15 45 2 :=
  @merge 15 45 1 1 row15a45n1 row15a46n1

theorem row15a43n4 : Block 15 43 4 :=
  @merge 15 43 2 2 row15a43n2 row15a45n2

theorem row15a39n8 : Block 15 39 8 :=
  @merge 15 39 4 4 row15a39n4 row15a43n4

theorem row15a32n15 : Block 15 32 15 :=
  @merge 15 32 7 8 row15a32n7 row15a39n8

theorem part15a47s00 : Part 15 47 [false,false] :=
  @free_part 47 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a47s00)

theorem part15a47s10 : Part 15 47 [true,false] :=
  @free_part 47 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a47s10)

theorem part15a47s0 : Part 15 47 [false] :=
  @combine 15 47 [false] (by decide) part15a47s00 part15a47s10

theorem part15a47s01 : Part 15 47 [false,true] :=
  @free_part 47 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a47s01)

theorem part15a47s11 : Part 15 47 [true,true] :=
  @free_part 47 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a47s11)

theorem part15a47s1 : Part 15 47 [true] :=
  @combine 15 47 [true] (by decide) part15a47s01 part15a47s11

theorem part15a47s : Part 15 47 [] :=
  @combine 15 47 [] (by decide) part15a47s0 part15a47s1

theorem row15a47n1 : Block 15 47 1 :=
  by
    intro i hl hu
    rw [show i=47 by omega]
    exact finish part15a47s

theorem part15a48s00 : Part 15 48 [false,false] :=
  @free_part 48 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a48s00)

theorem part15a48s10 : Part 15 48 [true,false] :=
  @free_part 48 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a48s10)

theorem part15a48s0 : Part 15 48 [false] :=
  @combine 15 48 [false] (by decide) part15a48s00 part15a48s10

theorem part15a48s01 : Part 15 48 [false,true] :=
  @free_part 48 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a48s01)

theorem part15a48s11 : Part 15 48 [true,true] :=
  @free_part 48 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a48s11)

theorem part15a48s1 : Part 15 48 [true] :=
  @combine 15 48 [true] (by decide) part15a48s01 part15a48s11

theorem part15a48s : Part 15 48 [] :=
  @combine 15 48 [] (by decide) part15a48s0 part15a48s1

theorem row15a48n1 : Block 15 48 1 :=
  by
    intro i hl hu
    rw [show i=48 by omega]
    exact finish part15a48s

theorem part15a49s00 : Part 15 49 [false,false] :=
  @free_part 49 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a49s00)

theorem part15a49s10 : Part 15 49 [true,false] :=
  @free_part 49 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a49s10)

theorem part15a49s0 : Part 15 49 [false] :=
  @combine 15 49 [false] (by decide) part15a49s00 part15a49s10

theorem part15a49s01 : Part 15 49 [false,true] :=
  @free_part 49 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a49s01)

theorem part15a49s11 : Part 15 49 [true,true] :=
  @free_part 49 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a49s11)

theorem part15a49s1 : Part 15 49 [true] :=
  @combine 15 49 [true] (by decide) part15a49s01 part15a49s11

theorem part15a49s : Part 15 49 [] :=
  @combine 15 49 [] (by decide) part15a49s0 part15a49s1

theorem row15a49n1 : Block 15 49 1 :=
  by
    intro i hl hu
    rw [show i=49 by omega]
    exact finish part15a49s

theorem row15a48n2 : Block 15 48 2 :=
  @merge 15 48 1 1 row15a48n1 row15a49n1

theorem row15a47n3 : Block 15 47 3 :=
  @merge 15 47 1 2 row15a47n1 row15a48n2

theorem part15a50s00 : Part 15 50 [false,false] :=
  @free_part 50 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a50s00)

theorem part15a50s10 : Part 15 50 [true,false] :=
  @free_part 50 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a50s10)

theorem part15a50s0 : Part 15 50 [false] :=
  @combine 15 50 [false] (by decide) part15a50s00 part15a50s10

theorem part15a50s01 : Part 15 50 [false,true] :=
  @free_part 50 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a50s01)

theorem part15a50s11 : Part 15 50 [true,true] :=
  @free_part 50 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a50s11)

theorem part15a50s1 : Part 15 50 [true] :=
  @combine 15 50 [true] (by decide) part15a50s01 part15a50s11

theorem part15a50s : Part 15 50 [] :=
  @combine 15 50 [] (by decide) part15a50s0 part15a50s1

theorem row15a50n1 : Block 15 50 1 :=
  by
    intro i hl hu
    rw [show i=50 by omega]
    exact finish part15a50s

theorem part15a51s00 : Part 15 51 [false,false] :=
  @free_part 51 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a51s00)

theorem part15a51s10 : Part 15 51 [true,false] :=
  @free_part 51 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a51s10)

theorem part15a51s0 : Part 15 51 [false] :=
  @combine 15 51 [false] (by decide) part15a51s00 part15a51s10

theorem part15a51s01 : Part 15 51 [false,true] :=
  @free_part 51 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a51s01)

theorem part15a51s11 : Part 15 51 [true,true] :=
  @free_part 51 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a51s11)

theorem part15a51s1 : Part 15 51 [true] :=
  @combine 15 51 [true] (by decide) part15a51s01 part15a51s11

theorem part15a51s : Part 15 51 [] :=
  @combine 15 51 [] (by decide) part15a51s0 part15a51s1

theorem row15a51n1 : Block 15 51 1 :=
  by
    intro i hl hu
    rw [show i=51 by omega]
    exact finish part15a51s

theorem row15a50n2 : Block 15 50 2 :=
  @merge 15 50 1 1 row15a50n1 row15a51n1

theorem part15a52s00 : Part 15 52 [false,false] :=
  @free_part 52 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a52s00)

theorem part15a52s10 : Part 15 52 [true,false] :=
  @free_part 52 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a52s10)

theorem part15a52s0 : Part 15 52 [false] :=
  @combine 15 52 [false] (by decide) part15a52s00 part15a52s10

theorem part15a52s01 : Part 15 52 [false,true] :=
  @free_part 52 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a52s01)

theorem part15a52s11 : Part 15 52 [true,true] :=
  @free_part 52 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a52s11)

theorem part15a52s1 : Part 15 52 [true] :=
  @combine 15 52 [true] (by decide) part15a52s01 part15a52s11

theorem part15a52s : Part 15 52 [] :=
  @combine 15 52 [] (by decide) part15a52s0 part15a52s1

theorem row15a52n1 : Block 15 52 1 :=
  by
    intro i hl hu
    rw [show i=52 by omega]
    exact finish part15a52s

theorem part15a53s00 : Part 15 53 [false,false] :=
  @free_part 53 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a53s00)

theorem part15a53s10 : Part 15 53 [true,false] :=
  @free_part 53 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a53s10)

theorem part15a53s0 : Part 15 53 [false] :=
  @combine 15 53 [false] (by decide) part15a53s00 part15a53s10

theorem part15a53s01 : Part 15 53 [false,true] :=
  @free_part 53 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a53s01)

theorem part15a53s11 : Part 15 53 [true,true] :=
  @free_part 53 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a53s11)

theorem part15a53s1 : Part 15 53 [true] :=
  @combine 15 53 [true] (by decide) part15a53s01 part15a53s11

theorem part15a53s : Part 15 53 [] :=
  @combine 15 53 [] (by decide) part15a53s0 part15a53s1

theorem row15a53n1 : Block 15 53 1 :=
  by
    intro i hl hu
    rw [show i=53 by omega]
    exact finish part15a53s

theorem row15a52n2 : Block 15 52 2 :=
  @merge 15 52 1 1 row15a52n1 row15a53n1

theorem row15a50n4 : Block 15 50 4 :=
  @merge 15 50 2 2 row15a50n2 row15a52n2

theorem row15a47n7 : Block 15 47 7 :=
  @merge 15 47 3 4 row15a47n3 row15a50n4

theorem part15a54s00 : Part 15 54 [false,false] :=
  @free_part 54 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a54s00)

theorem part15a54s10 : Part 15 54 [true,false] :=
  @free_part 54 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a54s10)

theorem part15a54s0 : Part 15 54 [false] :=
  @combine 15 54 [false] (by decide) part15a54s00 part15a54s10

theorem part15a54s01 : Part 15 54 [false,true] :=
  @free_part 54 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a54s01)

theorem part15a54s11 : Part 15 54 [true,true] :=
  @free_part 54 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a54s11)

theorem part15a54s1 : Part 15 54 [true] :=
  @combine 15 54 [true] (by decide) part15a54s01 part15a54s11

theorem part15a54s : Part 15 54 [] :=
  @combine 15 54 [] (by decide) part15a54s0 part15a54s1

theorem row15a54n1 : Block 15 54 1 :=
  by
    intro i hl hu
    rw [show i=54 by omega]
    exact finish part15a54s

theorem part15a55s00 : Part 15 55 [false,false] :=
  @free_part 55 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a55s00)

theorem part15a55s10 : Part 15 55 [true,false] :=
  @free_part 55 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a55s10)

theorem part15a55s0 : Part 15 55 [false] :=
  @combine 15 55 [false] (by decide) part15a55s00 part15a55s10

theorem part15a55s01 : Part 15 55 [false,true] :=
  @free_part 55 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a55s01)

theorem part15a55s11 : Part 15 55 [true,true] :=
  @free_part 55 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a55s11)

theorem part15a55s1 : Part 15 55 [true] :=
  @combine 15 55 [true] (by decide) part15a55s01 part15a55s11

theorem part15a55s : Part 15 55 [] :=
  @combine 15 55 [] (by decide) part15a55s0 part15a55s1

theorem row15a55n1 : Block 15 55 1 :=
  by
    intro i hl hu
    rw [show i=55 by omega]
    exact finish part15a55s

theorem row15a54n2 : Block 15 54 2 :=
  @merge 15 54 1 1 row15a54n1 row15a55n1

theorem part15a56s00 : Part 15 56 [false,false] :=
  @free_part 56 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a56s00)

theorem part15a56s10 : Part 15 56 [true,false] :=
  @free_part 56 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a56s10)

theorem part15a56s0 : Part 15 56 [false] :=
  @combine 15 56 [false] (by decide) part15a56s00 part15a56s10

theorem part15a56s01 : Part 15 56 [false,true] :=
  @free_part 56 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a56s01)

theorem part15a56s11 : Part 15 56 [true,true] :=
  @free_part 56 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a56s11)

theorem part15a56s1 : Part 15 56 [true] :=
  @combine 15 56 [true] (by decide) part15a56s01 part15a56s11

theorem part15a56s : Part 15 56 [] :=
  @combine 15 56 [] (by decide) part15a56s0 part15a56s1

theorem row15a56n1 : Block 15 56 1 :=
  by
    intro i hl hu
    rw [show i=56 by omega]
    exact finish part15a56s

theorem part15a57s00 : Part 15 57 [false,false] :=
  @free_part 57 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a57s00)

theorem part15a57s10 : Part 15 57 [true,false] :=
  @free_part 57 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a57s10)

theorem part15a57s0 : Part 15 57 [false] :=
  @combine 15 57 [false] (by decide) part15a57s00 part15a57s10

theorem part15a57s01 : Part 15 57 [false,true] :=
  @free_part 57 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a57s01)

theorem part15a57s11 : Part 15 57 [true,true] :=
  @free_part 57 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a57s11)

theorem part15a57s1 : Part 15 57 [true] :=
  @combine 15 57 [true] (by decide) part15a57s01 part15a57s11

theorem part15a57s : Part 15 57 [] :=
  @combine 15 57 [] (by decide) part15a57s0 part15a57s1

theorem row15a57n1 : Block 15 57 1 :=
  by
    intro i hl hu
    rw [show i=57 by omega]
    exact finish part15a57s

theorem row15a56n2 : Block 15 56 2 :=
  @merge 15 56 1 1 row15a56n1 row15a57n1

theorem row15a54n4 : Block 15 54 4 :=
  @merge 15 54 2 2 row15a54n2 row15a56n2

theorem part15a58s00 : Part 15 58 [false,false] :=
  @free_part 58 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a58s00)

theorem part15a58s10 : Part 15 58 [true,false] :=
  @free_part 58 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a58s10)

theorem part15a58s0 : Part 15 58 [false] :=
  @combine 15 58 [false] (by decide) part15a58s00 part15a58s10

theorem part15a58s01 : Part 15 58 [false,true] :=
  @free_part 58 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a58s01)

theorem part15a58s11 : Part 15 58 [true,true] :=
  @free_part 58 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a58s11)

theorem part15a58s1 : Part 15 58 [true] :=
  @combine 15 58 [true] (by decide) part15a58s01 part15a58s11

theorem part15a58s : Part 15 58 [] :=
  @combine 15 58 [] (by decide) part15a58s0 part15a58s1

theorem row15a58n1 : Block 15 58 1 :=
  by
    intro i hl hu
    rw [show i=58 by omega]
    exact finish part15a58s

theorem part15a59s00 : Part 15 59 [false,false] :=
  @free_part 59 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a59s00)

theorem part15a59s10 : Part 15 59 [true,false] :=
  @free_part 59 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a59s10)

theorem part15a59s0 : Part 15 59 [false] :=
  @combine 15 59 [false] (by decide) part15a59s00 part15a59s10

theorem part15a59s01 : Part 15 59 [false,true] :=
  @free_part 59 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a59s01)

theorem part15a59s11 : Part 15 59 [true,true] :=
  @free_part 59 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a59s11)

theorem part15a59s1 : Part 15 59 [true] :=
  @combine 15 59 [true] (by decide) part15a59s01 part15a59s11

theorem part15a59s : Part 15 59 [] :=
  @combine 15 59 [] (by decide) part15a59s0 part15a59s1

theorem row15a59n1 : Block 15 59 1 :=
  by
    intro i hl hu
    rw [show i=59 by omega]
    exact finish part15a59s

theorem row15a58n2 : Block 15 58 2 :=
  @merge 15 58 1 1 row15a58n1 row15a59n1

theorem part15a60s00 : Part 15 60 [false,false] :=
  @free_part 60 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a60s00)

theorem part15a60s10 : Part 15 60 [true,false] :=
  @free_part 60 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a60s10)

theorem part15a60s0 : Part 15 60 [false] :=
  @combine 15 60 [false] (by decide) part15a60s00 part15a60s10

theorem part15a60s01 : Part 15 60 [false,true] :=
  @free_part 60 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a60s01)

theorem part15a60s11 : Part 15 60 [true,true] :=
  @free_part 60 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a60s11)

theorem part15a60s1 : Part 15 60 [true] :=
  @combine 15 60 [true] (by decide) part15a60s01 part15a60s11

theorem part15a60s : Part 15 60 [] :=
  @combine 15 60 [] (by decide) part15a60s0 part15a60s1

theorem row15a60n1 : Block 15 60 1 :=
  by
    intro i hl hu
    rw [show i=60 by omega]
    exact finish part15a60s

theorem part15a61s00 : Part 15 61 [false,false] :=
  @free_part 61 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a61s00)

theorem part15a61s10 : Part 15 61 [true,false] :=
  @free_part 61 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a61s10)

theorem part15a61s0 : Part 15 61 [false] :=
  @combine 15 61 [false] (by decide) part15a61s00 part15a61s10

theorem part15a61s01 : Part 15 61 [false,true] :=
  @free_part 61 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a61s01)

theorem part15a61s11 : Part 15 61 [true,true] :=
  @free_part 61 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a61s11)

theorem part15a61s1 : Part 15 61 [true] :=
  @combine 15 61 [true] (by decide) part15a61s01 part15a61s11

theorem part15a61s : Part 15 61 [] :=
  @combine 15 61 [] (by decide) part15a61s0 part15a61s1

theorem row15a61n1 : Block 15 61 1 :=
  by
    intro i hl hu
    rw [show i=61 by omega]
    exact finish part15a61s

theorem row15a60n2 : Block 15 60 2 :=
  @merge 15 60 1 1 row15a60n1 row15a61n1

theorem row15a58n4 : Block 15 58 4 :=
  @merge 15 58 2 2 row15a58n2 row15a60n2

theorem row15a54n8 : Block 15 54 8 :=
  @merge 15 54 4 4 row15a54n4 row15a58n4

theorem row15a47n15 : Block 15 47 15 :=
  @merge 15 47 7 8 row15a47n7 row15a54n8

theorem part15a62s00 : Part 15 62 [false,false] :=
  @free_part 62 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a62s00)

theorem part15a62s10 : Part 15 62 [true,false] :=
  @free_part 62 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a62s10)

theorem part15a62s0 : Part 15 62 [false] :=
  @combine 15 62 [false] (by decide) part15a62s00 part15a62s10

theorem part15a62s01 : Part 15 62 [false,true] :=
  @free_part 62 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a62s01)

theorem part15a62s11 : Part 15 62 [true,true] :=
  @free_part 62 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a62s11)

theorem part15a62s1 : Part 15 62 [true] :=
  @combine 15 62 [true] (by decide) part15a62s01 part15a62s11

theorem part15a62s : Part 15 62 [] :=
  @combine 15 62 [] (by decide) part15a62s0 part15a62s1

theorem row15a62n1 : Block 15 62 1 :=
  by
    intro i hl hu
    rw [show i=62 by omega]
    exact finish part15a62s

theorem part15a63s00 : Part 15 63 [false,false] :=
  @free_part 63 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a63s00)

theorem part15a63s10 : Part 15 63 [true,false] :=
  @free_part 63 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a63s10)

theorem part15a63s0 : Part 15 63 [false] :=
  @combine 15 63 [false] (by decide) part15a63s00 part15a63s10

theorem part15a63s01 : Part 15 63 [false,true] :=
  @free_part 63 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a63s01)

theorem part15a63s11 : Part 15 63 [true,true] :=
  @free_part 63 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a63s11)

theorem part15a63s1 : Part 15 63 [true] :=
  @combine 15 63 [true] (by decide) part15a63s01 part15a63s11

theorem part15a63s : Part 15 63 [] :=
  @combine 15 63 [] (by decide) part15a63s0 part15a63s1

theorem row15a63n1 : Block 15 63 1 :=
  by
    intro i hl hu
    rw [show i=63 by omega]
    exact finish part15a63s

theorem part15a64s00 : Part 15 64 [false,false] :=
  @free_part 64 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a64s00)

theorem part15a64s10 : Part 15 64 [true,false] :=
  @free_part 64 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a64s10)

theorem part15a64s0 : Part 15 64 [false] :=
  @combine 15 64 [false] (by decide) part15a64s00 part15a64s10

theorem part15a64s01 : Part 15 64 [false,true] :=
  @free_part 64 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a64s01)

theorem part15a64s11 : Part 15 64 [true,true] :=
  @free_part 64 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a64s11)

theorem part15a64s1 : Part 15 64 [true] :=
  @combine 15 64 [true] (by decide) part15a64s01 part15a64s11

theorem part15a64s : Part 15 64 [] :=
  @combine 15 64 [] (by decide) part15a64s0 part15a64s1

theorem row15a64n1 : Block 15 64 1 :=
  by
    intro i hl hu
    rw [show i=64 by omega]
    exact finish part15a64s

theorem row15a63n2 : Block 15 63 2 :=
  @merge 15 63 1 1 row15a63n1 row15a64n1

theorem row15a62n3 : Block 15 62 3 :=
  @merge 15 62 1 2 row15a62n1 row15a63n2

theorem part15a65s00 : Part 15 65 [false,false] :=
  @free_part 65 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a65s00)

theorem part15a65s10 : Part 15 65 [true,false] :=
  @free_part 65 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a65s10)

theorem part15a65s0 : Part 15 65 [false] :=
  @combine 15 65 [false] (by decide) part15a65s00 part15a65s10

theorem part15a65s01 : Part 15 65 [false,true] :=
  @free_part 65 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a65s01)

theorem part15a65s11 : Part 15 65 [true,true] :=
  @free_part 65 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a65s11)

theorem part15a65s1 : Part 15 65 [true] :=
  @combine 15 65 [true] (by decide) part15a65s01 part15a65s11

theorem part15a65s : Part 15 65 [] :=
  @combine 15 65 [] (by decide) part15a65s0 part15a65s1

theorem row15a65n1 : Block 15 65 1 :=
  by
    intro i hl hu
    rw [show i=65 by omega]
    exact finish part15a65s

theorem part15a66s00 : Part 15 66 [false,false] :=
  @free_part 66 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a66s00)

theorem part15a66s10 : Part 15 66 [true,false] :=
  @free_part 66 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a66s10)

theorem part15a66s0 : Part 15 66 [false] :=
  @combine 15 66 [false] (by decide) part15a66s00 part15a66s10

theorem part15a66s01 : Part 15 66 [false,true] :=
  @free_part 66 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a66s01)

theorem part15a66s11 : Part 15 66 [true,true] :=
  @free_part 66 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a66s11)

theorem part15a66s1 : Part 15 66 [true] :=
  @combine 15 66 [true] (by decide) part15a66s01 part15a66s11

theorem part15a66s : Part 15 66 [] :=
  @combine 15 66 [] (by decide) part15a66s0 part15a66s1

theorem row15a66n1 : Block 15 66 1 :=
  by
    intro i hl hu
    rw [show i=66 by omega]
    exact finish part15a66s

theorem row15a65n2 : Block 15 65 2 :=
  @merge 15 65 1 1 row15a65n1 row15a66n1

theorem part15a67s00 : Part 15 67 [false,false] :=
  @free_part 67 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a67s00)

theorem part15a67s10 : Part 15 67 [true,false] :=
  @free_part 67 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a67s10)

theorem part15a67s0 : Part 15 67 [false] :=
  @combine 15 67 [false] (by decide) part15a67s00 part15a67s10

theorem part15a67s01 : Part 15 67 [false,true] :=
  @free_part 67 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a67s01)

theorem part15a67s11 : Part 15 67 [true,true] :=
  @free_part 67 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a67s11)

theorem part15a67s1 : Part 15 67 [true] :=
  @combine 15 67 [true] (by decide) part15a67s01 part15a67s11

theorem part15a67s : Part 15 67 [] :=
  @combine 15 67 [] (by decide) part15a67s0 part15a67s1

theorem row15a67n1 : Block 15 67 1 :=
  by
    intro i hl hu
    rw [show i=67 by omega]
    exact finish part15a67s

theorem part15a68s00 : Part 15 68 [false,false] :=
  @free_part 68 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a68s00)

theorem part15a68s10 : Part 15 68 [true,false] :=
  @free_part 68 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a68s10)

theorem part15a68s0 : Part 15 68 [false] :=
  @combine 15 68 [false] (by decide) part15a68s00 part15a68s10

theorem part15a68s01 : Part 15 68 [false,true] :=
  @free_part 68 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a68s01)

theorem part15a68s11 : Part 15 68 [true,true] :=
  @free_part 68 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a68s11)

theorem part15a68s1 : Part 15 68 [true] :=
  @combine 15 68 [true] (by decide) part15a68s01 part15a68s11

theorem part15a68s : Part 15 68 [] :=
  @combine 15 68 [] (by decide) part15a68s0 part15a68s1

theorem row15a68n1 : Block 15 68 1 :=
  by
    intro i hl hu
    rw [show i=68 by omega]
    exact finish part15a68s

theorem row15a67n2 : Block 15 67 2 :=
  @merge 15 67 1 1 row15a67n1 row15a68n1

theorem row15a65n4 : Block 15 65 4 :=
  @merge 15 65 2 2 row15a65n2 row15a67n2

theorem row15a62n7 : Block 15 62 7 :=
  @merge 15 62 3 4 row15a62n3 row15a65n4

theorem part15a69s00 : Part 15 69 [false,false] :=
  @free_part 69 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a69s00)

theorem part15a69s10 : Part 15 69 [true,false] :=
  @free_part 69 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a69s10)

theorem part15a69s0 : Part 15 69 [false] :=
  @combine 15 69 [false] (by decide) part15a69s00 part15a69s10

theorem part15a69s01 : Part 15 69 [false,true] :=
  @free_part 69 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a69s01)

theorem part15a69s11 : Part 15 69 [true,true] :=
  @free_part 69 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a69s11)

theorem part15a69s1 : Part 15 69 [true] :=
  @combine 15 69 [true] (by decide) part15a69s01 part15a69s11

theorem part15a69s : Part 15 69 [] :=
  @combine 15 69 [] (by decide) part15a69s0 part15a69s1

theorem row15a69n1 : Block 15 69 1 :=
  by
    intro i hl hu
    rw [show i=69 by omega]
    exact finish part15a69s

theorem part15a70s00 : Part 15 70 [false,false] :=
  @free_part 70 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a70s00)

theorem part15a70s10 : Part 15 70 [true,false] :=
  @free_part 70 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a70s10)

theorem part15a70s0 : Part 15 70 [false] :=
  @combine 15 70 [false] (by decide) part15a70s00 part15a70s10

theorem part15a70s01 : Part 15 70 [false,true] :=
  @free_part 70 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a70s01)

theorem part15a70s11 : Part 15 70 [true,true] :=
  @free_part 70 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a70s11)

theorem part15a70s1 : Part 15 70 [true] :=
  @combine 15 70 [true] (by decide) part15a70s01 part15a70s11

theorem part15a70s : Part 15 70 [] :=
  @combine 15 70 [] (by decide) part15a70s0 part15a70s1

theorem row15a70n1 : Block 15 70 1 :=
  by
    intro i hl hu
    rw [show i=70 by omega]
    exact finish part15a70s

theorem row15a69n2 : Block 15 69 2 :=
  @merge 15 69 1 1 row15a69n1 row15a70n1

theorem part15a71s00 : Part 15 71 [false,false] :=
  @free_part 71 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a71s00)

theorem part15a71s10 : Part 15 71 [true,false] :=
  @free_part 71 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a71s10)

theorem part15a71s0 : Part 15 71 [false] :=
  @combine 15 71 [false] (by decide) part15a71s00 part15a71s10

theorem part15a71s01 : Part 15 71 [false,true] :=
  @free_part 71 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a71s01)

theorem part15a71s11 : Part 15 71 [true,true] :=
  @free_part 71 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a71s11)

theorem part15a71s1 : Part 15 71 [true] :=
  @combine 15 71 [true] (by decide) part15a71s01 part15a71s11

theorem part15a71s : Part 15 71 [] :=
  @combine 15 71 [] (by decide) part15a71s0 part15a71s1

theorem row15a71n1 : Block 15 71 1 :=
  by
    intro i hl hu
    rw [show i=71 by omega]
    exact finish part15a71s

theorem part15a72s00 : Part 15 72 [false,false] :=
  @free_part 72 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a72s00)

theorem part15a72s10 : Part 15 72 [true,false] :=
  @free_part 72 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a72s10)

theorem part15a72s0 : Part 15 72 [false] :=
  @combine 15 72 [false] (by decide) part15a72s00 part15a72s10

theorem part15a72s01 : Part 15 72 [false,true] :=
  @free_part 72 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a72s01)

theorem part15a72s11 : Part 15 72 [true,true] :=
  @free_part 72 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a72s11)

theorem part15a72s1 : Part 15 72 [true] :=
  @combine 15 72 [true] (by decide) part15a72s01 part15a72s11

theorem part15a72s : Part 15 72 [] :=
  @combine 15 72 [] (by decide) part15a72s0 part15a72s1

theorem row15a72n1 : Block 15 72 1 :=
  by
    intro i hl hu
    rw [show i=72 by omega]
    exact finish part15a72s

theorem row15a71n2 : Block 15 71 2 :=
  @merge 15 71 1 1 row15a71n1 row15a72n1

theorem row15a69n4 : Block 15 69 4 :=
  @merge 15 69 2 2 row15a69n2 row15a71n2

theorem part15a73s00 : Part 15 73 [false,false] :=
  @free_part 73 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a73s00)

theorem part15a73s10 : Part 15 73 [true,false] :=
  @free_part 73 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a73s10)

theorem part15a73s0 : Part 15 73 [false] :=
  @combine 15 73 [false] (by decide) part15a73s00 part15a73s10

theorem part15a73s01 : Part 15 73 [false,true] :=
  @free_part 73 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a73s01)

theorem part15a73s11 : Part 15 73 [true,true] :=
  @free_part 73 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a73s11)

theorem part15a73s1 : Part 15 73 [true] :=
  @combine 15 73 [true] (by decide) part15a73s01 part15a73s11

theorem part15a73s : Part 15 73 [] :=
  @combine 15 73 [] (by decide) part15a73s0 part15a73s1

theorem row15a73n1 : Block 15 73 1 :=
  by
    intro i hl hu
    rw [show i=73 by omega]
    exact finish part15a73s

theorem part15a74s00 : Part 15 74 [false,false] :=
  @free_part 74 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a74s00)

theorem part15a74s10 : Part 15 74 [true,false] :=
  @free_part 74 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a74s10)

theorem part15a74s0 : Part 15 74 [false] :=
  @combine 15 74 [false] (by decide) part15a74s00 part15a74s10

theorem part15a74s01 : Part 15 74 [false,true] :=
  @free_part 74 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a74s01)

theorem part15a74s11 : Part 15 74 [true,true] :=
  @free_part 74 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a74s11)

theorem part15a74s1 : Part 15 74 [true] :=
  @combine 15 74 [true] (by decide) part15a74s01 part15a74s11

theorem part15a74s : Part 15 74 [] :=
  @combine 15 74 [] (by decide) part15a74s0 part15a74s1

theorem row15a74n1 : Block 15 74 1 :=
  by
    intro i hl hu
    rw [show i=74 by omega]
    exact finish part15a74s

theorem row15a73n2 : Block 15 73 2 :=
  @merge 15 73 1 1 row15a73n1 row15a74n1

theorem part15a75s00 : Part 15 75 [false,false] :=
  @free_part 75 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a75s00)

theorem part15a75s10 : Part 15 75 [true,false] :=
  @free_part 75 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a75s10)

theorem part15a75s0 : Part 15 75 [false] :=
  @combine 15 75 [false] (by decide) part15a75s00 part15a75s10

theorem part15a75s01 : Part 15 75 [false,true] :=
  @free_part 75 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a75s01)

theorem part15a75s11 : Part 15 75 [true,true] :=
  @free_part 75 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a75s11)

theorem part15a75s1 : Part 15 75 [true] :=
  @combine 15 75 [true] (by decide) part15a75s01 part15a75s11

theorem part15a75s : Part 15 75 [] :=
  @combine 15 75 [] (by decide) part15a75s0 part15a75s1

theorem row15a75n1 : Block 15 75 1 :=
  by
    intro i hl hu
    rw [show i=75 by omega]
    exact finish part15a75s

theorem part15a76s00 : Part 15 76 [false,false] :=
  @free_part 76 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a76s00)

theorem part15a76s10 : Part 15 76 [true,false] :=
  @free_part 76 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a76s10)

theorem part15a76s0 : Part 15 76 [false] :=
  @combine 15 76 [false] (by decide) part15a76s00 part15a76s10

theorem part15a76s01 : Part 15 76 [false,true] :=
  @free_part 76 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a76s01)

theorem part15a76s11 : Part 15 76 [true,true] :=
  @free_part 76 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a76s11)

theorem part15a76s1 : Part 15 76 [true] :=
  @combine 15 76 [true] (by decide) part15a76s01 part15a76s11

theorem part15a76s : Part 15 76 [] :=
  @combine 15 76 [] (by decide) part15a76s0 part15a76s1

theorem row15a76n1 : Block 15 76 1 :=
  by
    intro i hl hu
    rw [show i=76 by omega]
    exact finish part15a76s

theorem row15a75n2 : Block 15 75 2 :=
  @merge 15 75 1 1 row15a75n1 row15a76n1

theorem row15a73n4 : Block 15 73 4 :=
  @merge 15 73 2 2 row15a73n2 row15a75n2

theorem row15a69n8 : Block 15 69 8 :=
  @merge 15 69 4 4 row15a69n4 row15a73n4

theorem row15a62n15 : Block 15 62 15 :=
  @merge 15 62 7 8 row15a62n7 row15a69n8

theorem part15a77s00 : Part 15 77 [false,false] :=
  @free_part 77 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a77s00)

theorem part15a77s10 : Part 15 77 [true,false] :=
  @free_part 77 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a77s10)

theorem part15a77s0 : Part 15 77 [false] :=
  @combine 15 77 [false] (by decide) part15a77s00 part15a77s10

theorem part15a77s01 : Part 15 77 [false,true] :=
  @free_part 77 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a77s01)

theorem part15a77s11 : Part 15 77 [true,true] :=
  @free_part 77 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a77s11)

theorem part15a77s1 : Part 15 77 [true] :=
  @combine 15 77 [true] (by decide) part15a77s01 part15a77s11

theorem part15a77s : Part 15 77 [] :=
  @combine 15 77 [] (by decide) part15a77s0 part15a77s1

theorem row15a77n1 : Block 15 77 1 :=
  by
    intro i hl hu
    rw [show i=77 by omega]
    exact finish part15a77s

theorem part15a78s00 : Part 15 78 [false,false] :=
  @free_part 78 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a78s00)

theorem part15a78s10 : Part 15 78 [true,false] :=
  @free_part 78 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a78s10)

theorem part15a78s0 : Part 15 78 [false] :=
  @combine 15 78 [false] (by decide) part15a78s00 part15a78s10

theorem part15a78s01 : Part 15 78 [false,true] :=
  @free_part 78 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a78s01)

theorem part15a78s11 : Part 15 78 [true,true] :=
  @free_part 78 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a78s11)

theorem part15a78s1 : Part 15 78 [true] :=
  @combine 15 78 [true] (by decide) part15a78s01 part15a78s11

theorem part15a78s : Part 15 78 [] :=
  @combine 15 78 [] (by decide) part15a78s0 part15a78s1

theorem row15a78n1 : Block 15 78 1 :=
  by
    intro i hl hu
    rw [show i=78 by omega]
    exact finish part15a78s

theorem part15a79s00 : Part 15 79 [false,false] :=
  @free_part 79 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a79s00)

theorem part15a79s10 : Part 15 79 [true,false] :=
  @free_part 79 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a79s10)

theorem part15a79s0 : Part 15 79 [false] :=
  @combine 15 79 [false] (by decide) part15a79s00 part15a79s10

theorem part15a79s01 : Part 15 79 [false,true] :=
  @free_part 79 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a79s01)

theorem part15a79s11 : Part 15 79 [true,true] :=
  @free_part 79 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a79s11)

theorem part15a79s1 : Part 15 79 [true] :=
  @combine 15 79 [true] (by decide) part15a79s01 part15a79s11

theorem part15a79s : Part 15 79 [] :=
  @combine 15 79 [] (by decide) part15a79s0 part15a79s1

theorem row15a79n1 : Block 15 79 1 :=
  by
    intro i hl hu
    rw [show i=79 by omega]
    exact finish part15a79s

theorem row15a78n2 : Block 15 78 2 :=
  @merge 15 78 1 1 row15a78n1 row15a79n1

theorem row15a77n3 : Block 15 77 3 :=
  @merge 15 77 1 2 row15a77n1 row15a78n2

theorem part15a80s00 : Part 15 80 [false,false] :=
  @free_part 80 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a80s00)

theorem part15a80s10 : Part 15 80 [true,false] :=
  @free_part 80 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a80s10)

theorem part15a80s0 : Part 15 80 [false] :=
  @combine 15 80 [false] (by decide) part15a80s00 part15a80s10

theorem part15a80s01 : Part 15 80 [false,true] :=
  @free_part 80 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a80s01)

theorem part15a80s11 : Part 15 80 [true,true] :=
  @free_part 80 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a80s11)

theorem part15a80s1 : Part 15 80 [true] :=
  @combine 15 80 [true] (by decide) part15a80s01 part15a80s11

theorem part15a80s : Part 15 80 [] :=
  @combine 15 80 [] (by decide) part15a80s0 part15a80s1

theorem row15a80n1 : Block 15 80 1 :=
  by
    intro i hl hu
    rw [show i=80 by omega]
    exact finish part15a80s

theorem part15a81s00 : Part 15 81 [false,false] :=
  @free_part 81 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a81s00)

theorem part15a81s10 : Part 15 81 [true,false] :=
  @free_part 81 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a81s10)

theorem part15a81s0 : Part 15 81 [false] :=
  @combine 15 81 [false] (by decide) part15a81s00 part15a81s10

theorem part15a81s01 : Part 15 81 [false,true] :=
  @free_part 81 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a81s01)

theorem part15a81s11 : Part 15 81 [true,true] :=
  @free_part 81 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a81s11)

theorem part15a81s1 : Part 15 81 [true] :=
  @combine 15 81 [true] (by decide) part15a81s01 part15a81s11

theorem part15a81s : Part 15 81 [] :=
  @combine 15 81 [] (by decide) part15a81s0 part15a81s1

theorem row15a81n1 : Block 15 81 1 :=
  by
    intro i hl hu
    rw [show i=81 by omega]
    exact finish part15a81s

theorem row15a80n2 : Block 15 80 2 :=
  @merge 15 80 1 1 row15a80n1 row15a81n1

theorem part15a82s00 : Part 15 82 [false,false] :=
  @free_part 82 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a82s00)

theorem part15a82s10 : Part 15 82 [true,false] :=
  @free_part 82 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a82s10)

theorem part15a82s0 : Part 15 82 [false] :=
  @combine 15 82 [false] (by decide) part15a82s00 part15a82s10

theorem part15a82s01 : Part 15 82 [false,true] :=
  @free_part 82 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a82s01)

theorem part15a82s11 : Part 15 82 [true,true] :=
  @free_part 82 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a82s11)

theorem part15a82s1 : Part 15 82 [true] :=
  @combine 15 82 [true] (by decide) part15a82s01 part15a82s11

theorem part15a82s : Part 15 82 [] :=
  @combine 15 82 [] (by decide) part15a82s0 part15a82s1

theorem row15a82n1 : Block 15 82 1 :=
  by
    intro i hl hu
    rw [show i=82 by omega]
    exact finish part15a82s

theorem part15a83s00 : Part 15 83 [false,false] :=
  @free_part 83 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a83s00)

theorem part15a83s10 : Part 15 83 [true,false] :=
  @free_part 83 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a83s10)

theorem part15a83s0 : Part 15 83 [false] :=
  @combine 15 83 [false] (by decide) part15a83s00 part15a83s10

theorem part15a83s01 : Part 15 83 [false,true] :=
  @free_part 83 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a83s01)

theorem part15a83s11 : Part 15 83 [true,true] :=
  @free_part 83 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a83s11)

theorem part15a83s1 : Part 15 83 [true] :=
  @combine 15 83 [true] (by decide) part15a83s01 part15a83s11

theorem part15a83s : Part 15 83 [] :=
  @combine 15 83 [] (by decide) part15a83s0 part15a83s1

theorem row15a83n1 : Block 15 83 1 :=
  by
    intro i hl hu
    rw [show i=83 by omega]
    exact finish part15a83s

theorem row15a82n2 : Block 15 82 2 :=
  @merge 15 82 1 1 row15a82n1 row15a83n1

theorem row15a80n4 : Block 15 80 4 :=
  @merge 15 80 2 2 row15a80n2 row15a82n2

theorem row15a77n7 : Block 15 77 7 :=
  @merge 15 77 3 4 row15a77n3 row15a80n4

theorem part15a84s00 : Part 15 84 [false,false] :=
  @free_part 84 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a84s00)

theorem part15a84s10 : Part 15 84 [true,false] :=
  @free_part 84 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a84s10)

theorem part15a84s0 : Part 15 84 [false] :=
  @combine 15 84 [false] (by decide) part15a84s00 part15a84s10

theorem part15a84s01 : Part 15 84 [false,true] :=
  @free_part 84 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a84s01)

theorem part15a84s11 : Part 15 84 [true,true] :=
  @free_part 84 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a84s11)

theorem part15a84s1 : Part 15 84 [true] :=
  @combine 15 84 [true] (by decide) part15a84s01 part15a84s11

theorem part15a84s : Part 15 84 [] :=
  @combine 15 84 [] (by decide) part15a84s0 part15a84s1

theorem row15a84n1 : Block 15 84 1 :=
  by
    intro i hl hu
    rw [show i=84 by omega]
    exact finish part15a84s

theorem part15a85s00 : Part 15 85 [false,false] :=
  @free_part 85 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a85s00)

theorem part15a85s10 : Part 15 85 [true,false] :=
  @free_part 85 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a85s10)

theorem part15a85s0 : Part 15 85 [false] :=
  @combine 15 85 [false] (by decide) part15a85s00 part15a85s10

theorem part15a85s01 : Part 15 85 [false,true] :=
  @free_part 85 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a85s01)

theorem part15a85s11 : Part 15 85 [true,true] :=
  @free_part 85 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a85s11)

theorem part15a85s1 : Part 15 85 [true] :=
  @combine 15 85 [true] (by decide) part15a85s01 part15a85s11

theorem part15a85s : Part 15 85 [] :=
  @combine 15 85 [] (by decide) part15a85s0 part15a85s1

theorem row15a85n1 : Block 15 85 1 :=
  by
    intro i hl hu
    rw [show i=85 by omega]
    exact finish part15a85s

theorem row15a84n2 : Block 15 84 2 :=
  @merge 15 84 1 1 row15a84n1 row15a85n1

theorem part15a86s00 : Part 15 86 [false,false] :=
  @free_part 86 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a86s00)

theorem part15a86s10 : Part 15 86 [true,false] :=
  @free_part 86 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a86s10)

theorem part15a86s0 : Part 15 86 [false] :=
  @combine 15 86 [false] (by decide) part15a86s00 part15a86s10

theorem part15a86s01 : Part 15 86 [false,true] :=
  @free_part 86 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a86s01)

theorem part15a86s11 : Part 15 86 [true,true] :=
  @free_part 86 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a86s11)

theorem part15a86s1 : Part 15 86 [true] :=
  @combine 15 86 [true] (by decide) part15a86s01 part15a86s11

theorem part15a86s : Part 15 86 [] :=
  @combine 15 86 [] (by decide) part15a86s0 part15a86s1

theorem row15a86n1 : Block 15 86 1 :=
  by
    intro i hl hu
    rw [show i=86 by omega]
    exact finish part15a86s

theorem part15a87s00 : Part 15 87 [false,false] :=
  @free_part 87 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a87s00)

theorem part15a87s10 : Part 15 87 [true,false] :=
  @free_part 87 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a87s10)

theorem part15a87s0 : Part 15 87 [false] :=
  @combine 15 87 [false] (by decide) part15a87s00 part15a87s10

theorem part15a87s01 : Part 15 87 [false,true] :=
  @free_part 87 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a87s01)

theorem part15a87s11 : Part 15 87 [true,true] :=
  @free_part 87 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a87s11)

theorem part15a87s1 : Part 15 87 [true] :=
  @combine 15 87 [true] (by decide) part15a87s01 part15a87s11

theorem part15a87s : Part 15 87 [] :=
  @combine 15 87 [] (by decide) part15a87s0 part15a87s1

theorem row15a87n1 : Block 15 87 1 :=
  by
    intro i hl hu
    rw [show i=87 by omega]
    exact finish part15a87s

theorem row15a86n2 : Block 15 86 2 :=
  @merge 15 86 1 1 row15a86n1 row15a87n1

theorem row15a84n4 : Block 15 84 4 :=
  @merge 15 84 2 2 row15a84n2 row15a86n2

theorem part15a88s00 : Part 15 88 [false,false] :=
  @free_part 88 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a88s00)

theorem part15a88s10 : Part 15 88 [true,false] :=
  @free_part 88 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a88s10)

theorem part15a88s0 : Part 15 88 [false] :=
  @combine 15 88 [false] (by decide) part15a88s00 part15a88s10

theorem part15a88s01 : Part 15 88 [false,true] :=
  @free_part 88 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a88s01)

theorem part15a88s11 : Part 15 88 [true,true] :=
  @free_part 88 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a88s11)

theorem part15a88s1 : Part 15 88 [true] :=
  @combine 15 88 [true] (by decide) part15a88s01 part15a88s11

theorem part15a88s : Part 15 88 [] :=
  @combine 15 88 [] (by decide) part15a88s0 part15a88s1

theorem row15a88n1 : Block 15 88 1 :=
  by
    intro i hl hu
    rw [show i=88 by omega]
    exact finish part15a88s

theorem part15a89s00 : Part 15 89 [false,false] :=
  @free_part 89 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a89s00)

theorem part15a89s10 : Part 15 89 [true,false] :=
  @free_part 89 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a89s10)

theorem part15a89s0 : Part 15 89 [false] :=
  @combine 15 89 [false] (by decide) part15a89s00 part15a89s10

theorem part15a89s01 : Part 15 89 [false,true] :=
  @free_part 89 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a89s01)

theorem part15a89s11 : Part 15 89 [true,true] :=
  @free_part 89 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a89s11)

theorem part15a89s1 : Part 15 89 [true] :=
  @combine 15 89 [true] (by decide) part15a89s01 part15a89s11

theorem part15a89s : Part 15 89 [] :=
  @combine 15 89 [] (by decide) part15a89s0 part15a89s1

theorem row15a89n1 : Block 15 89 1 :=
  by
    intro i hl hu
    rw [show i=89 by omega]
    exact finish part15a89s

theorem row15a88n2 : Block 15 88 2 :=
  @merge 15 88 1 1 row15a88n1 row15a89n1

theorem part15a90s00 : Part 15 90 [false,false] :=
  @free_part 90 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a90s00)

theorem part15a90s10 : Part 15 90 [true,false] :=
  @free_part 90 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a90s10)

theorem part15a90s0 : Part 15 90 [false] :=
  @combine 15 90 [false] (by decide) part15a90s00 part15a90s10

theorem part15a90s01 : Part 15 90 [false,true] :=
  @free_part 90 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a90s01)

theorem part15a90s11 : Part 15 90 [true,true] :=
  @free_part 90 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a90s11)

theorem part15a90s1 : Part 15 90 [true] :=
  @combine 15 90 [true] (by decide) part15a90s01 part15a90s11

theorem part15a90s : Part 15 90 [] :=
  @combine 15 90 [] (by decide) part15a90s0 part15a90s1

theorem row15a90n1 : Block 15 90 1 :=
  by
    intro i hl hu
    rw [show i=90 by omega]
    exact finish part15a90s

theorem part15a91s00 : Part 15 91 [false,false] :=
  @free_part 91 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a91s00)

theorem part15a91s10 : Part 15 91 [true,false] :=
  @free_part 91 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a91s10)

theorem part15a91s0 : Part 15 91 [false] :=
  @combine 15 91 [false] (by decide) part15a91s00 part15a91s10

theorem part15a91s01 : Part 15 91 [false,true] :=
  @free_part 91 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a91s01)

theorem part15a91s11 : Part 15 91 [true,true] :=
  @free_part 91 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a91s11)

theorem part15a91s1 : Part 15 91 [true] :=
  @combine 15 91 [true] (by decide) part15a91s01 part15a91s11

theorem part15a91s : Part 15 91 [] :=
  @combine 15 91 [] (by decide) part15a91s0 part15a91s1

theorem row15a91n1 : Block 15 91 1 :=
  by
    intro i hl hu
    rw [show i=91 by omega]
    exact finish part15a91s

theorem row15a90n2 : Block 15 90 2 :=
  @merge 15 90 1 1 row15a90n1 row15a91n1

theorem row15a88n4 : Block 15 88 4 :=
  @merge 15 88 2 2 row15a88n2 row15a90n2

theorem row15a84n8 : Block 15 84 8 :=
  @merge 15 84 4 4 row15a84n4 row15a88n4

theorem row15a77n15 : Block 15 77 15 :=
  @merge 15 77 7 8 row15a77n7 row15a84n8

theorem part15a92s00 : Part 15 92 [false,false] :=
  @free_part 92 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a92s00)

theorem part15a92s10 : Part 15 92 [true,false] :=
  @free_part 92 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a92s10)

theorem part15a92s0 : Part 15 92 [false] :=
  @combine 15 92 [false] (by decide) part15a92s00 part15a92s10

theorem part15a92s01 : Part 15 92 [false,true] :=
  @free_part 92 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a92s01)

theorem part15a92s11 : Part 15 92 [true,true] :=
  @free_part 92 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a92s11)

theorem part15a92s1 : Part 15 92 [true] :=
  @combine 15 92 [true] (by decide) part15a92s01 part15a92s11

theorem part15a92s : Part 15 92 [] :=
  @combine 15 92 [] (by decide) part15a92s0 part15a92s1

theorem row15a92n1 : Block 15 92 1 :=
  by
    intro i hl hu
    rw [show i=92 by omega]
    exact finish part15a92s

theorem part15a93s00 : Part 15 93 [false,false] :=
  @free_part 93 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a93s00)

theorem part15a93s10 : Part 15 93 [true,false] :=
  @free_part 93 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a93s10)

theorem part15a93s0 : Part 15 93 [false] :=
  @combine 15 93 [false] (by decide) part15a93s00 part15a93s10

theorem part15a93s01 : Part 15 93 [false,true] :=
  @free_part 93 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a93s01)

theorem part15a93s11 : Part 15 93 [true,true] :=
  @free_part 93 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a93s11)

theorem part15a93s1 : Part 15 93 [true] :=
  @combine 15 93 [true] (by decide) part15a93s01 part15a93s11

theorem part15a93s : Part 15 93 [] :=
  @combine 15 93 [] (by decide) part15a93s0 part15a93s1

theorem row15a93n1 : Block 15 93 1 :=
  by
    intro i hl hu
    rw [show i=93 by omega]
    exact finish part15a93s

theorem part15a94s00 : Part 15 94 [false,false] :=
  @free_part 94 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a94s00)

theorem part15a94s10 : Part 15 94 [true,false] :=
  @free_part 94 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a94s10)

theorem part15a94s0 : Part 15 94 [false] :=
  @combine 15 94 [false] (by decide) part15a94s00 part15a94s10

theorem part15a94s01 : Part 15 94 [false,true] :=
  @free_part 94 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a94s01)

theorem part15a94s11 : Part 15 94 [true,true] :=
  @free_part 94 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a94s11)

theorem part15a94s1 : Part 15 94 [true] :=
  @combine 15 94 [true] (by decide) part15a94s01 part15a94s11

theorem part15a94s : Part 15 94 [] :=
  @combine 15 94 [] (by decide) part15a94s0 part15a94s1

theorem row15a94n1 : Block 15 94 1 :=
  by
    intro i hl hu
    rw [show i=94 by omega]
    exact finish part15a94s

theorem row15a93n2 : Block 15 93 2 :=
  @merge 15 93 1 1 row15a93n1 row15a94n1

theorem row15a92n3 : Block 15 92 3 :=
  @merge 15 92 1 2 row15a92n1 row15a93n2

theorem part15a95s00 : Part 15 95 [false,false] :=
  @free_part 95 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a95s00)

theorem part15a95s10 : Part 15 95 [true,false] :=
  @free_part 95 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a95s10)

theorem part15a95s0 : Part 15 95 [false] :=
  @combine 15 95 [false] (by decide) part15a95s00 part15a95s10

theorem part15a95s01 : Part 15 95 [false,true] :=
  @free_part 95 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a95s01)

theorem part15a95s11 : Part 15 95 [true,true] :=
  @free_part 95 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a95s11)

theorem part15a95s1 : Part 15 95 [true] :=
  @combine 15 95 [true] (by decide) part15a95s01 part15a95s11

theorem part15a95s : Part 15 95 [] :=
  @combine 15 95 [] (by decide) part15a95s0 part15a95s1

theorem row15a95n1 : Block 15 95 1 :=
  by
    intro i hl hu
    rw [show i=95 by omega]
    exact finish part15a95s

theorem part15a96s00 : Part 15 96 [false,false] :=
  @free_part 96 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a96s00)

theorem part15a96s10 : Part 15 96 [true,false] :=
  @free_part 96 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a96s10)

theorem part15a96s0 : Part 15 96 [false] :=
  @combine 15 96 [false] (by decide) part15a96s00 part15a96s10

theorem part15a96s01 : Part 15 96 [false,true] :=
  @free_part 96 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a96s01)

theorem part15a96s11 : Part 15 96 [true,true] :=
  @free_part 96 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a96s11)

theorem part15a96s1 : Part 15 96 [true] :=
  @combine 15 96 [true] (by decide) part15a96s01 part15a96s11

theorem part15a96s : Part 15 96 [] :=
  @combine 15 96 [] (by decide) part15a96s0 part15a96s1

theorem row15a96n1 : Block 15 96 1 :=
  by
    intro i hl hu
    rw [show i=96 by omega]
    exact finish part15a96s

theorem row15a95n2 : Block 15 95 2 :=
  @merge 15 95 1 1 row15a95n1 row15a96n1

theorem part15a97s00 : Part 15 97 [false,false] :=
  @free_part 97 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a97s00)

theorem part15a97s10 : Part 15 97 [true,false] :=
  @free_part 97 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a97s10)

theorem part15a97s0 : Part 15 97 [false] :=
  @combine 15 97 [false] (by decide) part15a97s00 part15a97s10

theorem part15a97s01 : Part 15 97 [false,true] :=
  @free_part 97 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a97s01)

theorem part15a97s11 : Part 15 97 [true,true] :=
  @free_part 97 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a97s11)

theorem part15a97s1 : Part 15 97 [true] :=
  @combine 15 97 [true] (by decide) part15a97s01 part15a97s11

theorem part15a97s : Part 15 97 [] :=
  @combine 15 97 [] (by decide) part15a97s0 part15a97s1

theorem row15a97n1 : Block 15 97 1 :=
  by
    intro i hl hu
    rw [show i=97 by omega]
    exact finish part15a97s

theorem part15a98s00 : Part 15 98 [false,false] :=
  @free_part 98 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a98s00)

theorem part15a98s10 : Part 15 98 [true,false] :=
  @free_part 98 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a98s10)

theorem part15a98s0 : Part 15 98 [false] :=
  @combine 15 98 [false] (by decide) part15a98s00 part15a98s10

theorem part15a98s01 : Part 15 98 [false,true] :=
  @free_part 98 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a98s01)

theorem part15a98s11 : Part 15 98 [true,true] :=
  @free_part 98 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a98s11)

theorem part15a98s1 : Part 15 98 [true] :=
  @combine 15 98 [true] (by decide) part15a98s01 part15a98s11

theorem part15a98s : Part 15 98 [] :=
  @combine 15 98 [] (by decide) part15a98s0 part15a98s1

theorem row15a98n1 : Block 15 98 1 :=
  by
    intro i hl hu
    rw [show i=98 by omega]
    exact finish part15a98s

theorem row15a97n2 : Block 15 97 2 :=
  @merge 15 97 1 1 row15a97n1 row15a98n1

theorem row15a95n4 : Block 15 95 4 :=
  @merge 15 95 2 2 row15a95n2 row15a97n2

theorem row15a92n7 : Block 15 92 7 :=
  @merge 15 92 3 4 row15a92n3 row15a95n4

theorem part15a99s00 : Part 15 99 [false,false] :=
  @free_part 99 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a99s00)

theorem part15a99s10 : Part 15 99 [true,false] :=
  @free_part 99 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a99s10)

theorem part15a99s0 : Part 15 99 [false] :=
  @combine 15 99 [false] (by decide) part15a99s00 part15a99s10

theorem part15a99s01 : Part 15 99 [false,true] :=
  @free_part 99 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a99s01)

theorem part15a99s11 : Part 15 99 [true,true] :=
  @free_part 99 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a99s11)

theorem part15a99s1 : Part 15 99 [true] :=
  @combine 15 99 [true] (by decide) part15a99s01 part15a99s11

theorem part15a99s : Part 15 99 [] :=
  @combine 15 99 [] (by decide) part15a99s0 part15a99s1

theorem row15a99n1 : Block 15 99 1 :=
  by
    intro i hl hu
    rw [show i=99 by omega]
    exact finish part15a99s

theorem part15a100s00 : Part 15 100 [false,false] :=
  @free_part 100 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a100s00)

theorem part15a100s10 : Part 15 100 [true,false] :=
  @free_part 100 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a100s10)

theorem part15a100s0 : Part 15 100 [false] :=
  @combine 15 100 [false] (by decide) part15a100s00 part15a100s10

theorem part15a100s01 : Part 15 100 [false,true] :=
  @free_part 100 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a100s01)

theorem part15a100s11 : Part 15 100 [true,true] :=
  @free_part 100 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a100s11)

theorem part15a100s1 : Part 15 100 [true] :=
  @combine 15 100 [true] (by decide) part15a100s01 part15a100s11

theorem part15a100s : Part 15 100 [] :=
  @combine 15 100 [] (by decide) part15a100s0 part15a100s1

theorem row15a100n1 : Block 15 100 1 :=
  by
    intro i hl hu
    rw [show i=100 by omega]
    exact finish part15a100s

theorem row15a99n2 : Block 15 99 2 :=
  @merge 15 99 1 1 row15a99n1 row15a100n1

theorem part15a101s00 : Part 15 101 [false,false] :=
  @free_part 101 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a101s00)

theorem part15a101s10 : Part 15 101 [true,false] :=
  @free_part 101 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a101s10)

theorem part15a101s0 : Part 15 101 [false] :=
  @combine 15 101 [false] (by decide) part15a101s00 part15a101s10

theorem part15a101s01 : Part 15 101 [false,true] :=
  @free_part 101 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a101s01)

theorem part15a101s11 : Part 15 101 [true,true] :=
  @free_part 101 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a101s11)

theorem part15a101s1 : Part 15 101 [true] :=
  @combine 15 101 [true] (by decide) part15a101s01 part15a101s11

theorem part15a101s : Part 15 101 [] :=
  @combine 15 101 [] (by decide) part15a101s0 part15a101s1

theorem row15a101n1 : Block 15 101 1 :=
  by
    intro i hl hu
    rw [show i=101 by omega]
    exact finish part15a101s

theorem part15a102s00 : Part 15 102 [false,false] :=
  @free_part 102 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a102s00)

theorem part15a102s10 : Part 15 102 [true,false] :=
  @free_part 102 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a102s10)

theorem part15a102s0 : Part 15 102 [false] :=
  @combine 15 102 [false] (by decide) part15a102s00 part15a102s10

theorem part15a102s01 : Part 15 102 [false,true] :=
  @free_part 102 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a102s01)

theorem part15a102s11 : Part 15 102 [true,true] :=
  @free_part 102 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a102s11)

theorem part15a102s1 : Part 15 102 [true] :=
  @combine 15 102 [true] (by decide) part15a102s01 part15a102s11

theorem part15a102s : Part 15 102 [] :=
  @combine 15 102 [] (by decide) part15a102s0 part15a102s1

theorem row15a102n1 : Block 15 102 1 :=
  by
    intro i hl hu
    rw [show i=102 by omega]
    exact finish part15a102s

theorem row15a101n2 : Block 15 101 2 :=
  @merge 15 101 1 1 row15a101n1 row15a102n1

theorem row15a99n4 : Block 15 99 4 :=
  @merge 15 99 2 2 row15a99n2 row15a101n2

theorem part15a103s00 : Part 15 103 [false,false] :=
  @free_part 103 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a103s00)

theorem part15a103s10 : Part 15 103 [true,false] :=
  @free_part 103 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a103s10)

theorem part15a103s0 : Part 15 103 [false] :=
  @combine 15 103 [false] (by decide) part15a103s00 part15a103s10

theorem part15a103s01 : Part 15 103 [false,true] :=
  @free_part 103 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a103s01)

theorem part15a103s11 : Part 15 103 [true,true] :=
  @free_part 103 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a103s11)

theorem part15a103s1 : Part 15 103 [true] :=
  @combine 15 103 [true] (by decide) part15a103s01 part15a103s11

theorem part15a103s : Part 15 103 [] :=
  @combine 15 103 [] (by decide) part15a103s0 part15a103s1

theorem row15a103n1 : Block 15 103 1 :=
  by
    intro i hl hu
    rw [show i=103 by omega]
    exact finish part15a103s

theorem part15a104s00 : Part 15 104 [false,false] :=
  @free_part 104 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a104s00)

theorem part15a104s10 : Part 15 104 [true,false] :=
  @free_part 104 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a104s10)

theorem part15a104s0 : Part 15 104 [false] :=
  @combine 15 104 [false] (by decide) part15a104s00 part15a104s10

theorem part15a104s01 : Part 15 104 [false,true] :=
  @free_part 104 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a104s01)

theorem part15a104s11 : Part 15 104 [true,true] :=
  @free_part 104 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a104s11)

theorem part15a104s1 : Part 15 104 [true] :=
  @combine 15 104 [true] (by decide) part15a104s01 part15a104s11

theorem part15a104s : Part 15 104 [] :=
  @combine 15 104 [] (by decide) part15a104s0 part15a104s1

theorem row15a104n1 : Block 15 104 1 :=
  by
    intro i hl hu
    rw [show i=104 by omega]
    exact finish part15a104s

theorem row15a103n2 : Block 15 103 2 :=
  @merge 15 103 1 1 row15a103n1 row15a104n1

theorem part15a105s00 : Part 15 105 [false,false] :=
  @free_part 105 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a105s00)

theorem part15a105s10 : Part 15 105 [true,false] :=
  @free_part 105 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a105s10)

theorem part15a105s0 : Part 15 105 [false] :=
  @combine 15 105 [false] (by decide) part15a105s00 part15a105s10

theorem part15a105s01 : Part 15 105 [false,true] :=
  @free_part 105 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a105s01)

theorem part15a105s11 : Part 15 105 [true,true] :=
  @free_part 105 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a105s11)

theorem part15a105s1 : Part 15 105 [true] :=
  @combine 15 105 [true] (by decide) part15a105s01 part15a105s11

theorem part15a105s : Part 15 105 [] :=
  @combine 15 105 [] (by decide) part15a105s0 part15a105s1

theorem row15a105n1 : Block 15 105 1 :=
  by
    intro i hl hu
    rw [show i=105 by omega]
    exact finish part15a105s

theorem part15a106s00 : Part 15 106 [false,false] :=
  @free_part 106 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a106s00)

theorem part15a106s10 : Part 15 106 [true,false] :=
  @free_part 106 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a106s10)

theorem part15a106s0 : Part 15 106 [false] :=
  @combine 15 106 [false] (by decide) part15a106s00 part15a106s10

theorem part15a106s01 : Part 15 106 [false,true] :=
  @free_part 106 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a106s01)

theorem part15a106s11 : Part 15 106 [true,true] :=
  @free_part 106 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a106s11)

theorem part15a106s1 : Part 15 106 [true] :=
  @combine 15 106 [true] (by decide) part15a106s01 part15a106s11

theorem part15a106s : Part 15 106 [] :=
  @combine 15 106 [] (by decide) part15a106s0 part15a106s1

theorem row15a106n1 : Block 15 106 1 :=
  by
    intro i hl hu
    rw [show i=106 by omega]
    exact finish part15a106s

theorem row15a105n2 : Block 15 105 2 :=
  @merge 15 105 1 1 row15a105n1 row15a106n1

theorem row15a103n4 : Block 15 103 4 :=
  @merge 15 103 2 2 row15a103n2 row15a105n2

theorem row15a99n8 : Block 15 99 8 :=
  @merge 15 99 4 4 row15a99n4 row15a103n4

theorem row15a92n15 : Block 15 92 15 :=
  @merge 15 92 7 8 row15a92n7 row15a99n8

theorem part15a107s00 : Part 15 107 [false,false] :=
  @free_part 107 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a107s00)

theorem part15a107s10 : Part 15 107 [true,false] :=
  @free_part 107 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a107s10)

theorem part15a107s0 : Part 15 107 [false] :=
  @combine 15 107 [false] (by decide) part15a107s00 part15a107s10

theorem part15a107s01 : Part 15 107 [false,true] :=
  @free_part 107 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a107s01)

theorem part15a107s11 : Part 15 107 [true,true] :=
  @free_part 107 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a107s11)

theorem part15a107s1 : Part 15 107 [true] :=
  @combine 15 107 [true] (by decide) part15a107s01 part15a107s11

theorem part15a107s : Part 15 107 [] :=
  @combine 15 107 [] (by decide) part15a107s0 part15a107s1

theorem row15a107n1 : Block 15 107 1 :=
  by
    intro i hl hu
    rw [show i=107 by omega]
    exact finish part15a107s

theorem part15a108s00 : Part 15 108 [false,false] :=
  @free_part 108 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a108s00)

theorem part15a108s10 : Part 15 108 [true,false] :=
  @free_part 108 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a108s10)

theorem part15a108s0 : Part 15 108 [false] :=
  @combine 15 108 [false] (by decide) part15a108s00 part15a108s10

theorem part15a108s01 : Part 15 108 [false,true] :=
  @free_part 108 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a108s01)

theorem part15a108s11 : Part 15 108 [true,true] :=
  @free_part 108 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a108s11)

theorem part15a108s1 : Part 15 108 [true] :=
  @combine 15 108 [true] (by decide) part15a108s01 part15a108s11

theorem part15a108s : Part 15 108 [] :=
  @combine 15 108 [] (by decide) part15a108s0 part15a108s1

theorem row15a108n1 : Block 15 108 1 :=
  by
    intro i hl hu
    rw [show i=108 by omega]
    exact finish part15a108s

theorem part15a109s00 : Part 15 109 [false,false] :=
  @free_part 109 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a109s00)

theorem part15a109s10 : Part 15 109 [true,false] :=
  @free_part 109 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a109s10)

theorem part15a109s0 : Part 15 109 [false] :=
  @combine 15 109 [false] (by decide) part15a109s00 part15a109s10

theorem part15a109s01 : Part 15 109 [false,true] :=
  @free_part 109 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a109s01)

theorem part15a109s11 : Part 15 109 [true,true] :=
  @free_part 109 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a109s11)

theorem part15a109s1 : Part 15 109 [true] :=
  @combine 15 109 [true] (by decide) part15a109s01 part15a109s11

theorem part15a109s : Part 15 109 [] :=
  @combine 15 109 [] (by decide) part15a109s0 part15a109s1

theorem row15a109n1 : Block 15 109 1 :=
  by
    intro i hl hu
    rw [show i=109 by omega]
    exact finish part15a109s

theorem row15a108n2 : Block 15 108 2 :=
  @merge 15 108 1 1 row15a108n1 row15a109n1

theorem row15a107n3 : Block 15 107 3 :=
  @merge 15 107 1 2 row15a107n1 row15a108n2

theorem part15a110s00 : Part 15 110 [false,false] :=
  @free_part 110 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a110s00)

theorem part15a110s10 : Part 15 110 [true,false] :=
  @free_part 110 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a110s10)

theorem part15a110s0 : Part 15 110 [false] :=
  @combine 15 110 [false] (by decide) part15a110s00 part15a110s10

theorem part15a110s01 : Part 15 110 [false,true] :=
  @free_part 110 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a110s01)

theorem part15a110s11 : Part 15 110 [true,true] :=
  @free_part 110 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a110s11)

theorem part15a110s1 : Part 15 110 [true] :=
  @combine 15 110 [true] (by decide) part15a110s01 part15a110s11

theorem part15a110s : Part 15 110 [] :=
  @combine 15 110 [] (by decide) part15a110s0 part15a110s1

theorem row15a110n1 : Block 15 110 1 :=
  by
    intro i hl hu
    rw [show i=110 by omega]
    exact finish part15a110s

theorem part15a111s00 : Part 15 111 [false,false] :=
  @free_part 111 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a111s00)

theorem part15a111s10 : Part 15 111 [true,false] :=
  @free_part 111 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a111s10)

theorem part15a111s0 : Part 15 111 [false] :=
  @combine 15 111 [false] (by decide) part15a111s00 part15a111s10

theorem part15a111s01 : Part 15 111 [false,true] :=
  @free_part 111 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a111s01)

theorem part15a111s11 : Part 15 111 [true,true] :=
  @free_part 111 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a111s11)

theorem part15a111s1 : Part 15 111 [true] :=
  @combine 15 111 [true] (by decide) part15a111s01 part15a111s11

theorem part15a111s : Part 15 111 [] :=
  @combine 15 111 [] (by decide) part15a111s0 part15a111s1

theorem row15a111n1 : Block 15 111 1 :=
  by
    intro i hl hu
    rw [show i=111 by omega]
    exact finish part15a111s

theorem row15a110n2 : Block 15 110 2 :=
  @merge 15 110 1 1 row15a110n1 row15a111n1

theorem part15a112s00 : Part 15 112 [false,false] :=
  @free_part 112 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a112s00)

theorem part15a112s10 : Part 15 112 [true,false] :=
  @free_part 112 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a112s10)

theorem part15a112s0 : Part 15 112 [false] :=
  @combine 15 112 [false] (by decide) part15a112s00 part15a112s10

theorem part15a112s01 : Part 15 112 [false,true] :=
  @free_part 112 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a112s01)

theorem part15a112s11 : Part 15 112 [true,true] :=
  @free_part 112 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a112s11)

theorem part15a112s1 : Part 15 112 [true] :=
  @combine 15 112 [true] (by decide) part15a112s01 part15a112s11

theorem part15a112s : Part 15 112 [] :=
  @combine 15 112 [] (by decide) part15a112s0 part15a112s1

theorem row15a112n1 : Block 15 112 1 :=
  by
    intro i hl hu
    rw [show i=112 by omega]
    exact finish part15a112s

theorem part15a113s00 : Part 15 113 [false,false] :=
  @free_part 113 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a113s00)

theorem part15a113s10 : Part 15 113 [true,false] :=
  @free_part 113 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a113s10)

theorem part15a113s0 : Part 15 113 [false] :=
  @combine 15 113 [false] (by decide) part15a113s00 part15a113s10

theorem part15a113s01 : Part 15 113 [false,true] :=
  @free_part 113 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a113s01)

theorem part15a113s11 : Part 15 113 [true,true] :=
  @free_part 113 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a113s11)

theorem part15a113s1 : Part 15 113 [true] :=
  @combine 15 113 [true] (by decide) part15a113s01 part15a113s11

theorem part15a113s : Part 15 113 [] :=
  @combine 15 113 [] (by decide) part15a113s0 part15a113s1

theorem row15a113n1 : Block 15 113 1 :=
  by
    intro i hl hu
    rw [show i=113 by omega]
    exact finish part15a113s

theorem row15a112n2 : Block 15 112 2 :=
  @merge 15 112 1 1 row15a112n1 row15a113n1

theorem row15a110n4 : Block 15 110 4 :=
  @merge 15 110 2 2 row15a110n2 row15a112n2

theorem row15a107n7 : Block 15 107 7 :=
  @merge 15 107 3 4 row15a107n3 row15a110n4

theorem part15a114s00 : Part 15 114 [false,false] :=
  @free_part 114 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a114s00)

theorem part15a114s10 : Part 15 114 [true,false] :=
  @free_part 114 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a114s10)

theorem part15a114s0 : Part 15 114 [false] :=
  @combine 15 114 [false] (by decide) part15a114s00 part15a114s10

theorem part15a114s01 : Part 15 114 [false,true] :=
  @free_part 114 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a114s01)

theorem part15a114s11 : Part 15 114 [true,true] :=
  @free_part 114 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a114s11)

theorem part15a114s1 : Part 15 114 [true] :=
  @combine 15 114 [true] (by decide) part15a114s01 part15a114s11

theorem part15a114s : Part 15 114 [] :=
  @combine 15 114 [] (by decide) part15a114s0 part15a114s1

theorem row15a114n1 : Block 15 114 1 :=
  by
    intro i hl hu
    rw [show i=114 by omega]
    exact finish part15a114s

theorem part15a115s00 : Part 15 115 [false,false] :=
  @free_part 115 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a115s00)

theorem part15a115s10 : Part 15 115 [true,false] :=
  @free_part 115 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a115s10)

theorem part15a115s0 : Part 15 115 [false] :=
  @combine 15 115 [false] (by decide) part15a115s00 part15a115s10

theorem part15a115s01 : Part 15 115 [false,true] :=
  @free_part 115 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a115s01)

theorem part15a115s11 : Part 15 115 [true,true] :=
  @free_part 115 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a115s11)

theorem part15a115s1 : Part 15 115 [true] :=
  @combine 15 115 [true] (by decide) part15a115s01 part15a115s11

theorem part15a115s : Part 15 115 [] :=
  @combine 15 115 [] (by decide) part15a115s0 part15a115s1

theorem row15a115n1 : Block 15 115 1 :=
  by
    intro i hl hu
    rw [show i=115 by omega]
    exact finish part15a115s

theorem row15a114n2 : Block 15 114 2 :=
  @merge 15 114 1 1 row15a114n1 row15a115n1

theorem part15a116s00 : Part 15 116 [false,false] :=
  @free_part 116 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a116s00)

theorem part15a116s10 : Part 15 116 [true,false] :=
  @free_part 116 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a116s10)

theorem part15a116s0 : Part 15 116 [false] :=
  @combine 15 116 [false] (by decide) part15a116s00 part15a116s10

theorem part15a116s01 : Part 15 116 [false,true] :=
  @free_part 116 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a116s01)

theorem part15a116s11 : Part 15 116 [true,true] :=
  @free_part 116 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a116s11)

theorem part15a116s1 : Part 15 116 [true] :=
  @combine 15 116 [true] (by decide) part15a116s01 part15a116s11

theorem part15a116s : Part 15 116 [] :=
  @combine 15 116 [] (by decide) part15a116s0 part15a116s1

theorem row15a116n1 : Block 15 116 1 :=
  by
    intro i hl hu
    rw [show i=116 by omega]
    exact finish part15a116s

theorem part15a117s00 : Part 15 117 [false,false] :=
  @free_part 117 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a117s00)

theorem part15a117s10 : Part 15 117 [true,false] :=
  @free_part 117 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a117s10)

theorem part15a117s0 : Part 15 117 [false] :=
  @combine 15 117 [false] (by decide) part15a117s00 part15a117s10

theorem part15a117s01 : Part 15 117 [false,true] :=
  @free_part 117 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a117s01)

theorem part15a117s11 : Part 15 117 [true,true] :=
  @free_part 117 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a117s11)

theorem part15a117s1 : Part 15 117 [true] :=
  @combine 15 117 [true] (by decide) part15a117s01 part15a117s11

theorem part15a117s : Part 15 117 [] :=
  @combine 15 117 [] (by decide) part15a117s0 part15a117s1

theorem row15a117n1 : Block 15 117 1 :=
  by
    intro i hl hu
    rw [show i=117 by omega]
    exact finish part15a117s

theorem row15a116n2 : Block 15 116 2 :=
  @merge 15 116 1 1 row15a116n1 row15a117n1

theorem row15a114n4 : Block 15 114 4 :=
  @merge 15 114 2 2 row15a114n2 row15a116n2

theorem part15a118s00 : Part 15 118 [false,false] :=
  @free_part 118 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a118s00)

theorem part15a118s10 : Part 15 118 [true,false] :=
  @free_part 118 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a118s10)

theorem part15a118s0 : Part 15 118 [false] :=
  @combine 15 118 [false] (by decide) part15a118s00 part15a118s10

theorem part15a118s01 : Part 15 118 [false,true] :=
  @free_part 118 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a118s01)

theorem part15a118s11 : Part 15 118 [true,true] :=
  @free_part 118 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a118s11)

theorem part15a118s1 : Part 15 118 [true] :=
  @combine 15 118 [true] (by decide) part15a118s01 part15a118s11

theorem part15a118s : Part 15 118 [] :=
  @combine 15 118 [] (by decide) part15a118s0 part15a118s1

theorem row15a118n1 : Block 15 118 1 :=
  by
    intro i hl hu
    rw [show i=118 by omega]
    exact finish part15a118s

theorem part15a119s00 : Part 15 119 [false,false] :=
  @free_part 119 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a119s00)

theorem part15a119s10 : Part 15 119 [true,false] :=
  @free_part 119 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a119s10)

theorem part15a119s0 : Part 15 119 [false] :=
  @combine 15 119 [false] (by decide) part15a119s00 part15a119s10

theorem part15a119s01 : Part 15 119 [false,true] :=
  @free_part 119 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a119s01)

theorem part15a119s11 : Part 15 119 [true,true] :=
  @free_part 119 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a119s11)

theorem part15a119s1 : Part 15 119 [true] :=
  @combine 15 119 [true] (by decide) part15a119s01 part15a119s11

theorem part15a119s : Part 15 119 [] :=
  @combine 15 119 [] (by decide) part15a119s0 part15a119s1

theorem row15a119n1 : Block 15 119 1 :=
  by
    intro i hl hu
    rw [show i=119 by omega]
    exact finish part15a119s

theorem row15a118n2 : Block 15 118 2 :=
  @merge 15 118 1 1 row15a118n1 row15a119n1

theorem part15a120s00 : Part 15 120 [false,false] :=
  @free_part 120 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a120s00)

theorem part15a120s10 : Part 15 120 [true,false] :=
  @free_part 120 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a120s10)

theorem part15a120s0 : Part 15 120 [false] :=
  @combine 15 120 [false] (by decide) part15a120s00 part15a120s10

theorem part15a120s01 : Part 15 120 [false,true] :=
  @free_part 120 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a120s01)

theorem part15a120s11 : Part 15 120 [true,true] :=
  @free_part 120 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a120s11)

theorem part15a120s1 : Part 15 120 [true] :=
  @combine 15 120 [true] (by decide) part15a120s01 part15a120s11

theorem part15a120s : Part 15 120 [] :=
  @combine 15 120 [] (by decide) part15a120s0 part15a120s1

theorem row15a120n1 : Block 15 120 1 :=
  by
    intro i hl hu
    rw [show i=120 by omega]
    exact finish part15a120s

theorem part15a121s00 : Part 15 121 [false,false] :=
  @free_part 121 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a121s00)

theorem part15a121s10 : Part 15 121 [true,false] :=
  @free_part 121 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a121s10)

theorem part15a121s0 : Part 15 121 [false] :=
  @combine 15 121 [false] (by decide) part15a121s00 part15a121s10

theorem part15a121s01 : Part 15 121 [false,true] :=
  @free_part 121 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a121s01)

theorem part15a121s11 : Part 15 121 [true,true] :=
  @free_part 121 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a121s11)

theorem part15a121s1 : Part 15 121 [true] :=
  @combine 15 121 [true] (by decide) part15a121s01 part15a121s11

theorem part15a121s : Part 15 121 [] :=
  @combine 15 121 [] (by decide) part15a121s0 part15a121s1

theorem row15a121n1 : Block 15 121 1 :=
  by
    intro i hl hu
    rw [show i=121 by omega]
    exact finish part15a121s

theorem row15a120n2 : Block 15 120 2 :=
  @merge 15 120 1 1 row15a120n1 row15a121n1

theorem row15a118n4 : Block 15 118 4 :=
  @merge 15 118 2 2 row15a118n2 row15a120n2

theorem row15a114n8 : Block 15 114 8 :=
  @merge 15 114 4 4 row15a114n4 row15a118n4

theorem row15a107n15 : Block 15 107 15 :=
  @merge 15 107 7 8 row15a107n7 row15a114n8

theorem part15a122s00 : Part 15 122 [false,false] :=
  @free_part 122 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a122s00)

theorem part15a122s10 : Part 15 122 [true,false] :=
  @free_part 122 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a122s10)

theorem part15a122s0 : Part 15 122 [false] :=
  @combine 15 122 [false] (by decide) part15a122s00 part15a122s10

theorem part15a122s01 : Part 15 122 [false,true] :=
  @free_part 122 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a122s01)

theorem part15a122s11 : Part 15 122 [true,true] :=
  @free_part 122 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a122s11)

theorem part15a122s1 : Part 15 122 [true] :=
  @combine 15 122 [true] (by decide) part15a122s01 part15a122s11

theorem part15a122s : Part 15 122 [] :=
  @combine 15 122 [] (by decide) part15a122s0 part15a122s1

theorem row15a122n1 : Block 15 122 1 :=
  by
    intro i hl hu
    rw [show i=122 by omega]
    exact finish part15a122s

theorem part15a123s00 : Part 15 123 [false,false] :=
  @free_part 123 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a123s00)

theorem part15a123s10 : Part 15 123 [true,false] :=
  @free_part 123 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a123s10)

theorem part15a123s0 : Part 15 123 [false] :=
  @combine 15 123 [false] (by decide) part15a123s00 part15a123s10

theorem part15a123s01 : Part 15 123 [false,true] :=
  @free_part 123 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a123s01)

theorem part15a123s11 : Part 15 123 [true,true] :=
  @free_part 123 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a123s11)

theorem part15a123s1 : Part 15 123 [true] :=
  @combine 15 123 [true] (by decide) part15a123s01 part15a123s11

theorem part15a123s : Part 15 123 [] :=
  @combine 15 123 [] (by decide) part15a123s0 part15a123s1

theorem row15a123n1 : Block 15 123 1 :=
  by
    intro i hl hu
    rw [show i=123 by omega]
    exact finish part15a123s

theorem part15a124s00 : Part 15 124 [false,false] :=
  @free_part 124 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a124s00)

theorem part15a124s10 : Part 15 124 [true,false] :=
  @free_part 124 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a124s10)

theorem part15a124s0 : Part 15 124 [false] :=
  @combine 15 124 [false] (by decide) part15a124s00 part15a124s10

theorem part15a124s01 : Part 15 124 [false,true] :=
  @free_part 124 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a124s01)

theorem part15a124s11 : Part 15 124 [true,true] :=
  @free_part 124 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a124s11)

theorem part15a124s1 : Part 15 124 [true] :=
  @combine 15 124 [true] (by decide) part15a124s01 part15a124s11

theorem part15a124s : Part 15 124 [] :=
  @combine 15 124 [] (by decide) part15a124s0 part15a124s1

theorem row15a124n1 : Block 15 124 1 :=
  by
    intro i hl hu
    rw [show i=124 by omega]
    exact finish part15a124s

theorem row15a123n2 : Block 15 123 2 :=
  @merge 15 123 1 1 row15a123n1 row15a124n1

theorem row15a122n3 : Block 15 122 3 :=
  @merge 15 122 1 2 row15a122n1 row15a123n2

theorem part15a125s00 : Part 15 125 [false,false] :=
  @free_part 125 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a125s00)

theorem part15a125s10 : Part 15 125 [true,false] :=
  @free_part 125 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a125s10)

theorem part15a125s0 : Part 15 125 [false] :=
  @combine 15 125 [false] (by decide) part15a125s00 part15a125s10

theorem part15a125s01 : Part 15 125 [false,true] :=
  @free_part 125 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a125s01)

theorem part15a125s11 : Part 15 125 [true,true] :=
  @free_part 125 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a125s11)

theorem part15a125s1 : Part 15 125 [true] :=
  @combine 15 125 [true] (by decide) part15a125s01 part15a125s11

theorem part15a125s : Part 15 125 [] :=
  @combine 15 125 [] (by decide) part15a125s0 part15a125s1

theorem row15a125n1 : Block 15 125 1 :=
  by
    intro i hl hu
    rw [show i=125 by omega]
    exact finish part15a125s

theorem part15a126s00 : Part 15 126 [false,false] :=
  @free_part 126 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a126s00)

theorem part15a126s10 : Part 15 126 [true,false] :=
  @free_part 126 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a126s10)

theorem part15a126s0 : Part 15 126 [false] :=
  @combine 15 126 [false] (by decide) part15a126s00 part15a126s10

theorem part15a126s01 : Part 15 126 [false,true] :=
  @free_part 126 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a126s01)

theorem part15a126s11 : Part 15 126 [true,true] :=
  @free_part 126 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a126s11)

theorem part15a126s1 : Part 15 126 [true] :=
  @combine 15 126 [true] (by decide) part15a126s01 part15a126s11

theorem part15a126s : Part 15 126 [] :=
  @combine 15 126 [] (by decide) part15a126s0 part15a126s1

theorem row15a126n1 : Block 15 126 1 :=
  by
    intro i hl hu
    rw [show i=126 by omega]
    exact finish part15a126s

theorem row15a125n2 : Block 15 125 2 :=
  @merge 15 125 1 1 row15a125n1 row15a126n1

theorem part15a127s00 : Part 15 127 [false,false] :=
  @free_part 127 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a127s00)

theorem part15a127s10 : Part 15 127 [true,false] :=
  @free_part 127 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a127s10)

theorem part15a127s0 : Part 15 127 [false] :=
  @combine 15 127 [false] (by decide) part15a127s00 part15a127s10

theorem part15a127s01 : Part 15 127 [false,true] :=
  @free_part 127 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a127s01)

theorem part15a127s11 : Part 15 127 [true,true] :=
  @free_part 127 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a127s11)

theorem part15a127s1 : Part 15 127 [true] :=
  @combine 15 127 [true] (by decide) part15a127s01 part15a127s11

theorem part15a127s : Part 15 127 [] :=
  @combine 15 127 [] (by decide) part15a127s0 part15a127s1

theorem row15a127n1 : Block 15 127 1 :=
  by
    intro i hl hu
    rw [show i=127 by omega]
    exact finish part15a127s

theorem part15a128s00 : Part 15 128 [false,false] :=
  @free_part 128 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a128s00)

theorem part15a128s10 : Part 15 128 [true,false] :=
  @free_part 128 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a128s10)

theorem part15a128s0 : Part 15 128 [false] :=
  @combine 15 128 [false] (by decide) part15a128s00 part15a128s10

theorem part15a128s01 : Part 15 128 [false,true] :=
  @free_part 128 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a128s01)

theorem part15a128s11 : Part 15 128 [true,true] :=
  @free_part 128 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a128s11)

theorem part15a128s1 : Part 15 128 [true] :=
  @combine 15 128 [true] (by decide) part15a128s01 part15a128s11

theorem part15a128s : Part 15 128 [] :=
  @combine 15 128 [] (by decide) part15a128s0 part15a128s1

theorem row15a128n1 : Block 15 128 1 :=
  by
    intro i hl hu
    rw [show i=128 by omega]
    exact finish part15a128s

theorem row15a127n2 : Block 15 127 2 :=
  @merge 15 127 1 1 row15a127n1 row15a128n1

theorem row15a125n4 : Block 15 125 4 :=
  @merge 15 125 2 2 row15a125n2 row15a127n2

theorem row15a122n7 : Block 15 122 7 :=
  @merge 15 122 3 4 row15a122n3 row15a125n4

theorem part15a129s00 : Part 15 129 [false,false] :=
  @free_part 129 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a129s00)

theorem part15a129s10 : Part 15 129 [true,false] :=
  @free_part 129 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a129s10)

theorem part15a129s0 : Part 15 129 [false] :=
  @combine 15 129 [false] (by decide) part15a129s00 part15a129s10

theorem part15a129s01 : Part 15 129 [false,true] :=
  @free_part 129 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a129s01)

theorem part15a129s11 : Part 15 129 [true,true] :=
  @free_part 129 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a129s11)

theorem part15a129s1 : Part 15 129 [true] :=
  @combine 15 129 [true] (by decide) part15a129s01 part15a129s11

theorem part15a129s : Part 15 129 [] :=
  @combine 15 129 [] (by decide) part15a129s0 part15a129s1

theorem row15a129n1 : Block 15 129 1 :=
  by
    intro i hl hu
    rw [show i=129 by omega]
    exact finish part15a129s

theorem part15a130s00 : Part 15 130 [false,false] :=
  @free_part 130 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a130s00)

theorem part15a130s10 : Part 15 130 [true,false] :=
  @free_part 130 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a130s10)

theorem part15a130s0 : Part 15 130 [false] :=
  @combine 15 130 [false] (by decide) part15a130s00 part15a130s10

theorem part15a130s01 : Part 15 130 [false,true] :=
  @free_part 130 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a130s01)

theorem part15a130s11 : Part 15 130 [true,true] :=
  @free_part 130 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a130s11)

theorem part15a130s1 : Part 15 130 [true] :=
  @combine 15 130 [true] (by decide) part15a130s01 part15a130s11

theorem part15a130s : Part 15 130 [] :=
  @combine 15 130 [] (by decide) part15a130s0 part15a130s1

theorem row15a130n1 : Block 15 130 1 :=
  by
    intro i hl hu
    rw [show i=130 by omega]
    exact finish part15a130s

theorem row15a129n2 : Block 15 129 2 :=
  @merge 15 129 1 1 row15a129n1 row15a130n1

theorem part15a131s00 : Part 15 131 [false,false] :=
  @free_part 131 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a131s00)

theorem part15a131s10 : Part 15 131 [true,false] :=
  @free_part 131 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a131s10)

theorem part15a131s0 : Part 15 131 [false] :=
  @combine 15 131 [false] (by decide) part15a131s00 part15a131s10

theorem part15a131s01 : Part 15 131 [false,true] :=
  @free_part 131 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a131s01)

theorem part15a131s11 : Part 15 131 [true,true] :=
  @free_part 131 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a131s11)

theorem part15a131s1 : Part 15 131 [true] :=
  @combine 15 131 [true] (by decide) part15a131s01 part15a131s11

theorem part15a131s : Part 15 131 [] :=
  @combine 15 131 [] (by decide) part15a131s0 part15a131s1

theorem row15a131n1 : Block 15 131 1 :=
  by
    intro i hl hu
    rw [show i=131 by omega]
    exact finish part15a131s

theorem part15a132s00 : Part 15 132 [false,false] :=
  @free_part 132 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a132s00)

theorem part15a132s10 : Part 15 132 [true,false] :=
  @free_part 132 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a132s10)

theorem part15a132s0 : Part 15 132 [false] :=
  @combine 15 132 [false] (by decide) part15a132s00 part15a132s10

theorem part15a132s01 : Part 15 132 [false,true] :=
  @free_part 132 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a132s01)

theorem part15a132s11 : Part 15 132 [true,true] :=
  @free_part 132 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a132s11)

theorem part15a132s1 : Part 15 132 [true] :=
  @combine 15 132 [true] (by decide) part15a132s01 part15a132s11

theorem part15a132s : Part 15 132 [] :=
  @combine 15 132 [] (by decide) part15a132s0 part15a132s1

theorem row15a132n1 : Block 15 132 1 :=
  by
    intro i hl hu
    rw [show i=132 by omega]
    exact finish part15a132s

theorem row15a131n2 : Block 15 131 2 :=
  @merge 15 131 1 1 row15a131n1 row15a132n1

theorem row15a129n4 : Block 15 129 4 :=
  @merge 15 129 2 2 row15a129n2 row15a131n2

theorem part15a133s00 : Part 15 133 [false,false] :=
  @free_part 133 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a133s00)

theorem part15a133s10 : Part 15 133 [true,false] :=
  @free_part 133 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a133s10)

theorem part15a133s0 : Part 15 133 [false] :=
  @combine 15 133 [false] (by decide) part15a133s00 part15a133s10

theorem part15a133s01 : Part 15 133 [false,true] :=
  @free_part 133 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a133s01)

theorem part15a133s11 : Part 15 133 [true,true] :=
  @free_part 133 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a133s11)

theorem part15a133s1 : Part 15 133 [true] :=
  @combine 15 133 [true] (by decide) part15a133s01 part15a133s11

theorem part15a133s : Part 15 133 [] :=
  @combine 15 133 [] (by decide) part15a133s0 part15a133s1

theorem row15a133n1 : Block 15 133 1 :=
  by
    intro i hl hu
    rw [show i=133 by omega]
    exact finish part15a133s

theorem part15a134s00 : Part 15 134 [false,false] :=
  @free_part 134 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a134s00)

theorem part15a134s10 : Part 15 134 [true,false] :=
  @free_part 134 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a134s10)

theorem part15a134s0 : Part 15 134 [false] :=
  @combine 15 134 [false] (by decide) part15a134s00 part15a134s10

theorem part15a134s01 : Part 15 134 [false,true] :=
  @free_part 134 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a134s01)

theorem part15a134s11 : Part 15 134 [true,true] :=
  @free_part 134 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a134s11)

theorem part15a134s1 : Part 15 134 [true] :=
  @combine 15 134 [true] (by decide) part15a134s01 part15a134s11

theorem part15a134s : Part 15 134 [] :=
  @combine 15 134 [] (by decide) part15a134s0 part15a134s1

theorem row15a134n1 : Block 15 134 1 :=
  by
    intro i hl hu
    rw [show i=134 by omega]
    exact finish part15a134s

theorem row15a133n2 : Block 15 133 2 :=
  @merge 15 133 1 1 row15a133n1 row15a134n1

theorem part15a135s00 : Part 15 135 [false,false] :=
  @free_part 135 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a135s00)

theorem part15a135s10 : Part 15 135 [true,false] :=
  @free_part 135 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a135s10)

theorem part15a135s0 : Part 15 135 [false] :=
  @combine 15 135 [false] (by decide) part15a135s00 part15a135s10

theorem part15a135s01 : Part 15 135 [false,true] :=
  @free_part 135 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a135s01)

theorem part15a135s11 : Part 15 135 [true,true] :=
  @free_part 135 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a135s11)

theorem part15a135s1 : Part 15 135 [true] :=
  @combine 15 135 [true] (by decide) part15a135s01 part15a135s11

theorem part15a135s : Part 15 135 [] :=
  @combine 15 135 [] (by decide) part15a135s0 part15a135s1

theorem row15a135n1 : Block 15 135 1 :=
  by
    intro i hl hu
    rw [show i=135 by omega]
    exact finish part15a135s

theorem part15a136s00 : Part 15 136 [false,false] :=
  @free_part 136 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a136s00)

theorem part15a136s10 : Part 15 136 [true,false] :=
  @free_part 136 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a136s10)

theorem part15a136s0 : Part 15 136 [false] :=
  @combine 15 136 [false] (by decide) part15a136s00 part15a136s10

theorem part15a136s01 : Part 15 136 [false,true] :=
  @free_part 136 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a136s01)

theorem part15a136s11 : Part 15 136 [true,true] :=
  @free_part 136 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a136s11)

theorem part15a136s1 : Part 15 136 [true] :=
  @combine 15 136 [true] (by decide) part15a136s01 part15a136s11

theorem part15a136s : Part 15 136 [] :=
  @combine 15 136 [] (by decide) part15a136s0 part15a136s1

theorem row15a136n1 : Block 15 136 1 :=
  by
    intro i hl hu
    rw [show i=136 by omega]
    exact finish part15a136s

theorem row15a135n2 : Block 15 135 2 :=
  @merge 15 135 1 1 row15a135n1 row15a136n1

theorem row15a133n4 : Block 15 133 4 :=
  @merge 15 133 2 2 row15a133n2 row15a135n2

theorem row15a129n8 : Block 15 129 8 :=
  @merge 15 129 4 4 row15a129n4 row15a133n4

theorem row15a122n15 : Block 15 122 15 :=
  @merge 15 122 7 8 row15a122n7 row15a129n8

theorem part15a137s00 : Part 15 137 [false,false] :=
  @free_part 137 12 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a137s00)

theorem part15a137s10 : Part 15 137 [true,false] :=
  @free_part 137 12 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a137s10)

theorem part15a137s0 : Part 15 137 [false] :=
  @combine 15 137 [false] (by decide) part15a137s00 part15a137s10

theorem part15a137s01 : Part 15 137 [false,true] :=
  @free_part 137 12 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a137s01)

theorem part15a137s11 : Part 15 137 [true,true] :=
  @free_part 137 12 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a137s11)

theorem part15a137s1 : Part 15 137 [true] :=
  @combine 15 137 [true] (by decide) part15a137s01 part15a137s11

theorem part15a137s : Part 15 137 [] :=
  @combine 15 137 [] (by decide) part15a137s0 part15a137s1

theorem row15a137n1 : Block 15 137 1 :=
  by
    intro i hl hu
    rw [show i=137 by omega]
    exact finish part15a137s

theorem part15a138s000 : Part 15 138 [false,false,false] :=
  @free_part 138 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a138s000)

theorem part15a138s100 : Part 15 138 [true,false,false] :=
  @free_part 138 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a138s100)

theorem part15a138s00 : Part 15 138 [false,false] :=
  @combine 15 138 [false,false] (by decide) part15a138s000 part15a138s100

theorem part15a138s010 : Part 15 138 [false,true,false] :=
  @free_part 138 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a138s010)

theorem part15a138s110 : Part 15 138 [true,true,false] :=
  @free_part 138 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a138s110)

theorem part15a138s10 : Part 15 138 [true,false] :=
  @combine 15 138 [true,false] (by decide) part15a138s010 part15a138s110

theorem part15a138s0 : Part 15 138 [false] :=
  @combine 15 138 [false] (by decide) part15a138s00 part15a138s10

theorem part15a138s001 : Part 15 138 [false,false,true] :=
  @free_part 138 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a138s001)

theorem part15a138s101 : Part 15 138 [true,false,true] :=
  @free_part 138 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a138s101)

theorem part15a138s01 : Part 15 138 [false,true] :=
  @combine 15 138 [false,true] (by decide) part15a138s001 part15a138s101

theorem part15a138s011 : Part 15 138 [false,true,true] :=
  @free_part 138 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a138s011)

theorem part15a138s111 : Part 15 138 [true,true,true] :=
  @free_part 138 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a138s111)

theorem part15a138s11 : Part 15 138 [true,true] :=
  @combine 15 138 [true,true] (by decide) part15a138s011 part15a138s111

theorem part15a138s1 : Part 15 138 [true] :=
  @combine 15 138 [true] (by decide) part15a138s01 part15a138s11

theorem part15a138s : Part 15 138 [] :=
  @combine 15 138 [] (by decide) part15a138s0 part15a138s1

theorem row15a138n1 : Block 15 138 1 :=
  by
    intro i hl hu
    rw [show i=138 by omega]
    exact finish part15a138s

theorem part15a139s000 : Part 15 139 [false,false,false] :=
  @free_part 139 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a139s000)

theorem part15a139s100 : Part 15 139 [true,false,false] :=
  @free_part 139 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a139s100)

theorem part15a139s00 : Part 15 139 [false,false] :=
  @combine 15 139 [false,false] (by decide) part15a139s000 part15a139s100

theorem part15a139s010 : Part 15 139 [false,true,false] :=
  @free_part 139 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a139s010)

theorem part15a139s110 : Part 15 139 [true,true,false] :=
  @free_part 139 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a139s110)

theorem part15a139s10 : Part 15 139 [true,false] :=
  @combine 15 139 [true,false] (by decide) part15a139s010 part15a139s110

theorem part15a139s0 : Part 15 139 [false] :=
  @combine 15 139 [false] (by decide) part15a139s00 part15a139s10

theorem part15a139s001 : Part 15 139 [false,false,true] :=
  @free_part 139 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a139s001)

theorem part15a139s101 : Part 15 139 [true,false,true] :=
  @free_part 139 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a139s101)

theorem part15a139s01 : Part 15 139 [false,true] :=
  @combine 15 139 [false,true] (by decide) part15a139s001 part15a139s101

theorem part15a139s011 : Part 15 139 [false,true,true] :=
  @free_part 139 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a139s011)

theorem part15a139s111 : Part 15 139 [true,true,true] :=
  @free_part 139 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a139s111)

theorem part15a139s11 : Part 15 139 [true,true] :=
  @combine 15 139 [true,true] (by decide) part15a139s011 part15a139s111

theorem part15a139s1 : Part 15 139 [true] :=
  @combine 15 139 [true] (by decide) part15a139s01 part15a139s11

theorem part15a139s : Part 15 139 [] :=
  @combine 15 139 [] (by decide) part15a139s0 part15a139s1

theorem row15a139n1 : Block 15 139 1 :=
  by
    intro i hl hu
    rw [show i=139 by omega]
    exact finish part15a139s

theorem row15a138n2 : Block 15 138 2 :=
  @merge 15 138 1 1 row15a138n1 row15a139n1

theorem row15a137n3 : Block 15 137 3 :=
  @merge 15 137 1 2 row15a137n1 row15a138n2

theorem part15a140s000 : Part 15 140 [false,false,false] :=
  @free_part 140 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a140s000)

theorem part15a140s100 : Part 15 140 [true,false,false] :=
  @free_part 140 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a140s100)

theorem part15a140s00 : Part 15 140 [false,false] :=
  @combine 15 140 [false,false] (by decide) part15a140s000 part15a140s100

theorem part15a140s010 : Part 15 140 [false,true,false] :=
  @free_part 140 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a140s010)

theorem part15a140s110 : Part 15 140 [true,true,false] :=
  @free_part 140 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a140s110)

theorem part15a140s10 : Part 15 140 [true,false] :=
  @combine 15 140 [true,false] (by decide) part15a140s010 part15a140s110

theorem part15a140s0 : Part 15 140 [false] :=
  @combine 15 140 [false] (by decide) part15a140s00 part15a140s10

theorem part15a140s001 : Part 15 140 [false,false,true] :=
  @free_part 140 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a140s001)

theorem part15a140s101 : Part 15 140 [true,false,true] :=
  @free_part 140 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a140s101)

theorem part15a140s01 : Part 15 140 [false,true] :=
  @combine 15 140 [false,true] (by decide) part15a140s001 part15a140s101

theorem part15a140s011 : Part 15 140 [false,true,true] :=
  @free_part 140 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a140s011)

theorem part15a140s111 : Part 15 140 [true,true,true] :=
  @free_part 140 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a140s111)

theorem part15a140s11 : Part 15 140 [true,true] :=
  @combine 15 140 [true,true] (by decide) part15a140s011 part15a140s111

theorem part15a140s1 : Part 15 140 [true] :=
  @combine 15 140 [true] (by decide) part15a140s01 part15a140s11

theorem part15a140s : Part 15 140 [] :=
  @combine 15 140 [] (by decide) part15a140s0 part15a140s1

theorem row15a140n1 : Block 15 140 1 :=
  by
    intro i hl hu
    rw [show i=140 by omega]
    exact finish part15a140s

theorem part15a141s000 : Part 15 141 [false,false,false] :=
  @free_part 141 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a141s000)

theorem part15a141s100 : Part 15 141 [true,false,false] :=
  @free_part 141 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a141s100)

theorem part15a141s00 : Part 15 141 [false,false] :=
  @combine 15 141 [false,false] (by decide) part15a141s000 part15a141s100

theorem part15a141s010 : Part 15 141 [false,true,false] :=
  @free_part 141 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a141s010)

theorem part15a141s110 : Part 15 141 [true,true,false] :=
  @free_part 141 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a141s110)

theorem part15a141s10 : Part 15 141 [true,false] :=
  @combine 15 141 [true,false] (by decide) part15a141s010 part15a141s110

theorem part15a141s0 : Part 15 141 [false] :=
  @combine 15 141 [false] (by decide) part15a141s00 part15a141s10

theorem part15a141s001 : Part 15 141 [false,false,true] :=
  @free_part 141 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a141s001)

theorem part15a141s101 : Part 15 141 [true,false,true] :=
  @free_part 141 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a141s101)

theorem part15a141s01 : Part 15 141 [false,true] :=
  @combine 15 141 [false,true] (by decide) part15a141s001 part15a141s101

theorem part15a141s011 : Part 15 141 [false,true,true] :=
  @free_part 141 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a141s011)

theorem part15a141s111 : Part 15 141 [true,true,true] :=
  @free_part 141 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a141s111)

theorem part15a141s11 : Part 15 141 [true,true] :=
  @combine 15 141 [true,true] (by decide) part15a141s011 part15a141s111

theorem part15a141s1 : Part 15 141 [true] :=
  @combine 15 141 [true] (by decide) part15a141s01 part15a141s11

theorem part15a141s : Part 15 141 [] :=
  @combine 15 141 [] (by decide) part15a141s0 part15a141s1

theorem row15a141n1 : Block 15 141 1 :=
  by
    intro i hl hu
    rw [show i=141 by omega]
    exact finish part15a141s

theorem row15a140n2 : Block 15 140 2 :=
  @merge 15 140 1 1 row15a140n1 row15a141n1

theorem part15a142s000 : Part 15 142 [false,false,false] :=
  @free_part 142 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a142s000)

theorem part15a142s100 : Part 15 142 [true,false,false] :=
  @free_part 142 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a142s100)

theorem part15a142s00 : Part 15 142 [false,false] :=
  @combine 15 142 [false,false] (by decide) part15a142s000 part15a142s100

theorem part15a142s010 : Part 15 142 [false,true,false] :=
  @free_part 142 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a142s010)

theorem part15a142s110 : Part 15 142 [true,true,false] :=
  @free_part 142 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a142s110)

theorem part15a142s10 : Part 15 142 [true,false] :=
  @combine 15 142 [true,false] (by decide) part15a142s010 part15a142s110

theorem part15a142s0 : Part 15 142 [false] :=
  @combine 15 142 [false] (by decide) part15a142s00 part15a142s10

theorem part15a142s001 : Part 15 142 [false,false,true] :=
  @free_part 142 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a142s001)

theorem part15a142s101 : Part 15 142 [true,false,true] :=
  @free_part 142 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a142s101)

theorem part15a142s01 : Part 15 142 [false,true] :=
  @combine 15 142 [false,true] (by decide) part15a142s001 part15a142s101

theorem part15a142s011 : Part 15 142 [false,true,true] :=
  @free_part 142 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a142s011)

theorem part15a142s111 : Part 15 142 [true,true,true] :=
  @free_part 142 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a142s111)

theorem part15a142s11 : Part 15 142 [true,true] :=
  @combine 15 142 [true,true] (by decide) part15a142s011 part15a142s111

theorem part15a142s1 : Part 15 142 [true] :=
  @combine 15 142 [true] (by decide) part15a142s01 part15a142s11

theorem part15a142s : Part 15 142 [] :=
  @combine 15 142 [] (by decide) part15a142s0 part15a142s1

theorem row15a142n1 : Block 15 142 1 :=
  by
    intro i hl hu
    rw [show i=142 by omega]
    exact finish part15a142s

theorem part15a143s000 : Part 15 143 [false,false,false] :=
  @free_part 143 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a143s000)

theorem part15a143s100 : Part 15 143 [true,false,false] :=
  @free_part 143 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a143s100)

theorem part15a143s00 : Part 15 143 [false,false] :=
  @combine 15 143 [false,false] (by decide) part15a143s000 part15a143s100

theorem part15a143s010 : Part 15 143 [false,true,false] :=
  @free_part 143 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a143s010)

theorem part15a143s110 : Part 15 143 [true,true,false] :=
  @free_part 143 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a143s110)

theorem part15a143s10 : Part 15 143 [true,false] :=
  @combine 15 143 [true,false] (by decide) part15a143s010 part15a143s110

theorem part15a143s0 : Part 15 143 [false] :=
  @combine 15 143 [false] (by decide) part15a143s00 part15a143s10

theorem part15a143s001 : Part 15 143 [false,false,true] :=
  @free_part 143 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a143s001)

theorem part15a143s101 : Part 15 143 [true,false,true] :=
  @free_part 143 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a143s101)

theorem part15a143s01 : Part 15 143 [false,true] :=
  @combine 15 143 [false,true] (by decide) part15a143s001 part15a143s101

theorem part15a143s011 : Part 15 143 [false,true,true] :=
  @free_part 143 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a143s011)

theorem part15a143s111 : Part 15 143 [true,true,true] :=
  @free_part 143 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a143s111)

theorem part15a143s11 : Part 15 143 [true,true] :=
  @combine 15 143 [true,true] (by decide) part15a143s011 part15a143s111

theorem part15a143s1 : Part 15 143 [true] :=
  @combine 15 143 [true] (by decide) part15a143s01 part15a143s11

theorem part15a143s : Part 15 143 [] :=
  @combine 15 143 [] (by decide) part15a143s0 part15a143s1

theorem row15a143n1 : Block 15 143 1 :=
  by
    intro i hl hu
    rw [show i=143 by omega]
    exact finish part15a143s

theorem row15a142n2 : Block 15 142 2 :=
  @merge 15 142 1 1 row15a142n1 row15a143n1

theorem row15a140n4 : Block 15 140 4 :=
  @merge 15 140 2 2 row15a140n2 row15a142n2

theorem row15a137n7 : Block 15 137 7 :=
  @merge 15 137 3 4 row15a137n3 row15a140n4

theorem part15a144s000 : Part 15 144 [false,false,false] :=
  @free_part 144 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a144s000)

theorem part15a144s100 : Part 15 144 [true,false,false] :=
  @free_part 144 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a144s100)

theorem part15a144s00 : Part 15 144 [false,false] :=
  @combine 15 144 [false,false] (by decide) part15a144s000 part15a144s100

theorem part15a144s010 : Part 15 144 [false,true,false] :=
  @free_part 144 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a144s010)

theorem part15a144s110 : Part 15 144 [true,true,false] :=
  @free_part 144 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a144s110)

theorem part15a144s10 : Part 15 144 [true,false] :=
  @combine 15 144 [true,false] (by decide) part15a144s010 part15a144s110

theorem part15a144s0 : Part 15 144 [false] :=
  @combine 15 144 [false] (by decide) part15a144s00 part15a144s10

theorem part15a144s001 : Part 15 144 [false,false,true] :=
  @free_part 144 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a144s001)

theorem part15a144s101 : Part 15 144 [true,false,true] :=
  @free_part 144 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a144s101)

theorem part15a144s01 : Part 15 144 [false,true] :=
  @combine 15 144 [false,true] (by decide) part15a144s001 part15a144s101

theorem part15a144s011 : Part 15 144 [false,true,true] :=
  @free_part 144 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a144s011)

theorem part15a144s111 : Part 15 144 [true,true,true] :=
  @free_part 144 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a144s111)

theorem part15a144s11 : Part 15 144 [true,true] :=
  @combine 15 144 [true,true] (by decide) part15a144s011 part15a144s111

theorem part15a144s1 : Part 15 144 [true] :=
  @combine 15 144 [true] (by decide) part15a144s01 part15a144s11

theorem part15a144s : Part 15 144 [] :=
  @combine 15 144 [] (by decide) part15a144s0 part15a144s1

theorem row15a144n1 : Block 15 144 1 :=
  by
    intro i hl hu
    rw [show i=144 by omega]
    exact finish part15a144s

theorem part15a145s000 : Part 15 145 [false,false,false] :=
  @free_part 145 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a145s000)

theorem part15a145s100 : Part 15 145 [true,false,false] :=
  @free_part 145 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a145s100)

theorem part15a145s00 : Part 15 145 [false,false] :=
  @combine 15 145 [false,false] (by decide) part15a145s000 part15a145s100

theorem part15a145s010 : Part 15 145 [false,true,false] :=
  @free_part 145 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a145s010)

theorem part15a145s110 : Part 15 145 [true,true,false] :=
  @free_part 145 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a145s110)

theorem part15a145s10 : Part 15 145 [true,false] :=
  @combine 15 145 [true,false] (by decide) part15a145s010 part15a145s110

theorem part15a145s0 : Part 15 145 [false] :=
  @combine 15 145 [false] (by decide) part15a145s00 part15a145s10

theorem part15a145s001 : Part 15 145 [false,false,true] :=
  @free_part 145 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a145s001)

theorem part15a145s101 : Part 15 145 [true,false,true] :=
  @free_part 145 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a145s101)

theorem part15a145s01 : Part 15 145 [false,true] :=
  @combine 15 145 [false,true] (by decide) part15a145s001 part15a145s101

theorem part15a145s011 : Part 15 145 [false,true,true] :=
  @free_part 145 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a145s011)

theorem part15a145s111 : Part 15 145 [true,true,true] :=
  @free_part 145 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a145s111)

theorem part15a145s11 : Part 15 145 [true,true] :=
  @combine 15 145 [true,true] (by decide) part15a145s011 part15a145s111

theorem part15a145s1 : Part 15 145 [true] :=
  @combine 15 145 [true] (by decide) part15a145s01 part15a145s11

theorem part15a145s : Part 15 145 [] :=
  @combine 15 145 [] (by decide) part15a145s0 part15a145s1

theorem row15a145n1 : Block 15 145 1 :=
  by
    intro i hl hu
    rw [show i=145 by omega]
    exact finish part15a145s

theorem row15a144n2 : Block 15 144 2 :=
  @merge 15 144 1 1 row15a144n1 row15a145n1

theorem part15a146s000 : Part 15 146 [false,false,false] :=
  @free_part 146 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a146s000)

theorem part15a146s100 : Part 15 146 [true,false,false] :=
  @free_part 146 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a146s100)

theorem part15a146s00 : Part 15 146 [false,false] :=
  @combine 15 146 [false,false] (by decide) part15a146s000 part15a146s100

theorem part15a146s010 : Part 15 146 [false,true,false] :=
  @free_part 146 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a146s010)

theorem part15a146s110 : Part 15 146 [true,true,false] :=
  @free_part 146 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a146s110)

theorem part15a146s10 : Part 15 146 [true,false] :=
  @combine 15 146 [true,false] (by decide) part15a146s010 part15a146s110

theorem part15a146s0 : Part 15 146 [false] :=
  @combine 15 146 [false] (by decide) part15a146s00 part15a146s10

theorem part15a146s001 : Part 15 146 [false,false,true] :=
  @free_part 146 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a146s001)

theorem part15a146s101 : Part 15 146 [true,false,true] :=
  @free_part 146 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a146s101)

theorem part15a146s01 : Part 15 146 [false,true] :=
  @combine 15 146 [false,true] (by decide) part15a146s001 part15a146s101

theorem part15a146s011 : Part 15 146 [false,true,true] :=
  @free_part 146 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a146s011)

theorem part15a146s111 : Part 15 146 [true,true,true] :=
  @free_part 146 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a146s111)

theorem part15a146s11 : Part 15 146 [true,true] :=
  @combine 15 146 [true,true] (by decide) part15a146s011 part15a146s111

theorem part15a146s1 : Part 15 146 [true] :=
  @combine 15 146 [true] (by decide) part15a146s01 part15a146s11

theorem part15a146s : Part 15 146 [] :=
  @combine 15 146 [] (by decide) part15a146s0 part15a146s1

theorem row15a146n1 : Block 15 146 1 :=
  by
    intro i hl hu
    rw [show i=146 by omega]
    exact finish part15a146s

theorem part15a147s000 : Part 15 147 [false,false,false] :=
  @free_part 147 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a147s000)

theorem part15a147s100 : Part 15 147 [true,false,false] :=
  @free_part 147 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a147s100)

theorem part15a147s00 : Part 15 147 [false,false] :=
  @combine 15 147 [false,false] (by decide) part15a147s000 part15a147s100

theorem part15a147s010 : Part 15 147 [false,true,false] :=
  @free_part 147 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a147s010)

theorem part15a147s110 : Part 15 147 [true,true,false] :=
  @free_part 147 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a147s110)

theorem part15a147s10 : Part 15 147 [true,false] :=
  @combine 15 147 [true,false] (by decide) part15a147s010 part15a147s110

theorem part15a147s0 : Part 15 147 [false] :=
  @combine 15 147 [false] (by decide) part15a147s00 part15a147s10

theorem part15a147s001 : Part 15 147 [false,false,true] :=
  @free_part 147 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a147s001)

theorem part15a147s101 : Part 15 147 [true,false,true] :=
  @free_part 147 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a147s101)

theorem part15a147s01 : Part 15 147 [false,true] :=
  @combine 15 147 [false,true] (by decide) part15a147s001 part15a147s101

theorem part15a147s011 : Part 15 147 [false,true,true] :=
  @free_part 147 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a147s011)

theorem part15a147s111 : Part 15 147 [true,true,true] :=
  @free_part 147 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a147s111)

theorem part15a147s11 : Part 15 147 [true,true] :=
  @combine 15 147 [true,true] (by decide) part15a147s011 part15a147s111

theorem part15a147s1 : Part 15 147 [true] :=
  @combine 15 147 [true] (by decide) part15a147s01 part15a147s11

theorem part15a147s : Part 15 147 [] :=
  @combine 15 147 [] (by decide) part15a147s0 part15a147s1

theorem row15a147n1 : Block 15 147 1 :=
  by
    intro i hl hu
    rw [show i=147 by omega]
    exact finish part15a147s

theorem row15a146n2 : Block 15 146 2 :=
  @merge 15 146 1 1 row15a146n1 row15a147n1

theorem row15a144n4 : Block 15 144 4 :=
  @merge 15 144 2 2 row15a144n2 row15a146n2

theorem part15a148s000 : Part 15 148 [false,false,false] :=
  @free_part 148 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a148s000)

theorem part15a148s100 : Part 15 148 [true,false,false] :=
  @free_part 148 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a148s100)

theorem part15a148s00 : Part 15 148 [false,false] :=
  @combine 15 148 [false,false] (by decide) part15a148s000 part15a148s100

theorem part15a148s010 : Part 15 148 [false,true,false] :=
  @free_part 148 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a148s010)

theorem part15a148s110 : Part 15 148 [true,true,false] :=
  @free_part 148 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a148s110)

theorem part15a148s10 : Part 15 148 [true,false] :=
  @combine 15 148 [true,false] (by decide) part15a148s010 part15a148s110

theorem part15a148s0 : Part 15 148 [false] :=
  @combine 15 148 [false] (by decide) part15a148s00 part15a148s10

theorem part15a148s001 : Part 15 148 [false,false,true] :=
  @free_part 148 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a148s001)

theorem part15a148s101 : Part 15 148 [true,false,true] :=
  @free_part 148 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a148s101)

theorem part15a148s01 : Part 15 148 [false,true] :=
  @combine 15 148 [false,true] (by decide) part15a148s001 part15a148s101

theorem part15a148s011 : Part 15 148 [false,true,true] :=
  @free_part 148 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a148s011)

theorem part15a148s111 : Part 15 148 [true,true,true] :=
  @free_part 148 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a148s111)

theorem part15a148s11 : Part 15 148 [true,true] :=
  @combine 15 148 [true,true] (by decide) part15a148s011 part15a148s111

theorem part15a148s1 : Part 15 148 [true] :=
  @combine 15 148 [true] (by decide) part15a148s01 part15a148s11

theorem part15a148s : Part 15 148 [] :=
  @combine 15 148 [] (by decide) part15a148s0 part15a148s1

theorem row15a148n1 : Block 15 148 1 :=
  by
    intro i hl hu
    rw [show i=148 by omega]
    exact finish part15a148s

theorem part15a149s000 : Part 15 149 [false,false,false] :=
  @free_part 149 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a149s000)

theorem part15a149s100 : Part 15 149 [true,false,false] :=
  @free_part 149 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a149s100)

theorem part15a149s00 : Part 15 149 [false,false] :=
  @combine 15 149 [false,false] (by decide) part15a149s000 part15a149s100

theorem part15a149s010 : Part 15 149 [false,true,false] :=
  @free_part 149 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a149s010)

theorem part15a149s110 : Part 15 149 [true,true,false] :=
  @free_part 149 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a149s110)

theorem part15a149s10 : Part 15 149 [true,false] :=
  @combine 15 149 [true,false] (by decide) part15a149s010 part15a149s110

theorem part15a149s0 : Part 15 149 [false] :=
  @combine 15 149 [false] (by decide) part15a149s00 part15a149s10

theorem part15a149s001 : Part 15 149 [false,false,true] :=
  @free_part 149 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a149s001)

theorem part15a149s101 : Part 15 149 [true,false,true] :=
  @free_part 149 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a149s101)

theorem part15a149s01 : Part 15 149 [false,true] :=
  @combine 15 149 [false,true] (by decide) part15a149s001 part15a149s101

theorem part15a149s011 : Part 15 149 [false,true,true] :=
  @free_part 149 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a149s011)

theorem part15a149s111 : Part 15 149 [true,true,true] :=
  @free_part 149 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a149s111)

theorem part15a149s11 : Part 15 149 [true,true] :=
  @combine 15 149 [true,true] (by decide) part15a149s011 part15a149s111

theorem part15a149s1 : Part 15 149 [true] :=
  @combine 15 149 [true] (by decide) part15a149s01 part15a149s11

theorem part15a149s : Part 15 149 [] :=
  @combine 15 149 [] (by decide) part15a149s0 part15a149s1

theorem row15a149n1 : Block 15 149 1 :=
  by
    intro i hl hu
    rw [show i=149 by omega]
    exact finish part15a149s

theorem row15a148n2 : Block 15 148 2 :=
  @merge 15 148 1 1 row15a148n1 row15a149n1

theorem part15a150s000 : Part 15 150 [false,false,false] :=
  @free_part 150 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a150s000)

theorem part15a150s100 : Part 15 150 [true,false,false] :=
  @free_part 150 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a150s100)

theorem part15a150s00 : Part 15 150 [false,false] :=
  @combine 15 150 [false,false] (by decide) part15a150s000 part15a150s100

theorem part15a150s010 : Part 15 150 [false,true,false] :=
  @free_part 150 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a150s010)

theorem part15a150s110 : Part 15 150 [true,true,false] :=
  @free_part 150 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a150s110)

theorem part15a150s10 : Part 15 150 [true,false] :=
  @combine 15 150 [true,false] (by decide) part15a150s010 part15a150s110

theorem part15a150s0 : Part 15 150 [false] :=
  @combine 15 150 [false] (by decide) part15a150s00 part15a150s10

theorem part15a150s001 : Part 15 150 [false,false,true] :=
  @free_part 150 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a150s001)

theorem part15a150s101 : Part 15 150 [true,false,true] :=
  @free_part 150 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a150s101)

theorem part15a150s01 : Part 15 150 [false,true] :=
  @combine 15 150 [false,true] (by decide) part15a150s001 part15a150s101

theorem part15a150s011 : Part 15 150 [false,true,true] :=
  @free_part 150 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a150s011)

theorem part15a150s111 : Part 15 150 [true,true,true] :=
  @free_part 150 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a150s111)

theorem part15a150s11 : Part 15 150 [true,true] :=
  @combine 15 150 [true,true] (by decide) part15a150s011 part15a150s111

theorem part15a150s1 : Part 15 150 [true] :=
  @combine 15 150 [true] (by decide) part15a150s01 part15a150s11

theorem part15a150s : Part 15 150 [] :=
  @combine 15 150 [] (by decide) part15a150s0 part15a150s1

theorem row15a150n1 : Block 15 150 1 :=
  by
    intro i hl hu
    rw [show i=150 by omega]
    exact finish part15a150s

theorem part15a151s000 : Part 15 151 [false,false,false] :=
  @free_part 151 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a151s000)

theorem part15a151s100 : Part 15 151 [true,false,false] :=
  @free_part 151 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a151s100)

theorem part15a151s00 : Part 15 151 [false,false] :=
  @combine 15 151 [false,false] (by decide) part15a151s000 part15a151s100

theorem part15a151s010 : Part 15 151 [false,true,false] :=
  @free_part 151 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a151s010)

theorem part15a151s110 : Part 15 151 [true,true,false] :=
  @free_part 151 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a151s110)

theorem part15a151s10 : Part 15 151 [true,false] :=
  @combine 15 151 [true,false] (by decide) part15a151s010 part15a151s110

theorem part15a151s0 : Part 15 151 [false] :=
  @combine 15 151 [false] (by decide) part15a151s00 part15a151s10

theorem part15a151s001 : Part 15 151 [false,false,true] :=
  @free_part 151 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a151s001)

theorem part15a151s101 : Part 15 151 [true,false,true] :=
  @free_part 151 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a151s101)

theorem part15a151s01 : Part 15 151 [false,true] :=
  @combine 15 151 [false,true] (by decide) part15a151s001 part15a151s101

theorem part15a151s011 : Part 15 151 [false,true,true] :=
  @free_part 151 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a151s011)

theorem part15a151s111 : Part 15 151 [true,true,true] :=
  @free_part 151 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a151s111)

theorem part15a151s11 : Part 15 151 [true,true] :=
  @combine 15 151 [true,true] (by decide) part15a151s011 part15a151s111

theorem part15a151s1 : Part 15 151 [true] :=
  @combine 15 151 [true] (by decide) part15a151s01 part15a151s11

theorem part15a151s : Part 15 151 [] :=
  @combine 15 151 [] (by decide) part15a151s0 part15a151s1

theorem row15a151n1 : Block 15 151 1 :=
  by
    intro i hl hu
    rw [show i=151 by omega]
    exact finish part15a151s

theorem row15a150n2 : Block 15 150 2 :=
  @merge 15 150 1 1 row15a150n1 row15a151n1

theorem row15a148n4 : Block 15 148 4 :=
  @merge 15 148 2 2 row15a148n2 row15a150n2

theorem row15a144n8 : Block 15 144 8 :=
  @merge 15 144 4 4 row15a144n4 row15a148n4

theorem row15a137n15 : Block 15 137 15 :=
  @merge 15 137 7 8 row15a137n7 row15a144n8

theorem part15a152s000 : Part 15 152 [false,false,false] :=
  @free_part 152 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a152s000)

theorem part15a152s100 : Part 15 152 [true,false,false] :=
  @free_part 152 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a152s100)

theorem part15a152s00 : Part 15 152 [false,false] :=
  @combine 15 152 [false,false] (by decide) part15a152s000 part15a152s100

theorem part15a152s010 : Part 15 152 [false,true,false] :=
  @free_part 152 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a152s010)

theorem part15a152s110 : Part 15 152 [true,true,false] :=
  @free_part 152 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a152s110)

theorem part15a152s10 : Part 15 152 [true,false] :=
  @combine 15 152 [true,false] (by decide) part15a152s010 part15a152s110

theorem part15a152s0 : Part 15 152 [false] :=
  @combine 15 152 [false] (by decide) part15a152s00 part15a152s10

theorem part15a152s001 : Part 15 152 [false,false,true] :=
  @free_part 152 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a152s001)

theorem part15a152s101 : Part 15 152 [true,false,true] :=
  @free_part 152 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a152s101)

theorem part15a152s01 : Part 15 152 [false,true] :=
  @combine 15 152 [false,true] (by decide) part15a152s001 part15a152s101

theorem part15a152s011 : Part 15 152 [false,true,true] :=
  @free_part 152 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a152s011)

theorem part15a152s111 : Part 15 152 [true,true,true] :=
  @free_part 152 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a152s111)

theorem part15a152s11 : Part 15 152 [true,true] :=
  @combine 15 152 [true,true] (by decide) part15a152s011 part15a152s111

theorem part15a152s1 : Part 15 152 [true] :=
  @combine 15 152 [true] (by decide) part15a152s01 part15a152s11

theorem part15a152s : Part 15 152 [] :=
  @combine 15 152 [] (by decide) part15a152s0 part15a152s1

theorem row15a152n1 : Block 15 152 1 :=
  by
    intro i hl hu
    rw [show i=152 by omega]
    exact finish part15a152s

theorem part15a153s000 : Part 15 153 [false,false,false] :=
  @free_part 153 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a153s000)

theorem part15a153s100 : Part 15 153 [true,false,false] :=
  @free_part 153 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a153s100)

theorem part15a153s00 : Part 15 153 [false,false] :=
  @combine 15 153 [false,false] (by decide) part15a153s000 part15a153s100

theorem part15a153s010 : Part 15 153 [false,true,false] :=
  @free_part 153 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a153s010)

theorem part15a153s110 : Part 15 153 [true,true,false] :=
  @free_part 153 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a153s110)

theorem part15a153s10 : Part 15 153 [true,false] :=
  @combine 15 153 [true,false] (by decide) part15a153s010 part15a153s110

theorem part15a153s0 : Part 15 153 [false] :=
  @combine 15 153 [false] (by decide) part15a153s00 part15a153s10

theorem part15a153s001 : Part 15 153 [false,false,true] :=
  @free_part 153 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a153s001)

theorem part15a153s101 : Part 15 153 [true,false,true] :=
  @free_part 153 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a153s101)

theorem part15a153s01 : Part 15 153 [false,true] :=
  @combine 15 153 [false,true] (by decide) part15a153s001 part15a153s101

theorem part15a153s011 : Part 15 153 [false,true,true] :=
  @free_part 153 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a153s011)

theorem part15a153s111 : Part 15 153 [true,true,true] :=
  @free_part 153 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a153s111)

theorem part15a153s11 : Part 15 153 [true,true] :=
  @combine 15 153 [true,true] (by decide) part15a153s011 part15a153s111

theorem part15a153s1 : Part 15 153 [true] :=
  @combine 15 153 [true] (by decide) part15a153s01 part15a153s11

theorem part15a153s : Part 15 153 [] :=
  @combine 15 153 [] (by decide) part15a153s0 part15a153s1

theorem row15a153n1 : Block 15 153 1 :=
  by
    intro i hl hu
    rw [show i=153 by omega]
    exact finish part15a153s

theorem part15a154s000 : Part 15 154 [false,false,false] :=
  @free_part 154 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a154s000)

theorem part15a154s100 : Part 15 154 [true,false,false] :=
  @free_part 154 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a154s100)

theorem part15a154s00 : Part 15 154 [false,false] :=
  @combine 15 154 [false,false] (by decide) part15a154s000 part15a154s100

theorem part15a154s010 : Part 15 154 [false,true,false] :=
  @free_part 154 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a154s010)

theorem part15a154s110 : Part 15 154 [true,true,false] :=
  @free_part 154 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a154s110)

theorem part15a154s10 : Part 15 154 [true,false] :=
  @combine 15 154 [true,false] (by decide) part15a154s010 part15a154s110

theorem part15a154s0 : Part 15 154 [false] :=
  @combine 15 154 [false] (by decide) part15a154s00 part15a154s10

theorem part15a154s001 : Part 15 154 [false,false,true] :=
  @free_part 154 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a154s001)

theorem part15a154s101 : Part 15 154 [true,false,true] :=
  @free_part 154 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a154s101)

theorem part15a154s01 : Part 15 154 [false,true] :=
  @combine 15 154 [false,true] (by decide) part15a154s001 part15a154s101

theorem part15a154s011 : Part 15 154 [false,true,true] :=
  @free_part 154 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a154s011)

theorem part15a154s111 : Part 15 154 [true,true,true] :=
  @free_part 154 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a154s111)

theorem part15a154s11 : Part 15 154 [true,true] :=
  @combine 15 154 [true,true] (by decide) part15a154s011 part15a154s111

theorem part15a154s1 : Part 15 154 [true] :=
  @combine 15 154 [true] (by decide) part15a154s01 part15a154s11

theorem part15a154s : Part 15 154 [] :=
  @combine 15 154 [] (by decide) part15a154s0 part15a154s1

theorem row15a154n1 : Block 15 154 1 :=
  by
    intro i hl hu
    rw [show i=154 by omega]
    exact finish part15a154s

theorem row15a153n2 : Block 15 153 2 :=
  @merge 15 153 1 1 row15a153n1 row15a154n1

theorem row15a152n3 : Block 15 152 3 :=
  @merge 15 152 1 2 row15a152n1 row15a153n2

theorem part15a155s000 : Part 15 155 [false,false,false] :=
  @free_part 155 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a155s000)

theorem part15a155s100 : Part 15 155 [true,false,false] :=
  @free_part 155 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a155s100)

theorem part15a155s00 : Part 15 155 [false,false] :=
  @combine 15 155 [false,false] (by decide) part15a155s000 part15a155s100

theorem part15a155s010 : Part 15 155 [false,true,false] :=
  @free_part 155 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a155s010)

theorem part15a155s110 : Part 15 155 [true,true,false] :=
  @free_part 155 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a155s110)

theorem part15a155s10 : Part 15 155 [true,false] :=
  @combine 15 155 [true,false] (by decide) part15a155s010 part15a155s110

theorem part15a155s0 : Part 15 155 [false] :=
  @combine 15 155 [false] (by decide) part15a155s00 part15a155s10

theorem part15a155s001 : Part 15 155 [false,false,true] :=
  @free_part 155 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a155s001)

theorem part15a155s101 : Part 15 155 [true,false,true] :=
  @free_part 155 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a155s101)

theorem part15a155s01 : Part 15 155 [false,true] :=
  @combine 15 155 [false,true] (by decide) part15a155s001 part15a155s101

theorem part15a155s011 : Part 15 155 [false,true,true] :=
  @free_part 155 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a155s011)

theorem part15a155s111 : Part 15 155 [true,true,true] :=
  @free_part 155 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a155s111)

theorem part15a155s11 : Part 15 155 [true,true] :=
  @combine 15 155 [true,true] (by decide) part15a155s011 part15a155s111

theorem part15a155s1 : Part 15 155 [true] :=
  @combine 15 155 [true] (by decide) part15a155s01 part15a155s11

theorem part15a155s : Part 15 155 [] :=
  @combine 15 155 [] (by decide) part15a155s0 part15a155s1

theorem row15a155n1 : Block 15 155 1 :=
  by
    intro i hl hu
    rw [show i=155 by omega]
    exact finish part15a155s

theorem part15a156s000 : Part 15 156 [false,false,false] :=
  @free_part 156 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a156s000)

theorem part15a156s100 : Part 15 156 [true,false,false] :=
  @free_part 156 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a156s100)

theorem part15a156s00 : Part 15 156 [false,false] :=
  @combine 15 156 [false,false] (by decide) part15a156s000 part15a156s100

theorem part15a156s010 : Part 15 156 [false,true,false] :=
  @free_part 156 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a156s010)

theorem part15a156s110 : Part 15 156 [true,true,false] :=
  @free_part 156 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a156s110)

theorem part15a156s10 : Part 15 156 [true,false] :=
  @combine 15 156 [true,false] (by decide) part15a156s010 part15a156s110

theorem part15a156s0 : Part 15 156 [false] :=
  @combine 15 156 [false] (by decide) part15a156s00 part15a156s10

theorem part15a156s001 : Part 15 156 [false,false,true] :=
  @free_part 156 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a156s001)

theorem part15a156s101 : Part 15 156 [true,false,true] :=
  @free_part 156 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a156s101)

theorem part15a156s01 : Part 15 156 [false,true] :=
  @combine 15 156 [false,true] (by decide) part15a156s001 part15a156s101

theorem part15a156s011 : Part 15 156 [false,true,true] :=
  @free_part 156 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a156s011)

theorem part15a156s111 : Part 15 156 [true,true,true] :=
  @free_part 156 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a156s111)

theorem part15a156s11 : Part 15 156 [true,true] :=
  @combine 15 156 [true,true] (by decide) part15a156s011 part15a156s111

theorem part15a156s1 : Part 15 156 [true] :=
  @combine 15 156 [true] (by decide) part15a156s01 part15a156s11

theorem part15a156s : Part 15 156 [] :=
  @combine 15 156 [] (by decide) part15a156s0 part15a156s1

theorem row15a156n1 : Block 15 156 1 :=
  by
    intro i hl hu
    rw [show i=156 by omega]
    exact finish part15a156s

theorem row15a155n2 : Block 15 155 2 :=
  @merge 15 155 1 1 row15a155n1 row15a156n1

theorem part15a157s000 : Part 15 157 [false,false,false] :=
  @free_part 157 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a157s000)

theorem part15a157s100 : Part 15 157 [true,false,false] :=
  @free_part 157 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a157s100)

theorem part15a157s00 : Part 15 157 [false,false] :=
  @combine 15 157 [false,false] (by decide) part15a157s000 part15a157s100

theorem part15a157s010 : Part 15 157 [false,true,false] :=
  @free_part 157 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a157s010)

theorem part15a157s110 : Part 15 157 [true,true,false] :=
  @free_part 157 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a157s110)

theorem part15a157s10 : Part 15 157 [true,false] :=
  @combine 15 157 [true,false] (by decide) part15a157s010 part15a157s110

theorem part15a157s0 : Part 15 157 [false] :=
  @combine 15 157 [false] (by decide) part15a157s00 part15a157s10

theorem part15a157s001 : Part 15 157 [false,false,true] :=
  @free_part 157 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a157s001)

theorem part15a157s101 : Part 15 157 [true,false,true] :=
  @free_part 157 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a157s101)

theorem part15a157s01 : Part 15 157 [false,true] :=
  @combine 15 157 [false,true] (by decide) part15a157s001 part15a157s101

theorem part15a157s011 : Part 15 157 [false,true,true] :=
  @free_part 157 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a157s011)

theorem part15a157s111 : Part 15 157 [true,true,true] :=
  @free_part 157 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a157s111)

theorem part15a157s11 : Part 15 157 [true,true] :=
  @combine 15 157 [true,true] (by decide) part15a157s011 part15a157s111

theorem part15a157s1 : Part 15 157 [true] :=
  @combine 15 157 [true] (by decide) part15a157s01 part15a157s11

theorem part15a157s : Part 15 157 [] :=
  @combine 15 157 [] (by decide) part15a157s0 part15a157s1

theorem row15a157n1 : Block 15 157 1 :=
  by
    intro i hl hu
    rw [show i=157 by omega]
    exact finish part15a157s

theorem part15a158s000 : Part 15 158 [false,false,false] :=
  @free_part 158 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a158s000)

theorem part15a158s100 : Part 15 158 [true,false,false] :=
  @free_part 158 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a158s100)

theorem part15a158s00 : Part 15 158 [false,false] :=
  @combine 15 158 [false,false] (by decide) part15a158s000 part15a158s100

theorem part15a158s010 : Part 15 158 [false,true,false] :=
  @free_part 158 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a158s010)

theorem part15a158s110 : Part 15 158 [true,true,false] :=
  @free_part 158 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a158s110)

theorem part15a158s10 : Part 15 158 [true,false] :=
  @combine 15 158 [true,false] (by decide) part15a158s010 part15a158s110

theorem part15a158s0 : Part 15 158 [false] :=
  @combine 15 158 [false] (by decide) part15a158s00 part15a158s10

theorem part15a158s001 : Part 15 158 [false,false,true] :=
  @free_part 158 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a158s001)

theorem part15a158s101 : Part 15 158 [true,false,true] :=
  @free_part 158 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a158s101)

theorem part15a158s01 : Part 15 158 [false,true] :=
  @combine 15 158 [false,true] (by decide) part15a158s001 part15a158s101

theorem part15a158s011 : Part 15 158 [false,true,true] :=
  @free_part 158 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a158s011)

theorem part15a158s111 : Part 15 158 [true,true,true] :=
  @free_part 158 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a158s111)

theorem part15a158s11 : Part 15 158 [true,true] :=
  @combine 15 158 [true,true] (by decide) part15a158s011 part15a158s111

theorem part15a158s1 : Part 15 158 [true] :=
  @combine 15 158 [true] (by decide) part15a158s01 part15a158s11

theorem part15a158s : Part 15 158 [] :=
  @combine 15 158 [] (by decide) part15a158s0 part15a158s1

theorem row15a158n1 : Block 15 158 1 :=
  by
    intro i hl hu
    rw [show i=158 by omega]
    exact finish part15a158s

theorem row15a157n2 : Block 15 157 2 :=
  @merge 15 157 1 1 row15a157n1 row15a158n1

theorem row15a155n4 : Block 15 155 4 :=
  @merge 15 155 2 2 row15a155n2 row15a157n2

theorem row15a152n7 : Block 15 152 7 :=
  @merge 15 152 3 4 row15a152n3 row15a155n4

theorem part15a159s000 : Part 15 159 [false,false,false] :=
  @free_part 159 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a159s000)

theorem part15a159s100 : Part 15 159 [true,false,false] :=
  @free_part 159 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a159s100)

theorem part15a159s00 : Part 15 159 [false,false] :=
  @combine 15 159 [false,false] (by decide) part15a159s000 part15a159s100

theorem part15a159s010 : Part 15 159 [false,true,false] :=
  @free_part 159 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a159s010)

theorem part15a159s110 : Part 15 159 [true,true,false] :=
  @free_part 159 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a159s110)

theorem part15a159s10 : Part 15 159 [true,false] :=
  @combine 15 159 [true,false] (by decide) part15a159s010 part15a159s110

theorem part15a159s0 : Part 15 159 [false] :=
  @combine 15 159 [false] (by decide) part15a159s00 part15a159s10

theorem part15a159s001 : Part 15 159 [false,false,true] :=
  @free_part 159 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a159s001)

theorem part15a159s101 : Part 15 159 [true,false,true] :=
  @free_part 159 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a159s101)

theorem part15a159s01 : Part 15 159 [false,true] :=
  @combine 15 159 [false,true] (by decide) part15a159s001 part15a159s101

theorem part15a159s011 : Part 15 159 [false,true,true] :=
  @free_part 159 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a159s011)

theorem part15a159s111 : Part 15 159 [true,true,true] :=
  @free_part 159 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a159s111)

theorem part15a159s11 : Part 15 159 [true,true] :=
  @combine 15 159 [true,true] (by decide) part15a159s011 part15a159s111

theorem part15a159s1 : Part 15 159 [true] :=
  @combine 15 159 [true] (by decide) part15a159s01 part15a159s11

theorem part15a159s : Part 15 159 [] :=
  @combine 15 159 [] (by decide) part15a159s0 part15a159s1

theorem row15a159n1 : Block 15 159 1 :=
  by
    intro i hl hu
    rw [show i=159 by omega]
    exact finish part15a159s

theorem part15a160s000 : Part 15 160 [false,false,false] :=
  @free_part 160 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a160s000)

theorem part15a160s100 : Part 15 160 [true,false,false] :=
  @free_part 160 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a160s100)

theorem part15a160s00 : Part 15 160 [false,false] :=
  @combine 15 160 [false,false] (by decide) part15a160s000 part15a160s100

theorem part15a160s010 : Part 15 160 [false,true,false] :=
  @free_part 160 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a160s010)

theorem part15a160s110 : Part 15 160 [true,true,false] :=
  @free_part 160 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a160s110)

theorem part15a160s10 : Part 15 160 [true,false] :=
  @combine 15 160 [true,false] (by decide) part15a160s010 part15a160s110

theorem part15a160s0 : Part 15 160 [false] :=
  @combine 15 160 [false] (by decide) part15a160s00 part15a160s10

theorem part15a160s001 : Part 15 160 [false,false,true] :=
  @free_part 160 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a160s001)

theorem part15a160s101 : Part 15 160 [true,false,true] :=
  @free_part 160 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a160s101)

theorem part15a160s01 : Part 15 160 [false,true] :=
  @combine 15 160 [false,true] (by decide) part15a160s001 part15a160s101

theorem part15a160s011 : Part 15 160 [false,true,true] :=
  @free_part 160 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a160s011)

theorem part15a160s111 : Part 15 160 [true,true,true] :=
  @free_part 160 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a160s111)

theorem part15a160s11 : Part 15 160 [true,true] :=
  @combine 15 160 [true,true] (by decide) part15a160s011 part15a160s111

theorem part15a160s1 : Part 15 160 [true] :=
  @combine 15 160 [true] (by decide) part15a160s01 part15a160s11

theorem part15a160s : Part 15 160 [] :=
  @combine 15 160 [] (by decide) part15a160s0 part15a160s1

theorem row15a160n1 : Block 15 160 1 :=
  by
    intro i hl hu
    rw [show i=160 by omega]
    exact finish part15a160s

theorem row15a159n2 : Block 15 159 2 :=
  @merge 15 159 1 1 row15a159n1 row15a160n1

theorem part15a161s000 : Part 15 161 [false,false,false] :=
  @free_part 161 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a161s000)

theorem part15a161s100 : Part 15 161 [true,false,false] :=
  @free_part 161 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a161s100)

theorem part15a161s00 : Part 15 161 [false,false] :=
  @combine 15 161 [false,false] (by decide) part15a161s000 part15a161s100

theorem part15a161s010 : Part 15 161 [false,true,false] :=
  @free_part 161 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a161s010)

theorem part15a161s110 : Part 15 161 [true,true,false] :=
  @free_part 161 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a161s110)

theorem part15a161s10 : Part 15 161 [true,false] :=
  @combine 15 161 [true,false] (by decide) part15a161s010 part15a161s110

theorem part15a161s0 : Part 15 161 [false] :=
  @combine 15 161 [false] (by decide) part15a161s00 part15a161s10

theorem part15a161s001 : Part 15 161 [false,false,true] :=
  @free_part 161 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a161s001)

theorem part15a161s101 : Part 15 161 [true,false,true] :=
  @free_part 161 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a161s101)

theorem part15a161s01 : Part 15 161 [false,true] :=
  @combine 15 161 [false,true] (by decide) part15a161s001 part15a161s101

theorem part15a161s011 : Part 15 161 [false,true,true] :=
  @free_part 161 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a161s011)

theorem part15a161s111 : Part 15 161 [true,true,true] :=
  @free_part 161 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a161s111)

theorem part15a161s11 : Part 15 161 [true,true] :=
  @combine 15 161 [true,true] (by decide) part15a161s011 part15a161s111

theorem part15a161s1 : Part 15 161 [true] :=
  @combine 15 161 [true] (by decide) part15a161s01 part15a161s11

theorem part15a161s : Part 15 161 [] :=
  @combine 15 161 [] (by decide) part15a161s0 part15a161s1

theorem row15a161n1 : Block 15 161 1 :=
  by
    intro i hl hu
    rw [show i=161 by omega]
    exact finish part15a161s

theorem part15a162s000 : Part 15 162 [false,false,false] :=
  @free_part 162 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a162s000)

theorem part15a162s100 : Part 15 162 [true,false,false] :=
  @free_part 162 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a162s100)

theorem part15a162s00 : Part 15 162 [false,false] :=
  @combine 15 162 [false,false] (by decide) part15a162s000 part15a162s100

theorem part15a162s010 : Part 15 162 [false,true,false] :=
  @free_part 162 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a162s010)

theorem part15a162s110 : Part 15 162 [true,true,false] :=
  @free_part 162 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a162s110)

theorem part15a162s10 : Part 15 162 [true,false] :=
  @combine 15 162 [true,false] (by decide) part15a162s010 part15a162s110

theorem part15a162s0 : Part 15 162 [false] :=
  @combine 15 162 [false] (by decide) part15a162s00 part15a162s10

theorem part15a162s001 : Part 15 162 [false,false,true] :=
  @free_part 162 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a162s001)

theorem part15a162s101 : Part 15 162 [true,false,true] :=
  @free_part 162 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a162s101)

theorem part15a162s01 : Part 15 162 [false,true] :=
  @combine 15 162 [false,true] (by decide) part15a162s001 part15a162s101

theorem part15a162s011 : Part 15 162 [false,true,true] :=
  @free_part 162 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a162s011)

theorem part15a162s111 : Part 15 162 [true,true,true] :=
  @free_part 162 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a162s111)

theorem part15a162s11 : Part 15 162 [true,true] :=
  @combine 15 162 [true,true] (by decide) part15a162s011 part15a162s111

theorem part15a162s1 : Part 15 162 [true] :=
  @combine 15 162 [true] (by decide) part15a162s01 part15a162s11

theorem part15a162s : Part 15 162 [] :=
  @combine 15 162 [] (by decide) part15a162s0 part15a162s1

theorem row15a162n1 : Block 15 162 1 :=
  by
    intro i hl hu
    rw [show i=162 by omega]
    exact finish part15a162s

theorem row15a161n2 : Block 15 161 2 :=
  @merge 15 161 1 1 row15a161n1 row15a162n1

theorem row15a159n4 : Block 15 159 4 :=
  @merge 15 159 2 2 row15a159n2 row15a161n2

theorem part15a163s000 : Part 15 163 [false,false,false] :=
  @free_part 163 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a163s000)

theorem part15a163s100 : Part 15 163 [true,false,false] :=
  @free_part 163 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a163s100)

theorem part15a163s00 : Part 15 163 [false,false] :=
  @combine 15 163 [false,false] (by decide) part15a163s000 part15a163s100

theorem part15a163s010 : Part 15 163 [false,true,false] :=
  @free_part 163 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a163s010)

theorem part15a163s110 : Part 15 163 [true,true,false] :=
  @free_part 163 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a163s110)

theorem part15a163s10 : Part 15 163 [true,false] :=
  @combine 15 163 [true,false] (by decide) part15a163s010 part15a163s110

theorem part15a163s0 : Part 15 163 [false] :=
  @combine 15 163 [false] (by decide) part15a163s00 part15a163s10

theorem part15a163s001 : Part 15 163 [false,false,true] :=
  @free_part 163 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a163s001)

theorem part15a163s101 : Part 15 163 [true,false,true] :=
  @free_part 163 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a163s101)

theorem part15a163s01 : Part 15 163 [false,true] :=
  @combine 15 163 [false,true] (by decide) part15a163s001 part15a163s101

theorem part15a163s011 : Part 15 163 [false,true,true] :=
  @free_part 163 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a163s011)

theorem part15a163s111 : Part 15 163 [true,true,true] :=
  @free_part 163 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a163s111)

theorem part15a163s11 : Part 15 163 [true,true] :=
  @combine 15 163 [true,true] (by decide) part15a163s011 part15a163s111

theorem part15a163s1 : Part 15 163 [true] :=
  @combine 15 163 [true] (by decide) part15a163s01 part15a163s11

theorem part15a163s : Part 15 163 [] :=
  @combine 15 163 [] (by decide) part15a163s0 part15a163s1

theorem row15a163n1 : Block 15 163 1 :=
  by
    intro i hl hu
    rw [show i=163 by omega]
    exact finish part15a163s

theorem part15a164s000 : Part 15 164 [false,false,false] :=
  @free_part 164 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a164s000)

theorem part15a164s100 : Part 15 164 [true,false,false] :=
  @free_part 164 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a164s100)

theorem part15a164s00 : Part 15 164 [false,false] :=
  @combine 15 164 [false,false] (by decide) part15a164s000 part15a164s100

theorem part15a164s010 : Part 15 164 [false,true,false] :=
  @free_part 164 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a164s010)

theorem part15a164s110 : Part 15 164 [true,true,false] :=
  @free_part 164 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a164s110)

theorem part15a164s10 : Part 15 164 [true,false] :=
  @combine 15 164 [true,false] (by decide) part15a164s010 part15a164s110

theorem part15a164s0 : Part 15 164 [false] :=
  @combine 15 164 [false] (by decide) part15a164s00 part15a164s10

theorem part15a164s001 : Part 15 164 [false,false,true] :=
  @free_part 164 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a164s001)

theorem part15a164s101 : Part 15 164 [true,false,true] :=
  @free_part 164 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a164s101)

theorem part15a164s01 : Part 15 164 [false,true] :=
  @combine 15 164 [false,true] (by decide) part15a164s001 part15a164s101

theorem part15a164s011 : Part 15 164 [false,true,true] :=
  @free_part 164 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a164s011)

theorem part15a164s111 : Part 15 164 [true,true,true] :=
  @free_part 164 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a164s111)

theorem part15a164s11 : Part 15 164 [true,true] :=
  @combine 15 164 [true,true] (by decide) part15a164s011 part15a164s111

theorem part15a164s1 : Part 15 164 [true] :=
  @combine 15 164 [true] (by decide) part15a164s01 part15a164s11

theorem part15a164s : Part 15 164 [] :=
  @combine 15 164 [] (by decide) part15a164s0 part15a164s1

theorem row15a164n1 : Block 15 164 1 :=
  by
    intro i hl hu
    rw [show i=164 by omega]
    exact finish part15a164s

theorem row15a163n2 : Block 15 163 2 :=
  @merge 15 163 1 1 row15a163n1 row15a164n1

theorem part15a165s000 : Part 15 165 [false,false,false] :=
  @free_part 165 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a165s000)

theorem part15a165s100 : Part 15 165 [true,false,false] :=
  @free_part 165 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a165s100)

theorem part15a165s00 : Part 15 165 [false,false] :=
  @combine 15 165 [false,false] (by decide) part15a165s000 part15a165s100

theorem part15a165s010 : Part 15 165 [false,true,false] :=
  @free_part 165 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a165s010)

theorem part15a165s110 : Part 15 165 [true,true,false] :=
  @free_part 165 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a165s110)

theorem part15a165s10 : Part 15 165 [true,false] :=
  @combine 15 165 [true,false] (by decide) part15a165s010 part15a165s110

theorem part15a165s0 : Part 15 165 [false] :=
  @combine 15 165 [false] (by decide) part15a165s00 part15a165s10

theorem part15a165s001 : Part 15 165 [false,false,true] :=
  @free_part 165 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a165s001)

theorem part15a165s101 : Part 15 165 [true,false,true] :=
  @free_part 165 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a165s101)

theorem part15a165s01 : Part 15 165 [false,true] :=
  @combine 15 165 [false,true] (by decide) part15a165s001 part15a165s101

theorem part15a165s011 : Part 15 165 [false,true,true] :=
  @free_part 165 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a165s011)

theorem part15a165s111 : Part 15 165 [true,true,true] :=
  @free_part 165 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a165s111)

theorem part15a165s11 : Part 15 165 [true,true] :=
  @combine 15 165 [true,true] (by decide) part15a165s011 part15a165s111

theorem part15a165s1 : Part 15 165 [true] :=
  @combine 15 165 [true] (by decide) part15a165s01 part15a165s11

theorem part15a165s : Part 15 165 [] :=
  @combine 15 165 [] (by decide) part15a165s0 part15a165s1

theorem row15a165n1 : Block 15 165 1 :=
  by
    intro i hl hu
    rw [show i=165 by omega]
    exact finish part15a165s

theorem part15a166s000 : Part 15 166 [false,false,false] :=
  @free_part 166 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a166s000)

theorem part15a166s100 : Part 15 166 [true,false,false] :=
  @free_part 166 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a166s100)

theorem part15a166s00 : Part 15 166 [false,false] :=
  @combine 15 166 [false,false] (by decide) part15a166s000 part15a166s100

theorem part15a166s010 : Part 15 166 [false,true,false] :=
  @free_part 166 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a166s010)

theorem part15a166s110 : Part 15 166 [true,true,false] :=
  @free_part 166 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a166s110)

theorem part15a166s10 : Part 15 166 [true,false] :=
  @combine 15 166 [true,false] (by decide) part15a166s010 part15a166s110

theorem part15a166s0 : Part 15 166 [false] :=
  @combine 15 166 [false] (by decide) part15a166s00 part15a166s10

theorem part15a166s001 : Part 15 166 [false,false,true] :=
  @free_part 166 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a166s001)

theorem part15a166s101 : Part 15 166 [true,false,true] :=
  @free_part 166 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a166s101)

theorem part15a166s01 : Part 15 166 [false,true] :=
  @combine 15 166 [false,true] (by decide) part15a166s001 part15a166s101

theorem part15a166s011 : Part 15 166 [false,true,true] :=
  @free_part 166 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a166s011)

theorem part15a166s111 : Part 15 166 [true,true,true] :=
  @free_part 166 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a166s111)

theorem part15a166s11 : Part 15 166 [true,true] :=
  @combine 15 166 [true,true] (by decide) part15a166s011 part15a166s111

theorem part15a166s1 : Part 15 166 [true] :=
  @combine 15 166 [true] (by decide) part15a166s01 part15a166s11

theorem part15a166s : Part 15 166 [] :=
  @combine 15 166 [] (by decide) part15a166s0 part15a166s1

theorem row15a166n1 : Block 15 166 1 :=
  by
    intro i hl hu
    rw [show i=166 by omega]
    exact finish part15a166s

theorem row15a165n2 : Block 15 165 2 :=
  @merge 15 165 1 1 row15a165n1 row15a166n1

theorem row15a163n4 : Block 15 163 4 :=
  @merge 15 163 2 2 row15a163n2 row15a165n2

theorem row15a159n8 : Block 15 159 8 :=
  @merge 15 159 4 4 row15a159n4 row15a163n4

theorem row15a152n15 : Block 15 152 15 :=
  @merge 15 152 7 8 row15a152n7 row15a159n8

theorem part15a167s000 : Part 15 167 [false,false,false] :=
  @free_part 167 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a167s000)

theorem part15a167s100 : Part 15 167 [true,false,false] :=
  @free_part 167 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a167s100)

theorem part15a167s00 : Part 15 167 [false,false] :=
  @combine 15 167 [false,false] (by decide) part15a167s000 part15a167s100

theorem part15a167s010 : Part 15 167 [false,true,false] :=
  @free_part 167 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a167s010)

theorem part15a167s110 : Part 15 167 [true,true,false] :=
  @free_part 167 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a167s110)

theorem part15a167s10 : Part 15 167 [true,false] :=
  @combine 15 167 [true,false] (by decide) part15a167s010 part15a167s110

theorem part15a167s0 : Part 15 167 [false] :=
  @combine 15 167 [false] (by decide) part15a167s00 part15a167s10

theorem part15a167s001 : Part 15 167 [false,false,true] :=
  @free_part 167 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a167s001)

theorem part15a167s101 : Part 15 167 [true,false,true] :=
  @free_part 167 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a167s101)

theorem part15a167s01 : Part 15 167 [false,true] :=
  @combine 15 167 [false,true] (by decide) part15a167s001 part15a167s101

theorem part15a167s011 : Part 15 167 [false,true,true] :=
  @free_part 167 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a167s011)

theorem part15a167s111 : Part 15 167 [true,true,true] :=
  @free_part 167 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a167s111)

theorem part15a167s11 : Part 15 167 [true,true] :=
  @combine 15 167 [true,true] (by decide) part15a167s011 part15a167s111

theorem part15a167s1 : Part 15 167 [true] :=
  @combine 15 167 [true] (by decide) part15a167s01 part15a167s11

theorem part15a167s : Part 15 167 [] :=
  @combine 15 167 [] (by decide) part15a167s0 part15a167s1

theorem row15a167n1 : Block 15 167 1 :=
  by
    intro i hl hu
    rw [show i=167 by omega]
    exact finish part15a167s

theorem part15a168s000 : Part 15 168 [false,false,false] :=
  @free_part 168 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a168s000)

theorem part15a168s100 : Part 15 168 [true,false,false] :=
  @free_part 168 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a168s100)

theorem part15a168s00 : Part 15 168 [false,false] :=
  @combine 15 168 [false,false] (by decide) part15a168s000 part15a168s100

theorem part15a168s010 : Part 15 168 [false,true,false] :=
  @free_part 168 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a168s010)

theorem part15a168s110 : Part 15 168 [true,true,false] :=
  @free_part 168 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a168s110)

theorem part15a168s10 : Part 15 168 [true,false] :=
  @combine 15 168 [true,false] (by decide) part15a168s010 part15a168s110

theorem part15a168s0 : Part 15 168 [false] :=
  @combine 15 168 [false] (by decide) part15a168s00 part15a168s10

theorem part15a168s001 : Part 15 168 [false,false,true] :=
  @free_part 168 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a168s001)

theorem part15a168s101 : Part 15 168 [true,false,true] :=
  @free_part 168 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a168s101)

theorem part15a168s01 : Part 15 168 [false,true] :=
  @combine 15 168 [false,true] (by decide) part15a168s001 part15a168s101

theorem part15a168s011 : Part 15 168 [false,true,true] :=
  @free_part 168 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a168s011)

theorem part15a168s111 : Part 15 168 [true,true,true] :=
  @free_part 168 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a168s111)

theorem part15a168s11 : Part 15 168 [true,true] :=
  @combine 15 168 [true,true] (by decide) part15a168s011 part15a168s111

theorem part15a168s1 : Part 15 168 [true] :=
  @combine 15 168 [true] (by decide) part15a168s01 part15a168s11

theorem part15a168s : Part 15 168 [] :=
  @combine 15 168 [] (by decide) part15a168s0 part15a168s1

theorem row15a168n1 : Block 15 168 1 :=
  by
    intro i hl hu
    rw [show i=168 by omega]
    exact finish part15a168s

theorem part15a169s000 : Part 15 169 [false,false,false] :=
  @free_part 169 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a169s000)

theorem part15a169s100 : Part 15 169 [true,false,false] :=
  @free_part 169 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a169s100)

theorem part15a169s00 : Part 15 169 [false,false] :=
  @combine 15 169 [false,false] (by decide) part15a169s000 part15a169s100

theorem part15a169s010 : Part 15 169 [false,true,false] :=
  @free_part 169 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a169s010)

theorem part15a169s110 : Part 15 169 [true,true,false] :=
  @free_part 169 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a169s110)

theorem part15a169s10 : Part 15 169 [true,false] :=
  @combine 15 169 [true,false] (by decide) part15a169s010 part15a169s110

theorem part15a169s0 : Part 15 169 [false] :=
  @combine 15 169 [false] (by decide) part15a169s00 part15a169s10

theorem part15a169s001 : Part 15 169 [false,false,true] :=
  @free_part 169 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a169s001)

theorem part15a169s101 : Part 15 169 [true,false,true] :=
  @free_part 169 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a169s101)

theorem part15a169s01 : Part 15 169 [false,true] :=
  @combine 15 169 [false,true] (by decide) part15a169s001 part15a169s101

theorem part15a169s011 : Part 15 169 [false,true,true] :=
  @free_part 169 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a169s011)

theorem part15a169s111 : Part 15 169 [true,true,true] :=
  @free_part 169 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a169s111)

theorem part15a169s11 : Part 15 169 [true,true] :=
  @combine 15 169 [true,true] (by decide) part15a169s011 part15a169s111

theorem part15a169s1 : Part 15 169 [true] :=
  @combine 15 169 [true] (by decide) part15a169s01 part15a169s11

theorem part15a169s : Part 15 169 [] :=
  @combine 15 169 [] (by decide) part15a169s0 part15a169s1

theorem row15a169n1 : Block 15 169 1 :=
  by
    intro i hl hu
    rw [show i=169 by omega]
    exact finish part15a169s

theorem row15a168n2 : Block 15 168 2 :=
  @merge 15 168 1 1 row15a168n1 row15a169n1

theorem row15a167n3 : Block 15 167 3 :=
  @merge 15 167 1 2 row15a167n1 row15a168n2

theorem part15a170s000 : Part 15 170 [false,false,false] :=
  @free_part 170 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a170s000)

theorem part15a170s100 : Part 15 170 [true,false,false] :=
  @free_part 170 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a170s100)

theorem part15a170s00 : Part 15 170 [false,false] :=
  @combine 15 170 [false,false] (by decide) part15a170s000 part15a170s100

theorem part15a170s010 : Part 15 170 [false,true,false] :=
  @free_part 170 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a170s010)

theorem part15a170s110 : Part 15 170 [true,true,false] :=
  @free_part 170 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a170s110)

theorem part15a170s10 : Part 15 170 [true,false] :=
  @combine 15 170 [true,false] (by decide) part15a170s010 part15a170s110

theorem part15a170s0 : Part 15 170 [false] :=
  @combine 15 170 [false] (by decide) part15a170s00 part15a170s10

theorem part15a170s001 : Part 15 170 [false,false,true] :=
  @free_part 170 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a170s001)

theorem part15a170s101 : Part 15 170 [true,false,true] :=
  @free_part 170 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a170s101)

theorem part15a170s01 : Part 15 170 [false,true] :=
  @combine 15 170 [false,true] (by decide) part15a170s001 part15a170s101

theorem part15a170s011 : Part 15 170 [false,true,true] :=
  @free_part 170 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a170s011)

theorem part15a170s111 : Part 15 170 [true,true,true] :=
  @free_part 170 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a170s111)

theorem part15a170s11 : Part 15 170 [true,true] :=
  @combine 15 170 [true,true] (by decide) part15a170s011 part15a170s111

theorem part15a170s1 : Part 15 170 [true] :=
  @combine 15 170 [true] (by decide) part15a170s01 part15a170s11

theorem part15a170s : Part 15 170 [] :=
  @combine 15 170 [] (by decide) part15a170s0 part15a170s1

theorem row15a170n1 : Block 15 170 1 :=
  by
    intro i hl hu
    rw [show i=170 by omega]
    exact finish part15a170s

theorem part15a171s000 : Part 15 171 [false,false,false] :=
  @free_part 171 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a171s000)

theorem part15a171s100 : Part 15 171 [true,false,false] :=
  @free_part 171 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a171s100)

theorem part15a171s00 : Part 15 171 [false,false] :=
  @combine 15 171 [false,false] (by decide) part15a171s000 part15a171s100

theorem part15a171s010 : Part 15 171 [false,true,false] :=
  @free_part 171 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a171s010)

theorem part15a171s110 : Part 15 171 [true,true,false] :=
  @free_part 171 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a171s110)

theorem part15a171s10 : Part 15 171 [true,false] :=
  @combine 15 171 [true,false] (by decide) part15a171s010 part15a171s110

theorem part15a171s0 : Part 15 171 [false] :=
  @combine 15 171 [false] (by decide) part15a171s00 part15a171s10

theorem part15a171s001 : Part 15 171 [false,false,true] :=
  @free_part 171 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a171s001)

theorem part15a171s101 : Part 15 171 [true,false,true] :=
  @free_part 171 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a171s101)

theorem part15a171s01 : Part 15 171 [false,true] :=
  @combine 15 171 [false,true] (by decide) part15a171s001 part15a171s101

theorem part15a171s011 : Part 15 171 [false,true,true] :=
  @free_part 171 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a171s011)

theorem part15a171s111 : Part 15 171 [true,true,true] :=
  @free_part 171 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a171s111)

theorem part15a171s11 : Part 15 171 [true,true] :=
  @combine 15 171 [true,true] (by decide) part15a171s011 part15a171s111

theorem part15a171s1 : Part 15 171 [true] :=
  @combine 15 171 [true] (by decide) part15a171s01 part15a171s11

theorem part15a171s : Part 15 171 [] :=
  @combine 15 171 [] (by decide) part15a171s0 part15a171s1

theorem row15a171n1 : Block 15 171 1 :=
  by
    intro i hl hu
    rw [show i=171 by omega]
    exact finish part15a171s

theorem row15a170n2 : Block 15 170 2 :=
  @merge 15 170 1 1 row15a170n1 row15a171n1

theorem part15a172s000 : Part 15 172 [false,false,false] :=
  @free_part 172 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a172s000)

theorem part15a172s100 : Part 15 172 [true,false,false] :=
  @free_part 172 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a172s100)

theorem part15a172s00 : Part 15 172 [false,false] :=
  @combine 15 172 [false,false] (by decide) part15a172s000 part15a172s100

theorem part15a172s010 : Part 15 172 [false,true,false] :=
  @free_part 172 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a172s010)

theorem part15a172s110 : Part 15 172 [true,true,false] :=
  @free_part 172 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a172s110)

theorem part15a172s10 : Part 15 172 [true,false] :=
  @combine 15 172 [true,false] (by decide) part15a172s010 part15a172s110

theorem part15a172s0 : Part 15 172 [false] :=
  @combine 15 172 [false] (by decide) part15a172s00 part15a172s10

theorem part15a172s001 : Part 15 172 [false,false,true] :=
  @free_part 172 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a172s001)

theorem part15a172s101 : Part 15 172 [true,false,true] :=
  @free_part 172 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a172s101)

theorem part15a172s01 : Part 15 172 [false,true] :=
  @combine 15 172 [false,true] (by decide) part15a172s001 part15a172s101

theorem part15a172s011 : Part 15 172 [false,true,true] :=
  @free_part 172 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a172s011)

theorem part15a172s111 : Part 15 172 [true,true,true] :=
  @free_part 172 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a172s111)

theorem part15a172s11 : Part 15 172 [true,true] :=
  @combine 15 172 [true,true] (by decide) part15a172s011 part15a172s111

theorem part15a172s1 : Part 15 172 [true] :=
  @combine 15 172 [true] (by decide) part15a172s01 part15a172s11

theorem part15a172s : Part 15 172 [] :=
  @combine 15 172 [] (by decide) part15a172s0 part15a172s1

theorem row15a172n1 : Block 15 172 1 :=
  by
    intro i hl hu
    rw [show i=172 by omega]
    exact finish part15a172s

theorem part15a173s000 : Part 15 173 [false,false,false] :=
  @free_part 173 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a173s000)

theorem part15a173s100 : Part 15 173 [true,false,false] :=
  @free_part 173 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a173s100)

theorem part15a173s00 : Part 15 173 [false,false] :=
  @combine 15 173 [false,false] (by decide) part15a173s000 part15a173s100

theorem part15a173s010 : Part 15 173 [false,true,false] :=
  @free_part 173 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a173s010)

theorem part15a173s110 : Part 15 173 [true,true,false] :=
  @free_part 173 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a173s110)

theorem part15a173s10 : Part 15 173 [true,false] :=
  @combine 15 173 [true,false] (by decide) part15a173s010 part15a173s110

theorem part15a173s0 : Part 15 173 [false] :=
  @combine 15 173 [false] (by decide) part15a173s00 part15a173s10

theorem part15a173s001 : Part 15 173 [false,false,true] :=
  @free_part 173 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a173s001)

theorem part15a173s101 : Part 15 173 [true,false,true] :=
  @free_part 173 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a173s101)

theorem part15a173s01 : Part 15 173 [false,true] :=
  @combine 15 173 [false,true] (by decide) part15a173s001 part15a173s101

theorem part15a173s011 : Part 15 173 [false,true,true] :=
  @free_part 173 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a173s011)

theorem part15a173s111 : Part 15 173 [true,true,true] :=
  @free_part 173 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a173s111)

theorem part15a173s11 : Part 15 173 [true,true] :=
  @combine 15 173 [true,true] (by decide) part15a173s011 part15a173s111

theorem part15a173s1 : Part 15 173 [true] :=
  @combine 15 173 [true] (by decide) part15a173s01 part15a173s11

theorem part15a173s : Part 15 173 [] :=
  @combine 15 173 [] (by decide) part15a173s0 part15a173s1

theorem row15a173n1 : Block 15 173 1 :=
  by
    intro i hl hu
    rw [show i=173 by omega]
    exact finish part15a173s

theorem row15a172n2 : Block 15 172 2 :=
  @merge 15 172 1 1 row15a172n1 row15a173n1

theorem row15a170n4 : Block 15 170 4 :=
  @merge 15 170 2 2 row15a170n2 row15a172n2

theorem row15a167n7 : Block 15 167 7 :=
  @merge 15 167 3 4 row15a167n3 row15a170n4

theorem part15a174s000 : Part 15 174 [false,false,false] :=
  @free_part 174 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a174s000)

theorem part15a174s100 : Part 15 174 [true,false,false] :=
  @free_part 174 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a174s100)

theorem part15a174s00 : Part 15 174 [false,false] :=
  @combine 15 174 [false,false] (by decide) part15a174s000 part15a174s100

theorem part15a174s010 : Part 15 174 [false,true,false] :=
  @free_part 174 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a174s010)

theorem part15a174s110 : Part 15 174 [true,true,false] :=
  @free_part 174 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a174s110)

theorem part15a174s10 : Part 15 174 [true,false] :=
  @combine 15 174 [true,false] (by decide) part15a174s010 part15a174s110

theorem part15a174s0 : Part 15 174 [false] :=
  @combine 15 174 [false] (by decide) part15a174s00 part15a174s10

theorem part15a174s001 : Part 15 174 [false,false,true] :=
  @free_part 174 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a174s001)

theorem part15a174s101 : Part 15 174 [true,false,true] :=
  @free_part 174 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a174s101)

theorem part15a174s01 : Part 15 174 [false,true] :=
  @combine 15 174 [false,true] (by decide) part15a174s001 part15a174s101

theorem part15a174s011 : Part 15 174 [false,true,true] :=
  @free_part 174 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a174s011)

theorem part15a174s111 : Part 15 174 [true,true,true] :=
  @free_part 174 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a174s111)

theorem part15a174s11 : Part 15 174 [true,true] :=
  @combine 15 174 [true,true] (by decide) part15a174s011 part15a174s111

theorem part15a174s1 : Part 15 174 [true] :=
  @combine 15 174 [true] (by decide) part15a174s01 part15a174s11

theorem part15a174s : Part 15 174 [] :=
  @combine 15 174 [] (by decide) part15a174s0 part15a174s1

theorem row15a174n1 : Block 15 174 1 :=
  by
    intro i hl hu
    rw [show i=174 by omega]
    exact finish part15a174s

theorem part15a175s000 : Part 15 175 [false,false,false] :=
  @free_part 175 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a175s000)

theorem part15a175s100 : Part 15 175 [true,false,false] :=
  @free_part 175 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a175s100)

theorem part15a175s00 : Part 15 175 [false,false] :=
  @combine 15 175 [false,false] (by decide) part15a175s000 part15a175s100

theorem part15a175s010 : Part 15 175 [false,true,false] :=
  @free_part 175 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a175s010)

theorem part15a175s110 : Part 15 175 [true,true,false] :=
  @free_part 175 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a175s110)

theorem part15a175s10 : Part 15 175 [true,false] :=
  @combine 15 175 [true,false] (by decide) part15a175s010 part15a175s110

theorem part15a175s0 : Part 15 175 [false] :=
  @combine 15 175 [false] (by decide) part15a175s00 part15a175s10

theorem part15a175s001 : Part 15 175 [false,false,true] :=
  @free_part 175 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a175s001)

theorem part15a175s101 : Part 15 175 [true,false,true] :=
  @free_part 175 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a175s101)

theorem part15a175s01 : Part 15 175 [false,true] :=
  @combine 15 175 [false,true] (by decide) part15a175s001 part15a175s101

theorem part15a175s011 : Part 15 175 [false,true,true] :=
  @free_part 175 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a175s011)

theorem part15a175s111 : Part 15 175 [true,true,true] :=
  @free_part 175 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a175s111)

theorem part15a175s11 : Part 15 175 [true,true] :=
  @combine 15 175 [true,true] (by decide) part15a175s011 part15a175s111

theorem part15a175s1 : Part 15 175 [true] :=
  @combine 15 175 [true] (by decide) part15a175s01 part15a175s11

theorem part15a175s : Part 15 175 [] :=
  @combine 15 175 [] (by decide) part15a175s0 part15a175s1

theorem row15a175n1 : Block 15 175 1 :=
  by
    intro i hl hu
    rw [show i=175 by omega]
    exact finish part15a175s

theorem row15a174n2 : Block 15 174 2 :=
  @merge 15 174 1 1 row15a174n1 row15a175n1

theorem part15a176s000 : Part 15 176 [false,false,false] :=
  @free_part 176 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a176s000)

theorem part15a176s100 : Part 15 176 [true,false,false] :=
  @free_part 176 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a176s100)

theorem part15a176s00 : Part 15 176 [false,false] :=
  @combine 15 176 [false,false] (by decide) part15a176s000 part15a176s100

theorem part15a176s010 : Part 15 176 [false,true,false] :=
  @free_part 176 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a176s010)

theorem part15a176s110 : Part 15 176 [true,true,false] :=
  @free_part 176 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a176s110)

theorem part15a176s10 : Part 15 176 [true,false] :=
  @combine 15 176 [true,false] (by decide) part15a176s010 part15a176s110

theorem part15a176s0 : Part 15 176 [false] :=
  @combine 15 176 [false] (by decide) part15a176s00 part15a176s10

theorem part15a176s001 : Part 15 176 [false,false,true] :=
  @free_part 176 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a176s001)

theorem part15a176s101 : Part 15 176 [true,false,true] :=
  @free_part 176 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a176s101)

theorem part15a176s01 : Part 15 176 [false,true] :=
  @combine 15 176 [false,true] (by decide) part15a176s001 part15a176s101

theorem part15a176s011 : Part 15 176 [false,true,true] :=
  @free_part 176 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a176s011)

theorem part15a176s111 : Part 15 176 [true,true,true] :=
  @free_part 176 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a176s111)

theorem part15a176s11 : Part 15 176 [true,true] :=
  @combine 15 176 [true,true] (by decide) part15a176s011 part15a176s111

theorem part15a176s1 : Part 15 176 [true] :=
  @combine 15 176 [true] (by decide) part15a176s01 part15a176s11

theorem part15a176s : Part 15 176 [] :=
  @combine 15 176 [] (by decide) part15a176s0 part15a176s1

theorem row15a176n1 : Block 15 176 1 :=
  by
    intro i hl hu
    rw [show i=176 by omega]
    exact finish part15a176s

theorem part15a177s000 : Part 15 177 [false,false,false] :=
  @free_part 177 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a177s000)

theorem part15a177s100 : Part 15 177 [true,false,false] :=
  @free_part 177 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a177s100)

theorem part15a177s00 : Part 15 177 [false,false] :=
  @combine 15 177 [false,false] (by decide) part15a177s000 part15a177s100

theorem part15a177s010 : Part 15 177 [false,true,false] :=
  @free_part 177 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a177s010)

theorem part15a177s110 : Part 15 177 [true,true,false] :=
  @free_part 177 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a177s110)

theorem part15a177s10 : Part 15 177 [true,false] :=
  @combine 15 177 [true,false] (by decide) part15a177s010 part15a177s110

theorem part15a177s0 : Part 15 177 [false] :=
  @combine 15 177 [false] (by decide) part15a177s00 part15a177s10

theorem part15a177s001 : Part 15 177 [false,false,true] :=
  @free_part 177 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a177s001)

theorem part15a177s101 : Part 15 177 [true,false,true] :=
  @free_part 177 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a177s101)

theorem part15a177s01 : Part 15 177 [false,true] :=
  @combine 15 177 [false,true] (by decide) part15a177s001 part15a177s101

theorem part15a177s011 : Part 15 177 [false,true,true] :=
  @free_part 177 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a177s011)

theorem part15a177s111 : Part 15 177 [true,true,true] :=
  @free_part 177 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a177s111)

theorem part15a177s11 : Part 15 177 [true,true] :=
  @combine 15 177 [true,true] (by decide) part15a177s011 part15a177s111

theorem part15a177s1 : Part 15 177 [true] :=
  @combine 15 177 [true] (by decide) part15a177s01 part15a177s11

theorem part15a177s : Part 15 177 [] :=
  @combine 15 177 [] (by decide) part15a177s0 part15a177s1

theorem row15a177n1 : Block 15 177 1 :=
  by
    intro i hl hu
    rw [show i=177 by omega]
    exact finish part15a177s

theorem row15a176n2 : Block 15 176 2 :=
  @merge 15 176 1 1 row15a176n1 row15a177n1

theorem row15a174n4 : Block 15 174 4 :=
  @merge 15 174 2 2 row15a174n2 row15a176n2

theorem part15a178s000 : Part 15 178 [false,false,false] :=
  @free_part 178 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a178s000)

theorem part15a178s100 : Part 15 178 [true,false,false] :=
  @free_part 178 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a178s100)

theorem part15a178s00 : Part 15 178 [false,false] :=
  @combine 15 178 [false,false] (by decide) part15a178s000 part15a178s100

theorem part15a178s010 : Part 15 178 [false,true,false] :=
  @free_part 178 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a178s010)

theorem part15a178s110 : Part 15 178 [true,true,false] :=
  @free_part 178 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a178s110)

theorem part15a178s10 : Part 15 178 [true,false] :=
  @combine 15 178 [true,false] (by decide) part15a178s010 part15a178s110

theorem part15a178s0 : Part 15 178 [false] :=
  @combine 15 178 [false] (by decide) part15a178s00 part15a178s10

theorem part15a178s001 : Part 15 178 [false,false,true] :=
  @free_part 178 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a178s001)

theorem part15a178s101 : Part 15 178 [true,false,true] :=
  @free_part 178 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a178s101)

theorem part15a178s01 : Part 15 178 [false,true] :=
  @combine 15 178 [false,true] (by decide) part15a178s001 part15a178s101

theorem part15a178s011 : Part 15 178 [false,true,true] :=
  @free_part 178 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a178s011)

theorem part15a178s111 : Part 15 178 [true,true,true] :=
  @free_part 178 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a178s111)

theorem part15a178s11 : Part 15 178 [true,true] :=
  @combine 15 178 [true,true] (by decide) part15a178s011 part15a178s111

theorem part15a178s1 : Part 15 178 [true] :=
  @combine 15 178 [true] (by decide) part15a178s01 part15a178s11

theorem part15a178s : Part 15 178 [] :=
  @combine 15 178 [] (by decide) part15a178s0 part15a178s1

theorem row15a178n1 : Block 15 178 1 :=
  by
    intro i hl hu
    rw [show i=178 by omega]
    exact finish part15a178s

theorem part15a179s000 : Part 15 179 [false,false,false] :=
  @free_part 179 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a179s000)

theorem part15a179s100 : Part 15 179 [true,false,false] :=
  @free_part 179 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a179s100)

theorem part15a179s00 : Part 15 179 [false,false] :=
  @combine 15 179 [false,false] (by decide) part15a179s000 part15a179s100

theorem part15a179s010 : Part 15 179 [false,true,false] :=
  @free_part 179 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a179s010)

theorem part15a179s110 : Part 15 179 [true,true,false] :=
  @free_part 179 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a179s110)

theorem part15a179s10 : Part 15 179 [true,false] :=
  @combine 15 179 [true,false] (by decide) part15a179s010 part15a179s110

theorem part15a179s0 : Part 15 179 [false] :=
  @combine 15 179 [false] (by decide) part15a179s00 part15a179s10

theorem part15a179s001 : Part 15 179 [false,false,true] :=
  @free_part 179 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a179s001)

theorem part15a179s101 : Part 15 179 [true,false,true] :=
  @free_part 179 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a179s101)

theorem part15a179s01 : Part 15 179 [false,true] :=
  @combine 15 179 [false,true] (by decide) part15a179s001 part15a179s101

theorem part15a179s011 : Part 15 179 [false,true,true] :=
  @free_part 179 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a179s011)

theorem part15a179s111 : Part 15 179 [true,true,true] :=
  @free_part 179 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a179s111)

theorem part15a179s11 : Part 15 179 [true,true] :=
  @combine 15 179 [true,true] (by decide) part15a179s011 part15a179s111

theorem part15a179s1 : Part 15 179 [true] :=
  @combine 15 179 [true] (by decide) part15a179s01 part15a179s11

theorem part15a179s : Part 15 179 [] :=
  @combine 15 179 [] (by decide) part15a179s0 part15a179s1

theorem row15a179n1 : Block 15 179 1 :=
  by
    intro i hl hu
    rw [show i=179 by omega]
    exact finish part15a179s

theorem row15a178n2 : Block 15 178 2 :=
  @merge 15 178 1 1 row15a178n1 row15a179n1

theorem part15a180s000 : Part 15 180 [false,false,false] :=
  @free_part 180 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a180s000)

theorem part15a180s100 : Part 15 180 [true,false,false] :=
  @free_part 180 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a180s100)

theorem part15a180s00 : Part 15 180 [false,false] :=
  @combine 15 180 [false,false] (by decide) part15a180s000 part15a180s100

theorem part15a180s010 : Part 15 180 [false,true,false] :=
  @free_part 180 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a180s010)

theorem part15a180s110 : Part 15 180 [true,true,false] :=
  @free_part 180 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a180s110)

theorem part15a180s10 : Part 15 180 [true,false] :=
  @combine 15 180 [true,false] (by decide) part15a180s010 part15a180s110

theorem part15a180s0 : Part 15 180 [false] :=
  @combine 15 180 [false] (by decide) part15a180s00 part15a180s10

theorem part15a180s001 : Part 15 180 [false,false,true] :=
  @free_part 180 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a180s001)

theorem part15a180s101 : Part 15 180 [true,false,true] :=
  @free_part 180 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a180s101)

theorem part15a180s01 : Part 15 180 [false,true] :=
  @combine 15 180 [false,true] (by decide) part15a180s001 part15a180s101

theorem part15a180s011 : Part 15 180 [false,true,true] :=
  @free_part 180 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a180s011)

theorem part15a180s111 : Part 15 180 [true,true,true] :=
  @free_part 180 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a180s111)

theorem part15a180s11 : Part 15 180 [true,true] :=
  @combine 15 180 [true,true] (by decide) part15a180s011 part15a180s111

theorem part15a180s1 : Part 15 180 [true] :=
  @combine 15 180 [true] (by decide) part15a180s01 part15a180s11

theorem part15a180s : Part 15 180 [] :=
  @combine 15 180 [] (by decide) part15a180s0 part15a180s1

theorem row15a180n1 : Block 15 180 1 :=
  by
    intro i hl hu
    rw [show i=180 by omega]
    exact finish part15a180s

theorem part15a181s000 : Part 15 181 [false,false,false] :=
  @free_part 181 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a181s000)

theorem part15a181s100 : Part 15 181 [true,false,false] :=
  @free_part 181 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a181s100)

theorem part15a181s00 : Part 15 181 [false,false] :=
  @combine 15 181 [false,false] (by decide) part15a181s000 part15a181s100

theorem part15a181s010 : Part 15 181 [false,true,false] :=
  @free_part 181 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a181s010)

theorem part15a181s110 : Part 15 181 [true,true,false] :=
  @free_part 181 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a181s110)

theorem part15a181s10 : Part 15 181 [true,false] :=
  @combine 15 181 [true,false] (by decide) part15a181s010 part15a181s110

theorem part15a181s0 : Part 15 181 [false] :=
  @combine 15 181 [false] (by decide) part15a181s00 part15a181s10

theorem part15a181s001 : Part 15 181 [false,false,true] :=
  @free_part 181 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a181s001)

theorem part15a181s101 : Part 15 181 [true,false,true] :=
  @free_part 181 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a181s101)

theorem part15a181s01 : Part 15 181 [false,true] :=
  @combine 15 181 [false,true] (by decide) part15a181s001 part15a181s101

theorem part15a181s011 : Part 15 181 [false,true,true] :=
  @free_part 181 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a181s011)

theorem part15a181s111 : Part 15 181 [true,true,true] :=
  @free_part 181 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a181s111)

theorem part15a181s11 : Part 15 181 [true,true] :=
  @combine 15 181 [true,true] (by decide) part15a181s011 part15a181s111

theorem part15a181s1 : Part 15 181 [true] :=
  @combine 15 181 [true] (by decide) part15a181s01 part15a181s11

theorem part15a181s : Part 15 181 [] :=
  @combine 15 181 [] (by decide) part15a181s0 part15a181s1

theorem row15a181n1 : Block 15 181 1 :=
  by
    intro i hl hu
    rw [show i=181 by omega]
    exact finish part15a181s

theorem row15a180n2 : Block 15 180 2 :=
  @merge 15 180 1 1 row15a180n1 row15a181n1

theorem row15a178n4 : Block 15 178 4 :=
  @merge 15 178 2 2 row15a178n2 row15a180n2

theorem row15a174n8 : Block 15 174 8 :=
  @merge 15 174 4 4 row15a174n4 row15a178n4

theorem row15a167n15 : Block 15 167 15 :=
  @merge 15 167 7 8 row15a167n7 row15a174n8

theorem part15a182s000 : Part 15 182 [false,false,false] :=
  @free_part 182 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a182s000)

theorem part15a182s100 : Part 15 182 [true,false,false] :=
  @free_part 182 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a182s100)

theorem part15a182s00 : Part 15 182 [false,false] :=
  @combine 15 182 [false,false] (by decide) part15a182s000 part15a182s100

theorem part15a182s010 : Part 15 182 [false,true,false] :=
  @free_part 182 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a182s010)

theorem part15a182s110 : Part 15 182 [true,true,false] :=
  @free_part 182 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a182s110)

theorem part15a182s10 : Part 15 182 [true,false] :=
  @combine 15 182 [true,false] (by decide) part15a182s010 part15a182s110

theorem part15a182s0 : Part 15 182 [false] :=
  @combine 15 182 [false] (by decide) part15a182s00 part15a182s10

theorem part15a182s001 : Part 15 182 [false,false,true] :=
  @free_part 182 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a182s001)

theorem part15a182s101 : Part 15 182 [true,false,true] :=
  @free_part 182 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a182s101)

theorem part15a182s01 : Part 15 182 [false,true] :=
  @combine 15 182 [false,true] (by decide) part15a182s001 part15a182s101

theorem part15a182s011 : Part 15 182 [false,true,true] :=
  @free_part 182 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a182s011)

theorem part15a182s111 : Part 15 182 [true,true,true] :=
  @free_part 182 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a182s111)

theorem part15a182s11 : Part 15 182 [true,true] :=
  @combine 15 182 [true,true] (by decide) part15a182s011 part15a182s111

theorem part15a182s1 : Part 15 182 [true] :=
  @combine 15 182 [true] (by decide) part15a182s01 part15a182s11

theorem part15a182s : Part 15 182 [] :=
  @combine 15 182 [] (by decide) part15a182s0 part15a182s1

theorem row15a182n1 : Block 15 182 1 :=
  by
    intro i hl hu
    rw [show i=182 by omega]
    exact finish part15a182s

theorem part15a183s000 : Part 15 183 [false,false,false] :=
  @free_part 183 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a183s000)

theorem part15a183s100 : Part 15 183 [true,false,false] :=
  @free_part 183 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a183s100)

theorem part15a183s00 : Part 15 183 [false,false] :=
  @combine 15 183 [false,false] (by decide) part15a183s000 part15a183s100

theorem part15a183s010 : Part 15 183 [false,true,false] :=
  @free_part 183 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a183s010)

theorem part15a183s110 : Part 15 183 [true,true,false] :=
  @free_part 183 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a183s110)

theorem part15a183s10 : Part 15 183 [true,false] :=
  @combine 15 183 [true,false] (by decide) part15a183s010 part15a183s110

theorem part15a183s0 : Part 15 183 [false] :=
  @combine 15 183 [false] (by decide) part15a183s00 part15a183s10

theorem part15a183s001 : Part 15 183 [false,false,true] :=
  @free_part 183 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a183s001)

theorem part15a183s101 : Part 15 183 [true,false,true] :=
  @free_part 183 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a183s101)

theorem part15a183s01 : Part 15 183 [false,true] :=
  @combine 15 183 [false,true] (by decide) part15a183s001 part15a183s101

theorem part15a183s011 : Part 15 183 [false,true,true] :=
  @free_part 183 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a183s011)

theorem part15a183s111 : Part 15 183 [true,true,true] :=
  @free_part 183 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a183s111)

theorem part15a183s11 : Part 15 183 [true,true] :=
  @combine 15 183 [true,true] (by decide) part15a183s011 part15a183s111

theorem part15a183s1 : Part 15 183 [true] :=
  @combine 15 183 [true] (by decide) part15a183s01 part15a183s11

theorem part15a183s : Part 15 183 [] :=
  @combine 15 183 [] (by decide) part15a183s0 part15a183s1

theorem row15a183n1 : Block 15 183 1 :=
  by
    intro i hl hu
    rw [show i=183 by omega]
    exact finish part15a183s

theorem part15a184s000 : Part 15 184 [false,false,false] :=
  @free_part 184 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a184s000)

theorem part15a184s100 : Part 15 184 [true,false,false] :=
  @free_part 184 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a184s100)

theorem part15a184s00 : Part 15 184 [false,false] :=
  @combine 15 184 [false,false] (by decide) part15a184s000 part15a184s100

theorem part15a184s010 : Part 15 184 [false,true,false] :=
  @free_part 184 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a184s010)

theorem part15a184s110 : Part 15 184 [true,true,false] :=
  @free_part 184 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a184s110)

theorem part15a184s10 : Part 15 184 [true,false] :=
  @combine 15 184 [true,false] (by decide) part15a184s010 part15a184s110

theorem part15a184s0 : Part 15 184 [false] :=
  @combine 15 184 [false] (by decide) part15a184s00 part15a184s10

theorem part15a184s001 : Part 15 184 [false,false,true] :=
  @free_part 184 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a184s001)

theorem part15a184s101 : Part 15 184 [true,false,true] :=
  @free_part 184 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a184s101)

theorem part15a184s01 : Part 15 184 [false,true] :=
  @combine 15 184 [false,true] (by decide) part15a184s001 part15a184s101

theorem part15a184s011 : Part 15 184 [false,true,true] :=
  @free_part 184 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a184s011)

theorem part15a184s111 : Part 15 184 [true,true,true] :=
  @free_part 184 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a184s111)

theorem part15a184s11 : Part 15 184 [true,true] :=
  @combine 15 184 [true,true] (by decide) part15a184s011 part15a184s111

theorem part15a184s1 : Part 15 184 [true] :=
  @combine 15 184 [true] (by decide) part15a184s01 part15a184s11

theorem part15a184s : Part 15 184 [] :=
  @combine 15 184 [] (by decide) part15a184s0 part15a184s1

theorem row15a184n1 : Block 15 184 1 :=
  by
    intro i hl hu
    rw [show i=184 by omega]
    exact finish part15a184s

theorem row15a183n2 : Block 15 183 2 :=
  @merge 15 183 1 1 row15a183n1 row15a184n1

theorem row15a182n3 : Block 15 182 3 :=
  @merge 15 182 1 2 row15a182n1 row15a183n2

theorem part15a185s000 : Part 15 185 [false,false,false] :=
  @free_part 185 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a185s000)

theorem part15a185s100 : Part 15 185 [true,false,false] :=
  @free_part 185 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a185s100)

theorem part15a185s00 : Part 15 185 [false,false] :=
  @combine 15 185 [false,false] (by decide) part15a185s000 part15a185s100

theorem part15a185s010 : Part 15 185 [false,true,false] :=
  @free_part 185 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a185s010)

theorem part15a185s110 : Part 15 185 [true,true,false] :=
  @free_part 185 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a185s110)

theorem part15a185s10 : Part 15 185 [true,false] :=
  @combine 15 185 [true,false] (by decide) part15a185s010 part15a185s110

theorem part15a185s0 : Part 15 185 [false] :=
  @combine 15 185 [false] (by decide) part15a185s00 part15a185s10

theorem part15a185s001 : Part 15 185 [false,false,true] :=
  @free_part 185 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a185s001)

theorem part15a185s101 : Part 15 185 [true,false,true] :=
  @free_part 185 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a185s101)

theorem part15a185s01 : Part 15 185 [false,true] :=
  @combine 15 185 [false,true] (by decide) part15a185s001 part15a185s101

theorem part15a185s011 : Part 15 185 [false,true,true] :=
  @free_part 185 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a185s011)

theorem part15a185s111 : Part 15 185 [true,true,true] :=
  @free_part 185 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a185s111)

theorem part15a185s11 : Part 15 185 [true,true] :=
  @combine 15 185 [true,true] (by decide) part15a185s011 part15a185s111

theorem part15a185s1 : Part 15 185 [true] :=
  @combine 15 185 [true] (by decide) part15a185s01 part15a185s11

theorem part15a185s : Part 15 185 [] :=
  @combine 15 185 [] (by decide) part15a185s0 part15a185s1

theorem row15a185n1 : Block 15 185 1 :=
  by
    intro i hl hu
    rw [show i=185 by omega]
    exact finish part15a185s

theorem part15a186s000 : Part 15 186 [false,false,false] :=
  @free_part 186 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a186s000)

theorem part15a186s100 : Part 15 186 [true,false,false] :=
  @free_part 186 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a186s100)

theorem part15a186s00 : Part 15 186 [false,false] :=
  @combine 15 186 [false,false] (by decide) part15a186s000 part15a186s100

theorem part15a186s010 : Part 15 186 [false,true,false] :=
  @free_part 186 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a186s010)

theorem part15a186s110 : Part 15 186 [true,true,false] :=
  @free_part 186 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a186s110)

theorem part15a186s10 : Part 15 186 [true,false] :=
  @combine 15 186 [true,false] (by decide) part15a186s010 part15a186s110

theorem part15a186s0 : Part 15 186 [false] :=
  @combine 15 186 [false] (by decide) part15a186s00 part15a186s10

theorem part15a186s001 : Part 15 186 [false,false,true] :=
  @free_part 186 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a186s001)

theorem part15a186s101 : Part 15 186 [true,false,true] :=
  @free_part 186 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a186s101)

theorem part15a186s01 : Part 15 186 [false,true] :=
  @combine 15 186 [false,true] (by decide) part15a186s001 part15a186s101

theorem part15a186s011 : Part 15 186 [false,true,true] :=
  @free_part 186 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a186s011)

theorem part15a186s111 : Part 15 186 [true,true,true] :=
  @free_part 186 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a186s111)

theorem part15a186s11 : Part 15 186 [true,true] :=
  @combine 15 186 [true,true] (by decide) part15a186s011 part15a186s111

theorem part15a186s1 : Part 15 186 [true] :=
  @combine 15 186 [true] (by decide) part15a186s01 part15a186s11

theorem part15a186s : Part 15 186 [] :=
  @combine 15 186 [] (by decide) part15a186s0 part15a186s1

theorem row15a186n1 : Block 15 186 1 :=
  by
    intro i hl hu
    rw [show i=186 by omega]
    exact finish part15a186s

theorem row15a185n2 : Block 15 185 2 :=
  @merge 15 185 1 1 row15a185n1 row15a186n1

theorem part15a187s000 : Part 15 187 [false,false,false] :=
  @free_part 187 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a187s000)

theorem part15a187s100 : Part 15 187 [true,false,false] :=
  @free_part 187 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a187s100)

theorem part15a187s00 : Part 15 187 [false,false] :=
  @combine 15 187 [false,false] (by decide) part15a187s000 part15a187s100

theorem part15a187s010 : Part 15 187 [false,true,false] :=
  @free_part 187 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a187s010)

theorem part15a187s110 : Part 15 187 [true,true,false] :=
  @free_part 187 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a187s110)

theorem part15a187s10 : Part 15 187 [true,false] :=
  @combine 15 187 [true,false] (by decide) part15a187s010 part15a187s110

theorem part15a187s0 : Part 15 187 [false] :=
  @combine 15 187 [false] (by decide) part15a187s00 part15a187s10

theorem part15a187s001 : Part 15 187 [false,false,true] :=
  @free_part 187 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a187s001)

theorem part15a187s101 : Part 15 187 [true,false,true] :=
  @free_part 187 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a187s101)

theorem part15a187s01 : Part 15 187 [false,true] :=
  @combine 15 187 [false,true] (by decide) part15a187s001 part15a187s101

theorem part15a187s011 : Part 15 187 [false,true,true] :=
  @free_part 187 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a187s011)

theorem part15a187s111 : Part 15 187 [true,true,true] :=
  @free_part 187 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a187s111)

theorem part15a187s11 : Part 15 187 [true,true] :=
  @combine 15 187 [true,true] (by decide) part15a187s011 part15a187s111

theorem part15a187s1 : Part 15 187 [true] :=
  @combine 15 187 [true] (by decide) part15a187s01 part15a187s11

theorem part15a187s : Part 15 187 [] :=
  @combine 15 187 [] (by decide) part15a187s0 part15a187s1

theorem row15a187n1 : Block 15 187 1 :=
  by
    intro i hl hu
    rw [show i=187 by omega]
    exact finish part15a187s

theorem part15a188s000 : Part 15 188 [false,false,false] :=
  @free_part 188 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a188s000)

theorem part15a188s100 : Part 15 188 [true,false,false] :=
  @free_part 188 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a188s100)

theorem part15a188s00 : Part 15 188 [false,false] :=
  @combine 15 188 [false,false] (by decide) part15a188s000 part15a188s100

theorem part15a188s010 : Part 15 188 [false,true,false] :=
  @free_part 188 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a188s010)

theorem part15a188s110 : Part 15 188 [true,true,false] :=
  @free_part 188 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a188s110)

theorem part15a188s10 : Part 15 188 [true,false] :=
  @combine 15 188 [true,false] (by decide) part15a188s010 part15a188s110

theorem part15a188s0 : Part 15 188 [false] :=
  @combine 15 188 [false] (by decide) part15a188s00 part15a188s10

theorem part15a188s001 : Part 15 188 [false,false,true] :=
  @free_part 188 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a188s001)

theorem part15a188s101 : Part 15 188 [true,false,true] :=
  @free_part 188 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a188s101)

theorem part15a188s01 : Part 15 188 [false,true] :=
  @combine 15 188 [false,true] (by decide) part15a188s001 part15a188s101

theorem part15a188s011 : Part 15 188 [false,true,true] :=
  @free_part 188 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a188s011)

theorem part15a188s111 : Part 15 188 [true,true,true] :=
  @free_part 188 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a188s111)

theorem part15a188s11 : Part 15 188 [true,true] :=
  @combine 15 188 [true,true] (by decide) part15a188s011 part15a188s111

theorem part15a188s1 : Part 15 188 [true] :=
  @combine 15 188 [true] (by decide) part15a188s01 part15a188s11

theorem part15a188s : Part 15 188 [] :=
  @combine 15 188 [] (by decide) part15a188s0 part15a188s1

theorem row15a188n1 : Block 15 188 1 :=
  by
    intro i hl hu
    rw [show i=188 by omega]
    exact finish part15a188s

theorem row15a187n2 : Block 15 187 2 :=
  @merge 15 187 1 1 row15a187n1 row15a188n1

theorem row15a185n4 : Block 15 185 4 :=
  @merge 15 185 2 2 row15a185n2 row15a187n2

theorem row15a182n7 : Block 15 182 7 :=
  @merge 15 182 3 4 row15a182n3 row15a185n4

theorem part15a189s000 : Part 15 189 [false,false,false] :=
  @free_part 189 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a189s000)

theorem part15a189s100 : Part 15 189 [true,false,false] :=
  @free_part 189 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a189s100)

theorem part15a189s00 : Part 15 189 [false,false] :=
  @combine 15 189 [false,false] (by decide) part15a189s000 part15a189s100

theorem part15a189s010 : Part 15 189 [false,true,false] :=
  @free_part 189 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a189s010)

theorem part15a189s110 : Part 15 189 [true,true,false] :=
  @free_part 189 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a189s110)

theorem part15a189s10 : Part 15 189 [true,false] :=
  @combine 15 189 [true,false] (by decide) part15a189s010 part15a189s110

theorem part15a189s0 : Part 15 189 [false] :=
  @combine 15 189 [false] (by decide) part15a189s00 part15a189s10

theorem part15a189s001 : Part 15 189 [false,false,true] :=
  @free_part 189 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a189s001)

theorem part15a189s101 : Part 15 189 [true,false,true] :=
  @free_part 189 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a189s101)

theorem part15a189s01 : Part 15 189 [false,true] :=
  @combine 15 189 [false,true] (by decide) part15a189s001 part15a189s101

theorem part15a189s011 : Part 15 189 [false,true,true] :=
  @free_part 189 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a189s011)

theorem part15a189s111 : Part 15 189 [true,true,true] :=
  @free_part 189 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a189s111)

theorem part15a189s11 : Part 15 189 [true,true] :=
  @combine 15 189 [true,true] (by decide) part15a189s011 part15a189s111

theorem part15a189s1 : Part 15 189 [true] :=
  @combine 15 189 [true] (by decide) part15a189s01 part15a189s11

theorem part15a189s : Part 15 189 [] :=
  @combine 15 189 [] (by decide) part15a189s0 part15a189s1

theorem row15a189n1 : Block 15 189 1 :=
  by
    intro i hl hu
    rw [show i=189 by omega]
    exact finish part15a189s

theorem part15a190s000 : Part 15 190 [false,false,false] :=
  @free_part 190 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a190s000)

theorem part15a190s100 : Part 15 190 [true,false,false] :=
  @free_part 190 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a190s100)

theorem part15a190s00 : Part 15 190 [false,false] :=
  @combine 15 190 [false,false] (by decide) part15a190s000 part15a190s100

theorem part15a190s010 : Part 15 190 [false,true,false] :=
  @free_part 190 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a190s010)

theorem part15a190s110 : Part 15 190 [true,true,false] :=
  @free_part 190 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a190s110)

theorem part15a190s10 : Part 15 190 [true,false] :=
  @combine 15 190 [true,false] (by decide) part15a190s010 part15a190s110

theorem part15a190s0 : Part 15 190 [false] :=
  @combine 15 190 [false] (by decide) part15a190s00 part15a190s10

theorem part15a190s001 : Part 15 190 [false,false,true] :=
  @free_part 190 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a190s001)

theorem part15a190s101 : Part 15 190 [true,false,true] :=
  @free_part 190 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a190s101)

theorem part15a190s01 : Part 15 190 [false,true] :=
  @combine 15 190 [false,true] (by decide) part15a190s001 part15a190s101

theorem part15a190s011 : Part 15 190 [false,true,true] :=
  @free_part 190 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a190s011)

theorem part15a190s111 : Part 15 190 [true,true,true] :=
  @free_part 190 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a190s111)

theorem part15a190s11 : Part 15 190 [true,true] :=
  @combine 15 190 [true,true] (by decide) part15a190s011 part15a190s111

theorem part15a190s1 : Part 15 190 [true] :=
  @combine 15 190 [true] (by decide) part15a190s01 part15a190s11

theorem part15a190s : Part 15 190 [] :=
  @combine 15 190 [] (by decide) part15a190s0 part15a190s1

theorem row15a190n1 : Block 15 190 1 :=
  by
    intro i hl hu
    rw [show i=190 by omega]
    exact finish part15a190s

theorem row15a189n2 : Block 15 189 2 :=
  @merge 15 189 1 1 row15a189n1 row15a190n1

theorem part15a191s000 : Part 15 191 [false,false,false] :=
  @free_part 191 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a191s000)

theorem part15a191s100 : Part 15 191 [true,false,false] :=
  @free_part 191 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a191s100)

theorem part15a191s00 : Part 15 191 [false,false] :=
  @combine 15 191 [false,false] (by decide) part15a191s000 part15a191s100

theorem part15a191s010 : Part 15 191 [false,true,false] :=
  @free_part 191 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a191s010)

theorem part15a191s110 : Part 15 191 [true,true,false] :=
  @free_part 191 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a191s110)

theorem part15a191s10 : Part 15 191 [true,false] :=
  @combine 15 191 [true,false] (by decide) part15a191s010 part15a191s110

theorem part15a191s0 : Part 15 191 [false] :=
  @combine 15 191 [false] (by decide) part15a191s00 part15a191s10

theorem part15a191s001 : Part 15 191 [false,false,true] :=
  @free_part 191 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a191s001)

theorem part15a191s101 : Part 15 191 [true,false,true] :=
  @free_part 191 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a191s101)

theorem part15a191s01 : Part 15 191 [false,true] :=
  @combine 15 191 [false,true] (by decide) part15a191s001 part15a191s101

theorem part15a191s011 : Part 15 191 [false,true,true] :=
  @free_part 191 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a191s011)

theorem part15a191s111 : Part 15 191 [true,true,true] :=
  @free_part 191 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a191s111)

theorem part15a191s11 : Part 15 191 [true,true] :=
  @combine 15 191 [true,true] (by decide) part15a191s011 part15a191s111

theorem part15a191s1 : Part 15 191 [true] :=
  @combine 15 191 [true] (by decide) part15a191s01 part15a191s11

theorem part15a191s : Part 15 191 [] :=
  @combine 15 191 [] (by decide) part15a191s0 part15a191s1

theorem row15a191n1 : Block 15 191 1 :=
  by
    intro i hl hu
    rw [show i=191 by omega]
    exact finish part15a191s

theorem part15a192s000 : Part 15 192 [false,false,false] :=
  @free_part 192 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a192s000)

theorem part15a192s100 : Part 15 192 [true,false,false] :=
  @free_part 192 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a192s100)

theorem part15a192s00 : Part 15 192 [false,false] :=
  @combine 15 192 [false,false] (by decide) part15a192s000 part15a192s100

theorem part15a192s010 : Part 15 192 [false,true,false] :=
  @free_part 192 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a192s010)

theorem part15a192s110 : Part 15 192 [true,true,false] :=
  @free_part 192 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a192s110)

theorem part15a192s10 : Part 15 192 [true,false] :=
  @combine 15 192 [true,false] (by decide) part15a192s010 part15a192s110

theorem part15a192s0 : Part 15 192 [false] :=
  @combine 15 192 [false] (by decide) part15a192s00 part15a192s10

theorem part15a192s001 : Part 15 192 [false,false,true] :=
  @free_part 192 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a192s001)

theorem part15a192s101 : Part 15 192 [true,false,true] :=
  @free_part 192 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a192s101)

theorem part15a192s01 : Part 15 192 [false,true] :=
  @combine 15 192 [false,true] (by decide) part15a192s001 part15a192s101

theorem part15a192s011 : Part 15 192 [false,true,true] :=
  @free_part 192 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a192s011)

theorem part15a192s111 : Part 15 192 [true,true,true] :=
  @free_part 192 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a192s111)

theorem part15a192s11 : Part 15 192 [true,true] :=
  @combine 15 192 [true,true] (by decide) part15a192s011 part15a192s111

theorem part15a192s1 : Part 15 192 [true] :=
  @combine 15 192 [true] (by decide) part15a192s01 part15a192s11

theorem part15a192s : Part 15 192 [] :=
  @combine 15 192 [] (by decide) part15a192s0 part15a192s1

theorem row15a192n1 : Block 15 192 1 :=
  by
    intro i hl hu
    rw [show i=192 by omega]
    exact finish part15a192s

theorem row15a191n2 : Block 15 191 2 :=
  @merge 15 191 1 1 row15a191n1 row15a192n1

theorem row15a189n4 : Block 15 189 4 :=
  @merge 15 189 2 2 row15a189n2 row15a191n2

theorem part15a193s000 : Part 15 193 [false,false,false] :=
  @free_part 193 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a193s000)

theorem part15a193s100 : Part 15 193 [true,false,false] :=
  @free_part 193 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a193s100)

theorem part15a193s00 : Part 15 193 [false,false] :=
  @combine 15 193 [false,false] (by decide) part15a193s000 part15a193s100

theorem part15a193s010 : Part 15 193 [false,true,false] :=
  @free_part 193 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a193s010)

theorem part15a193s110 : Part 15 193 [true,true,false] :=
  @free_part 193 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a193s110)

theorem part15a193s10 : Part 15 193 [true,false] :=
  @combine 15 193 [true,false] (by decide) part15a193s010 part15a193s110

theorem part15a193s0 : Part 15 193 [false] :=
  @combine 15 193 [false] (by decide) part15a193s00 part15a193s10

theorem part15a193s001 : Part 15 193 [false,false,true] :=
  @free_part 193 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a193s001)

theorem part15a193s101 : Part 15 193 [true,false,true] :=
  @free_part 193 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a193s101)

theorem part15a193s01 : Part 15 193 [false,true] :=
  @combine 15 193 [false,true] (by decide) part15a193s001 part15a193s101

theorem part15a193s011 : Part 15 193 [false,true,true] :=
  @free_part 193 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a193s011)

theorem part15a193s111 : Part 15 193 [true,true,true] :=
  @free_part 193 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a193s111)

theorem part15a193s11 : Part 15 193 [true,true] :=
  @combine 15 193 [true,true] (by decide) part15a193s011 part15a193s111

theorem part15a193s1 : Part 15 193 [true] :=
  @combine 15 193 [true] (by decide) part15a193s01 part15a193s11

theorem part15a193s : Part 15 193 [] :=
  @combine 15 193 [] (by decide) part15a193s0 part15a193s1

theorem row15a193n1 : Block 15 193 1 :=
  by
    intro i hl hu
    rw [show i=193 by omega]
    exact finish part15a193s

theorem part15a194s000 : Part 15 194 [false,false,false] :=
  @free_part 194 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a194s000)

theorem part15a194s100 : Part 15 194 [true,false,false] :=
  @free_part 194 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a194s100)

theorem part15a194s00 : Part 15 194 [false,false] :=
  @combine 15 194 [false,false] (by decide) part15a194s000 part15a194s100

theorem part15a194s010 : Part 15 194 [false,true,false] :=
  @free_part 194 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a194s010)

theorem part15a194s110 : Part 15 194 [true,true,false] :=
  @free_part 194 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a194s110)

theorem part15a194s10 : Part 15 194 [true,false] :=
  @combine 15 194 [true,false] (by decide) part15a194s010 part15a194s110

theorem part15a194s0 : Part 15 194 [false] :=
  @combine 15 194 [false] (by decide) part15a194s00 part15a194s10

theorem part15a194s001 : Part 15 194 [false,false,true] :=
  @free_part 194 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a194s001)

theorem part15a194s101 : Part 15 194 [true,false,true] :=
  @free_part 194 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a194s101)

theorem part15a194s01 : Part 15 194 [false,true] :=
  @combine 15 194 [false,true] (by decide) part15a194s001 part15a194s101

theorem part15a194s011 : Part 15 194 [false,true,true] :=
  @free_part 194 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a194s011)

theorem part15a194s111 : Part 15 194 [true,true,true] :=
  @free_part 194 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a194s111)

theorem part15a194s11 : Part 15 194 [true,true] :=
  @combine 15 194 [true,true] (by decide) part15a194s011 part15a194s111

theorem part15a194s1 : Part 15 194 [true] :=
  @combine 15 194 [true] (by decide) part15a194s01 part15a194s11

theorem part15a194s : Part 15 194 [] :=
  @combine 15 194 [] (by decide) part15a194s0 part15a194s1

theorem row15a194n1 : Block 15 194 1 :=
  by
    intro i hl hu
    rw [show i=194 by omega]
    exact finish part15a194s

theorem row15a193n2 : Block 15 193 2 :=
  @merge 15 193 1 1 row15a193n1 row15a194n1

theorem part15a195s000 : Part 15 195 [false,false,false] :=
  @free_part 195 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a195s000)

theorem part15a195s100 : Part 15 195 [true,false,false] :=
  @free_part 195 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a195s100)

theorem part15a195s00 : Part 15 195 [false,false] :=
  @combine 15 195 [false,false] (by decide) part15a195s000 part15a195s100

theorem part15a195s010 : Part 15 195 [false,true,false] :=
  @free_part 195 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a195s010)

theorem part15a195s110 : Part 15 195 [true,true,false] :=
  @free_part 195 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a195s110)

theorem part15a195s10 : Part 15 195 [true,false] :=
  @combine 15 195 [true,false] (by decide) part15a195s010 part15a195s110

theorem part15a195s0 : Part 15 195 [false] :=
  @combine 15 195 [false] (by decide) part15a195s00 part15a195s10

theorem part15a195s001 : Part 15 195 [false,false,true] :=
  @free_part 195 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a195s001)

theorem part15a195s101 : Part 15 195 [true,false,true] :=
  @free_part 195 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a195s101)

theorem part15a195s01 : Part 15 195 [false,true] :=
  @combine 15 195 [false,true] (by decide) part15a195s001 part15a195s101

theorem part15a195s011 : Part 15 195 [false,true,true] :=
  @free_part 195 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a195s011)

theorem part15a195s111 : Part 15 195 [true,true,true] :=
  @free_part 195 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a195s111)

theorem part15a195s11 : Part 15 195 [true,true] :=
  @combine 15 195 [true,true] (by decide) part15a195s011 part15a195s111

theorem part15a195s1 : Part 15 195 [true] :=
  @combine 15 195 [true] (by decide) part15a195s01 part15a195s11

theorem part15a195s : Part 15 195 [] :=
  @combine 15 195 [] (by decide) part15a195s0 part15a195s1

theorem row15a195n1 : Block 15 195 1 :=
  by
    intro i hl hu
    rw [show i=195 by omega]
    exact finish part15a195s

theorem part15a196s000 : Part 15 196 [false,false,false] :=
  @free_part 196 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a196s000)

theorem part15a196s100 : Part 15 196 [true,false,false] :=
  @free_part 196 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a196s100)

theorem part15a196s00 : Part 15 196 [false,false] :=
  @combine 15 196 [false,false] (by decide) part15a196s000 part15a196s100

theorem part15a196s010 : Part 15 196 [false,true,false] :=
  @free_part 196 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a196s010)

theorem part15a196s110 : Part 15 196 [true,true,false] :=
  @free_part 196 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a196s110)

theorem part15a196s10 : Part 15 196 [true,false] :=
  @combine 15 196 [true,false] (by decide) part15a196s010 part15a196s110

theorem part15a196s0 : Part 15 196 [false] :=
  @combine 15 196 [false] (by decide) part15a196s00 part15a196s10

theorem part15a196s001 : Part 15 196 [false,false,true] :=
  @free_part 196 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a196s001)

theorem part15a196s101 : Part 15 196 [true,false,true] :=
  @free_part 196 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a196s101)

theorem part15a196s01 : Part 15 196 [false,true] :=
  @combine 15 196 [false,true] (by decide) part15a196s001 part15a196s101

theorem part15a196s011 : Part 15 196 [false,true,true] :=
  @free_part 196 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a196s011)

theorem part15a196s111 : Part 15 196 [true,true,true] :=
  @free_part 196 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a196s111)

theorem part15a196s11 : Part 15 196 [true,true] :=
  @combine 15 196 [true,true] (by decide) part15a196s011 part15a196s111

theorem part15a196s1 : Part 15 196 [true] :=
  @combine 15 196 [true] (by decide) part15a196s01 part15a196s11

theorem part15a196s : Part 15 196 [] :=
  @combine 15 196 [] (by decide) part15a196s0 part15a196s1

theorem row15a196n1 : Block 15 196 1 :=
  by
    intro i hl hu
    rw [show i=196 by omega]
    exact finish part15a196s

theorem row15a195n2 : Block 15 195 2 :=
  @merge 15 195 1 1 row15a195n1 row15a196n1

theorem row15a193n4 : Block 15 193 4 :=
  @merge 15 193 2 2 row15a193n2 row15a195n2

theorem row15a189n8 : Block 15 189 8 :=
  @merge 15 189 4 4 row15a189n4 row15a193n4

theorem row15a182n15 : Block 15 182 15 :=
  @merge 15 182 7 8 row15a182n7 row15a189n8

theorem part15a197s000 : Part 15 197 [false,false,false] :=
  @free_part 197 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a197s000)

theorem part15a197s100 : Part 15 197 [true,false,false] :=
  @free_part 197 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a197s100)

theorem part15a197s00 : Part 15 197 [false,false] :=
  @combine 15 197 [false,false] (by decide) part15a197s000 part15a197s100

theorem part15a197s010 : Part 15 197 [false,true,false] :=
  @free_part 197 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a197s010)

theorem part15a197s110 : Part 15 197 [true,true,false] :=
  @free_part 197 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a197s110)

theorem part15a197s10 : Part 15 197 [true,false] :=
  @combine 15 197 [true,false] (by decide) part15a197s010 part15a197s110

theorem part15a197s0 : Part 15 197 [false] :=
  @combine 15 197 [false] (by decide) part15a197s00 part15a197s10

theorem part15a197s001 : Part 15 197 [false,false,true] :=
  @free_part 197 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a197s001)

theorem part15a197s101 : Part 15 197 [true,false,true] :=
  @free_part 197 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a197s101)

theorem part15a197s01 : Part 15 197 [false,true] :=
  @combine 15 197 [false,true] (by decide) part15a197s001 part15a197s101

theorem part15a197s011 : Part 15 197 [false,true,true] :=
  @free_part 197 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a197s011)

theorem part15a197s111 : Part 15 197 [true,true,true] :=
  @free_part 197 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a197s111)

theorem part15a197s11 : Part 15 197 [true,true] :=
  @combine 15 197 [true,true] (by decide) part15a197s011 part15a197s111

theorem part15a197s1 : Part 15 197 [true] :=
  @combine 15 197 [true] (by decide) part15a197s01 part15a197s11

theorem part15a197s : Part 15 197 [] :=
  @combine 15 197 [] (by decide) part15a197s0 part15a197s1

theorem row15a197n1 : Block 15 197 1 :=
  by
    intro i hl hu
    rw [show i=197 by omega]
    exact finish part15a197s

theorem part15a198s000 : Part 15 198 [false,false,false] :=
  @free_part 198 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a198s000)

theorem part15a198s100 : Part 15 198 [true,false,false] :=
  @free_part 198 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a198s100)

theorem part15a198s00 : Part 15 198 [false,false] :=
  @combine 15 198 [false,false] (by decide) part15a198s000 part15a198s100

theorem part15a198s010 : Part 15 198 [false,true,false] :=
  @free_part 198 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a198s010)

theorem part15a198s110 : Part 15 198 [true,true,false] :=
  @free_part 198 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a198s110)

theorem part15a198s10 : Part 15 198 [true,false] :=
  @combine 15 198 [true,false] (by decide) part15a198s010 part15a198s110

theorem part15a198s0 : Part 15 198 [false] :=
  @combine 15 198 [false] (by decide) part15a198s00 part15a198s10

theorem part15a198s001 : Part 15 198 [false,false,true] :=
  @free_part 198 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a198s001)

theorem part15a198s101 : Part 15 198 [true,false,true] :=
  @free_part 198 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a198s101)

theorem part15a198s01 : Part 15 198 [false,true] :=
  @combine 15 198 [false,true] (by decide) part15a198s001 part15a198s101

theorem part15a198s011 : Part 15 198 [false,true,true] :=
  @free_part 198 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a198s011)

theorem part15a198s111 : Part 15 198 [true,true,true] :=
  @free_part 198 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a198s111)

theorem part15a198s11 : Part 15 198 [true,true] :=
  @combine 15 198 [true,true] (by decide) part15a198s011 part15a198s111

theorem part15a198s1 : Part 15 198 [true] :=
  @combine 15 198 [true] (by decide) part15a198s01 part15a198s11

theorem part15a198s : Part 15 198 [] :=
  @combine 15 198 [] (by decide) part15a198s0 part15a198s1

theorem row15a198n1 : Block 15 198 1 :=
  by
    intro i hl hu
    rw [show i=198 by omega]
    exact finish part15a198s

theorem part15a199s000 : Part 15 199 [false,false,false] :=
  @free_part 199 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a199s000)

theorem part15a199s100 : Part 15 199 [true,false,false] :=
  @free_part 199 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a199s100)

theorem part15a199s00 : Part 15 199 [false,false] :=
  @combine 15 199 [false,false] (by decide) part15a199s000 part15a199s100

theorem part15a199s010 : Part 15 199 [false,true,false] :=
  @free_part 199 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a199s010)

theorem part15a199s110 : Part 15 199 [true,true,false] :=
  @free_part 199 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a199s110)

theorem part15a199s10 : Part 15 199 [true,false] :=
  @combine 15 199 [true,false] (by decide) part15a199s010 part15a199s110

theorem part15a199s0 : Part 15 199 [false] :=
  @combine 15 199 [false] (by decide) part15a199s00 part15a199s10

theorem part15a199s001 : Part 15 199 [false,false,true] :=
  @free_part 199 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a199s001)

theorem part15a199s101 : Part 15 199 [true,false,true] :=
  @free_part 199 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a199s101)

theorem part15a199s01 : Part 15 199 [false,true] :=
  @combine 15 199 [false,true] (by decide) part15a199s001 part15a199s101

theorem part15a199s011 : Part 15 199 [false,true,true] :=
  @free_part 199 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a199s011)

theorem part15a199s111 : Part 15 199 [true,true,true] :=
  @free_part 199 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a199s111)

theorem part15a199s11 : Part 15 199 [true,true] :=
  @combine 15 199 [true,true] (by decide) part15a199s011 part15a199s111

theorem part15a199s1 : Part 15 199 [true] :=
  @combine 15 199 [true] (by decide) part15a199s01 part15a199s11

theorem part15a199s : Part 15 199 [] :=
  @combine 15 199 [] (by decide) part15a199s0 part15a199s1

theorem row15a199n1 : Block 15 199 1 :=
  by
    intro i hl hu
    rw [show i=199 by omega]
    exact finish part15a199s

theorem row15a198n2 : Block 15 198 2 :=
  @merge 15 198 1 1 row15a198n1 row15a199n1

theorem row15a197n3 : Block 15 197 3 :=
  @merge 15 197 1 2 row15a197n1 row15a198n2

theorem part15a200s000 : Part 15 200 [false,false,false] :=
  @free_part 200 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a200s000)

theorem part15a200s100 : Part 15 200 [true,false,false] :=
  @free_part 200 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a200s100)

theorem part15a200s00 : Part 15 200 [false,false] :=
  @combine 15 200 [false,false] (by decide) part15a200s000 part15a200s100

theorem part15a200s010 : Part 15 200 [false,true,false] :=
  @free_part 200 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a200s010)

theorem part15a200s110 : Part 15 200 [true,true,false] :=
  @free_part 200 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a200s110)

theorem part15a200s10 : Part 15 200 [true,false] :=
  @combine 15 200 [true,false] (by decide) part15a200s010 part15a200s110

theorem part15a200s0 : Part 15 200 [false] :=
  @combine 15 200 [false] (by decide) part15a200s00 part15a200s10

theorem part15a200s001 : Part 15 200 [false,false,true] :=
  @free_part 200 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a200s001)

theorem part15a200s101 : Part 15 200 [true,false,true] :=
  @free_part 200 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a200s101)

theorem part15a200s01 : Part 15 200 [false,true] :=
  @combine 15 200 [false,true] (by decide) part15a200s001 part15a200s101

theorem part15a200s011 : Part 15 200 [false,true,true] :=
  @free_part 200 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a200s011)

theorem part15a200s111 : Part 15 200 [true,true,true] :=
  @free_part 200 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a200s111)

theorem part15a200s11 : Part 15 200 [true,true] :=
  @combine 15 200 [true,true] (by decide) part15a200s011 part15a200s111

theorem part15a200s1 : Part 15 200 [true] :=
  @combine 15 200 [true] (by decide) part15a200s01 part15a200s11

theorem part15a200s : Part 15 200 [] :=
  @combine 15 200 [] (by decide) part15a200s0 part15a200s1

theorem row15a200n1 : Block 15 200 1 :=
  by
    intro i hl hu
    rw [show i=200 by omega]
    exact finish part15a200s

theorem part15a201s000 : Part 15 201 [false,false,false] :=
  @free_part 201 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a201s000)

theorem part15a201s100 : Part 15 201 [true,false,false] :=
  @free_part 201 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a201s100)

theorem part15a201s00 : Part 15 201 [false,false] :=
  @combine 15 201 [false,false] (by decide) part15a201s000 part15a201s100

theorem part15a201s010 : Part 15 201 [false,true,false] :=
  @free_part 201 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a201s010)

theorem part15a201s110 : Part 15 201 [true,true,false] :=
  @free_part 201 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a201s110)

theorem part15a201s10 : Part 15 201 [true,false] :=
  @combine 15 201 [true,false] (by decide) part15a201s010 part15a201s110

theorem part15a201s0 : Part 15 201 [false] :=
  @combine 15 201 [false] (by decide) part15a201s00 part15a201s10

theorem part15a201s001 : Part 15 201 [false,false,true] :=
  @free_part 201 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a201s001)

theorem part15a201s101 : Part 15 201 [true,false,true] :=
  @free_part 201 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a201s101)

theorem part15a201s01 : Part 15 201 [false,true] :=
  @combine 15 201 [false,true] (by decide) part15a201s001 part15a201s101

theorem part15a201s011 : Part 15 201 [false,true,true] :=
  @free_part 201 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a201s011)

theorem part15a201s111 : Part 15 201 [true,true,true] :=
  @free_part 201 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a201s111)

theorem part15a201s11 : Part 15 201 [true,true] :=
  @combine 15 201 [true,true] (by decide) part15a201s011 part15a201s111

theorem part15a201s1 : Part 15 201 [true] :=
  @combine 15 201 [true] (by decide) part15a201s01 part15a201s11

theorem part15a201s : Part 15 201 [] :=
  @combine 15 201 [] (by decide) part15a201s0 part15a201s1

theorem row15a201n1 : Block 15 201 1 :=
  by
    intro i hl hu
    rw [show i=201 by omega]
    exact finish part15a201s

theorem row15a200n2 : Block 15 200 2 :=
  @merge 15 200 1 1 row15a200n1 row15a201n1

theorem part15a202s000 : Part 15 202 [false,false,false] :=
  @free_part 202 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a202s000)

theorem part15a202s100 : Part 15 202 [true,false,false] :=
  @free_part 202 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a202s100)

theorem part15a202s00 : Part 15 202 [false,false] :=
  @combine 15 202 [false,false] (by decide) part15a202s000 part15a202s100

theorem part15a202s010 : Part 15 202 [false,true,false] :=
  @free_part 202 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a202s010)

theorem part15a202s110 : Part 15 202 [true,true,false] :=
  @free_part 202 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a202s110)

theorem part15a202s10 : Part 15 202 [true,false] :=
  @combine 15 202 [true,false] (by decide) part15a202s010 part15a202s110

theorem part15a202s0 : Part 15 202 [false] :=
  @combine 15 202 [false] (by decide) part15a202s00 part15a202s10

theorem part15a202s001 : Part 15 202 [false,false,true] :=
  @free_part 202 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a202s001)

theorem part15a202s101 : Part 15 202 [true,false,true] :=
  @free_part 202 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a202s101)

theorem part15a202s01 : Part 15 202 [false,true] :=
  @combine 15 202 [false,true] (by decide) part15a202s001 part15a202s101

theorem part15a202s011 : Part 15 202 [false,true,true] :=
  @free_part 202 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a202s011)

theorem part15a202s111 : Part 15 202 [true,true,true] :=
  @free_part 202 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a202s111)

theorem part15a202s11 : Part 15 202 [true,true] :=
  @combine 15 202 [true,true] (by decide) part15a202s011 part15a202s111

theorem part15a202s1 : Part 15 202 [true] :=
  @combine 15 202 [true] (by decide) part15a202s01 part15a202s11

theorem part15a202s : Part 15 202 [] :=
  @combine 15 202 [] (by decide) part15a202s0 part15a202s1

theorem row15a202n1 : Block 15 202 1 :=
  by
    intro i hl hu
    rw [show i=202 by omega]
    exact finish part15a202s

theorem part15a203s000 : Part 15 203 [false,false,false] :=
  @free_part 203 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a203s000)

theorem part15a203s100 : Part 15 203 [true,false,false] :=
  @free_part 203 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a203s100)

theorem part15a203s00 : Part 15 203 [false,false] :=
  @combine 15 203 [false,false] (by decide) part15a203s000 part15a203s100

theorem part15a203s010 : Part 15 203 [false,true,false] :=
  @free_part 203 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a203s010)

theorem part15a203s110 : Part 15 203 [true,true,false] :=
  @free_part 203 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a203s110)

theorem part15a203s10 : Part 15 203 [true,false] :=
  @combine 15 203 [true,false] (by decide) part15a203s010 part15a203s110

theorem part15a203s0 : Part 15 203 [false] :=
  @combine 15 203 [false] (by decide) part15a203s00 part15a203s10

theorem part15a203s001 : Part 15 203 [false,false,true] :=
  @free_part 203 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a203s001)

theorem part15a203s101 : Part 15 203 [true,false,true] :=
  @free_part 203 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a203s101)

theorem part15a203s01 : Part 15 203 [false,true] :=
  @combine 15 203 [false,true] (by decide) part15a203s001 part15a203s101

theorem part15a203s011 : Part 15 203 [false,true,true] :=
  @free_part 203 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a203s011)

theorem part15a203s111 : Part 15 203 [true,true,true] :=
  @free_part 203 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a203s111)

theorem part15a203s11 : Part 15 203 [true,true] :=
  @combine 15 203 [true,true] (by decide) part15a203s011 part15a203s111

theorem part15a203s1 : Part 15 203 [true] :=
  @combine 15 203 [true] (by decide) part15a203s01 part15a203s11

theorem part15a203s : Part 15 203 [] :=
  @combine 15 203 [] (by decide) part15a203s0 part15a203s1

theorem row15a203n1 : Block 15 203 1 :=
  by
    intro i hl hu
    rw [show i=203 by omega]
    exact finish part15a203s

theorem row15a202n2 : Block 15 202 2 :=
  @merge 15 202 1 1 row15a202n1 row15a203n1

theorem row15a200n4 : Block 15 200 4 :=
  @merge 15 200 2 2 row15a200n2 row15a202n2

theorem row15a197n7 : Block 15 197 7 :=
  @merge 15 197 3 4 row15a197n3 row15a200n4

theorem part15a204s000 : Part 15 204 [false,false,false] :=
  @free_part 204 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a204s000)

theorem part15a204s100 : Part 15 204 [true,false,false] :=
  @free_part 204 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a204s100)

theorem part15a204s00 : Part 15 204 [false,false] :=
  @combine 15 204 [false,false] (by decide) part15a204s000 part15a204s100

theorem part15a204s010 : Part 15 204 [false,true,false] :=
  @free_part 204 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a204s010)

theorem part15a204s110 : Part 15 204 [true,true,false] :=
  @free_part 204 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a204s110)

theorem part15a204s10 : Part 15 204 [true,false] :=
  @combine 15 204 [true,false] (by decide) part15a204s010 part15a204s110

theorem part15a204s0 : Part 15 204 [false] :=
  @combine 15 204 [false] (by decide) part15a204s00 part15a204s10

theorem part15a204s001 : Part 15 204 [false,false,true] :=
  @free_part 204 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a204s001)

theorem part15a204s101 : Part 15 204 [true,false,true] :=
  @free_part 204 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a204s101)

theorem part15a204s01 : Part 15 204 [false,true] :=
  @combine 15 204 [false,true] (by decide) part15a204s001 part15a204s101

theorem part15a204s011 : Part 15 204 [false,true,true] :=
  @free_part 204 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a204s011)

theorem part15a204s111 : Part 15 204 [true,true,true] :=
  @free_part 204 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a204s111)

theorem part15a204s11 : Part 15 204 [true,true] :=
  @combine 15 204 [true,true] (by decide) part15a204s011 part15a204s111

theorem part15a204s1 : Part 15 204 [true] :=
  @combine 15 204 [true] (by decide) part15a204s01 part15a204s11

theorem part15a204s : Part 15 204 [] :=
  @combine 15 204 [] (by decide) part15a204s0 part15a204s1

theorem row15a204n1 : Block 15 204 1 :=
  by
    intro i hl hu
    rw [show i=204 by omega]
    exact finish part15a204s

theorem part15a205s000 : Part 15 205 [false,false,false] :=
  @free_part 205 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a205s000)

theorem part15a205s100 : Part 15 205 [true,false,false] :=
  @free_part 205 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a205s100)

theorem part15a205s00 : Part 15 205 [false,false] :=
  @combine 15 205 [false,false] (by decide) part15a205s000 part15a205s100

theorem part15a205s010 : Part 15 205 [false,true,false] :=
  @free_part 205 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a205s010)

theorem part15a205s110 : Part 15 205 [true,true,false] :=
  @free_part 205 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a205s110)

theorem part15a205s10 : Part 15 205 [true,false] :=
  @combine 15 205 [true,false] (by decide) part15a205s010 part15a205s110

theorem part15a205s0 : Part 15 205 [false] :=
  @combine 15 205 [false] (by decide) part15a205s00 part15a205s10

theorem part15a205s001 : Part 15 205 [false,false,true] :=
  @free_part 205 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a205s001)

theorem part15a205s101 : Part 15 205 [true,false,true] :=
  @free_part 205 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a205s101)

theorem part15a205s01 : Part 15 205 [false,true] :=
  @combine 15 205 [false,true] (by decide) part15a205s001 part15a205s101

theorem part15a205s011 : Part 15 205 [false,true,true] :=
  @free_part 205 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a205s011)

theorem part15a205s111 : Part 15 205 [true,true,true] :=
  @free_part 205 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a205s111)

theorem part15a205s11 : Part 15 205 [true,true] :=
  @combine 15 205 [true,true] (by decide) part15a205s011 part15a205s111

theorem part15a205s1 : Part 15 205 [true] :=
  @combine 15 205 [true] (by decide) part15a205s01 part15a205s11

theorem part15a205s : Part 15 205 [] :=
  @combine 15 205 [] (by decide) part15a205s0 part15a205s1

theorem row15a205n1 : Block 15 205 1 :=
  by
    intro i hl hu
    rw [show i=205 by omega]
    exact finish part15a205s

theorem part15a206s000 : Part 15 206 [false,false,false] :=
  @free_part 206 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a206s000)

theorem part15a206s100 : Part 15 206 [true,false,false] :=
  @free_part 206 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a206s100)

theorem part15a206s00 : Part 15 206 [false,false] :=
  @combine 15 206 [false,false] (by decide) part15a206s000 part15a206s100

theorem part15a206s010 : Part 15 206 [false,true,false] :=
  @free_part 206 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a206s010)

theorem part15a206s110 : Part 15 206 [true,true,false] :=
  @free_part 206 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a206s110)

theorem part15a206s10 : Part 15 206 [true,false] :=
  @combine 15 206 [true,false] (by decide) part15a206s010 part15a206s110

theorem part15a206s0 : Part 15 206 [false] :=
  @combine 15 206 [false] (by decide) part15a206s00 part15a206s10

theorem part15a206s001 : Part 15 206 [false,false,true] :=
  @free_part 206 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a206s001)

theorem part15a206s101 : Part 15 206 [true,false,true] :=
  @free_part 206 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a206s101)

theorem part15a206s01 : Part 15 206 [false,true] :=
  @combine 15 206 [false,true] (by decide) part15a206s001 part15a206s101

theorem part15a206s011 : Part 15 206 [false,true,true] :=
  @free_part 206 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a206s011)

theorem part15a206s111 : Part 15 206 [true,true,true] :=
  @free_part 206 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a206s111)

theorem part15a206s11 : Part 15 206 [true,true] :=
  @combine 15 206 [true,true] (by decide) part15a206s011 part15a206s111

theorem part15a206s1 : Part 15 206 [true] :=
  @combine 15 206 [true] (by decide) part15a206s01 part15a206s11

theorem part15a206s : Part 15 206 [] :=
  @combine 15 206 [] (by decide) part15a206s0 part15a206s1

theorem row15a206n1 : Block 15 206 1 :=
  by
    intro i hl hu
    rw [show i=206 by omega]
    exact finish part15a206s

theorem row15a205n2 : Block 15 205 2 :=
  @merge 15 205 1 1 row15a205n1 row15a206n1

theorem row15a204n3 : Block 15 204 3 :=
  @merge 15 204 1 2 row15a204n1 row15a205n2

theorem part15a207s000 : Part 15 207 [false,false,false] :=
  @free_part 207 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a207s000)

theorem part15a207s100 : Part 15 207 [true,false,false] :=
  @free_part 207 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a207s100)

theorem part15a207s00 : Part 15 207 [false,false] :=
  @combine 15 207 [false,false] (by decide) part15a207s000 part15a207s100

theorem part15a207s010 : Part 15 207 [false,true,false] :=
  @free_part 207 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a207s010)

theorem part15a207s110 : Part 15 207 [true,true,false] :=
  @free_part 207 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a207s110)

theorem part15a207s10 : Part 15 207 [true,false] :=
  @combine 15 207 [true,false] (by decide) part15a207s010 part15a207s110

theorem part15a207s0 : Part 15 207 [false] :=
  @combine 15 207 [false] (by decide) part15a207s00 part15a207s10

theorem part15a207s001 : Part 15 207 [false,false,true] :=
  @free_part 207 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a207s001)

theorem part15a207s101 : Part 15 207 [true,false,true] :=
  @free_part 207 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a207s101)

theorem part15a207s01 : Part 15 207 [false,true] :=
  @combine 15 207 [false,true] (by decide) part15a207s001 part15a207s101

theorem part15a207s011 : Part 15 207 [false,true,true] :=
  @free_part 207 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a207s011)

theorem part15a207s111 : Part 15 207 [true,true,true] :=
  @free_part 207 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a207s111)

theorem part15a207s11 : Part 15 207 [true,true] :=
  @combine 15 207 [true,true] (by decide) part15a207s011 part15a207s111

theorem part15a207s1 : Part 15 207 [true] :=
  @combine 15 207 [true] (by decide) part15a207s01 part15a207s11

theorem part15a207s : Part 15 207 [] :=
  @combine 15 207 [] (by decide) part15a207s0 part15a207s1

theorem row15a207n1 : Block 15 207 1 :=
  by
    intro i hl hu
    rw [show i=207 by omega]
    exact finish part15a207s

theorem part15a208s000 : Part 15 208 [false,false,false] :=
  @free_part 208 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a208s000)

theorem part15a208s100 : Part 15 208 [true,false,false] :=
  @free_part 208 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a208s100)

theorem part15a208s00 : Part 15 208 [false,false] :=
  @combine 15 208 [false,false] (by decide) part15a208s000 part15a208s100

theorem part15a208s010 : Part 15 208 [false,true,false] :=
  @free_part 208 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a208s010)

theorem part15a208s110 : Part 15 208 [true,true,false] :=
  @free_part 208 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a208s110)

theorem part15a208s10 : Part 15 208 [true,false] :=
  @combine 15 208 [true,false] (by decide) part15a208s010 part15a208s110

theorem part15a208s0 : Part 15 208 [false] :=
  @combine 15 208 [false] (by decide) part15a208s00 part15a208s10

theorem part15a208s001 : Part 15 208 [false,false,true] :=
  @free_part 208 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a208s001)

theorem part15a208s101 : Part 15 208 [true,false,true] :=
  @free_part 208 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a208s101)

theorem part15a208s01 : Part 15 208 [false,true] :=
  @combine 15 208 [false,true] (by decide) part15a208s001 part15a208s101

theorem part15a208s011 : Part 15 208 [false,true,true] :=
  @free_part 208 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a208s011)

theorem part15a208s111 : Part 15 208 [true,true,true] :=
  @free_part 208 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a208s111)

theorem part15a208s11 : Part 15 208 [true,true] :=
  @combine 15 208 [true,true] (by decide) part15a208s011 part15a208s111

theorem part15a208s1 : Part 15 208 [true] :=
  @combine 15 208 [true] (by decide) part15a208s01 part15a208s11

theorem part15a208s : Part 15 208 [] :=
  @combine 15 208 [] (by decide) part15a208s0 part15a208s1

theorem row15a208n1 : Block 15 208 1 :=
  by
    intro i hl hu
    rw [show i=208 by omega]
    exact finish part15a208s

theorem row15a207n2 : Block 15 207 2 :=
  @merge 15 207 1 1 row15a207n1 row15a208n1

theorem part15a209s000 : Part 15 209 [false,false,false] :=
  @free_part 209 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a209s000)

theorem part15a209s100 : Part 15 209 [true,false,false] :=
  @free_part 209 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a209s100)

theorem part15a209s00 : Part 15 209 [false,false] :=
  @combine 15 209 [false,false] (by decide) part15a209s000 part15a209s100

theorem part15a209s010 : Part 15 209 [false,true,false] :=
  @free_part 209 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a209s010)

theorem part15a209s110 : Part 15 209 [true,true,false] :=
  @free_part 209 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a209s110)

theorem part15a209s10 : Part 15 209 [true,false] :=
  @combine 15 209 [true,false] (by decide) part15a209s010 part15a209s110

theorem part15a209s0 : Part 15 209 [false] :=
  @combine 15 209 [false] (by decide) part15a209s00 part15a209s10

theorem part15a209s001 : Part 15 209 [false,false,true] :=
  @free_part 209 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a209s001)

theorem part15a209s101 : Part 15 209 [true,false,true] :=
  @free_part 209 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a209s101)

theorem part15a209s01 : Part 15 209 [false,true] :=
  @combine 15 209 [false,true] (by decide) part15a209s001 part15a209s101

theorem part15a209s011 : Part 15 209 [false,true,true] :=
  @free_part 209 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a209s011)

theorem part15a209s111 : Part 15 209 [true,true,true] :=
  @free_part 209 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a209s111)

theorem part15a209s11 : Part 15 209 [true,true] :=
  @combine 15 209 [true,true] (by decide) part15a209s011 part15a209s111

theorem part15a209s1 : Part 15 209 [true] :=
  @combine 15 209 [true] (by decide) part15a209s01 part15a209s11

theorem part15a209s : Part 15 209 [] :=
  @combine 15 209 [] (by decide) part15a209s0 part15a209s1

theorem row15a209n1 : Block 15 209 1 :=
  by
    intro i hl hu
    rw [show i=209 by omega]
    exact finish part15a209s

theorem part15a210s000 : Part 15 210 [false,false,false] :=
  @free_part 210 11 [false,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a210s000)

theorem part15a210s100 : Part 15 210 [true,false,false] :=
  @free_part 210 11 [true,false,false] (by decide) (by decide) (Light.liftFree Light.cpart15a210s100)

theorem part15a210s00 : Part 15 210 [false,false] :=
  @combine 15 210 [false,false] (by decide) part15a210s000 part15a210s100

theorem part15a210s010 : Part 15 210 [false,true,false] :=
  @free_part 210 11 [false,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a210s010)

theorem part15a210s110 : Part 15 210 [true,true,false] :=
  @free_part 210 11 [true,true,false] (by decide) (by decide) (Light.liftFree Light.cpart15a210s110)

theorem part15a210s10 : Part 15 210 [true,false] :=
  @combine 15 210 [true,false] (by decide) part15a210s010 part15a210s110

theorem part15a210s0 : Part 15 210 [false] :=
  @combine 15 210 [false] (by decide) part15a210s00 part15a210s10

theorem part15a210s001 : Part 15 210 [false,false,true] :=
  @free_part 210 11 [false,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a210s001)

theorem part15a210s101 : Part 15 210 [true,false,true] :=
  @free_part 210 11 [true,false,true] (by decide) (by decide) (Light.liftFree Light.cpart15a210s101)

theorem part15a210s01 : Part 15 210 [false,true] :=
  @combine 15 210 [false,true] (by decide) part15a210s001 part15a210s101

theorem part15a210s011 : Part 15 210 [false,true,true] :=
  @free_part 210 11 [false,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a210s011)

theorem part15a210s111 : Part 15 210 [true,true,true] :=
  @free_part 210 11 [true,true,true] (by decide) (by decide) (Light.liftFree Light.cpart15a210s111)

theorem part15a210s11 : Part 15 210 [true,true] :=
  @combine 15 210 [true,true] (by decide) part15a210s011 part15a210s111

theorem part15a210s1 : Part 15 210 [true] :=
  @combine 15 210 [true] (by decide) part15a210s01 part15a210s11

theorem part15a210s : Part 15 210 [] :=
  @combine 15 210 [] (by decide) part15a210s0 part15a210s1

theorem row15a210n1 : Block 15 210 1 :=
  by
    intro i hl hu
    rw [show i=210 by omega]
    exact finish part15a210s

theorem row15a209n2 : Block 15 209 2 :=
  @merge 15 209 1 1 row15a209n1 row15a210n1

theorem row15a207n4 : Block 15 207 4 :=
  @merge 15 207 2 2 row15a207n2 row15a209n2

theorem row15a204n7 : Block 15 204 7 :=
  @merge 15 204 3 4 row15a204n3 row15a207n4

theorem row15a197n14 : Block 15 197 14 :=
  @merge 15 197 7 7 row15a197n7 row15a204n7

theorem row15a47n30 : Block 15 47 30 :=
  @merge 15 47 15 15 row15a47n15 row15a62n15

theorem row15a32n45 : Block 15 32 45 :=
  @merge 15 32 15 30 row15a32n15 row15a47n30

theorem row15a92n30 : Block 15 92 30 :=
  @merge 15 92 15 15 row15a92n15 row15a107n15

theorem row15a77n45 : Block 15 77 45 :=
  @merge 15 77 15 30 row15a77n15 row15a92n30

theorem row15a32n90 : Block 15 32 90 :=
  @merge 15 32 45 45 row15a32n45 row15a77n45

theorem row15a137n30 : Block 15 137 30 :=
  @merge 15 137 15 15 row15a137n15 row15a152n15

theorem row15a122n45 : Block 15 122 45 :=
  @merge 15 122 15 30 row15a122n15 row15a137n30

theorem row15a182n29 : Block 15 182 29 :=
  @merge 15 182 15 14 row15a182n15 row15a197n14

theorem row15a167n44 : Block 15 167 44 :=
  @merge 15 167 15 29 row15a167n15 row15a182n29

theorem row15a122n89 : Block 15 122 89 :=
  @merge 15 122 45 44 row15a122n45 row15a167n44

theorem row15a32n179 : Block 15 32 179 :=
  @merge 15 32 90 89 row15a32n90 row15a122n89

end PathPeriods.SearchBatch
