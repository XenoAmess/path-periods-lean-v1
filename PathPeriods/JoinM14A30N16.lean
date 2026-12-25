module

public import PathPeriods.LightProof
public import PathPeriods.DataM14A30N16

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem part14a30s0 : Part 14 30 [false] :=
  @free_part 30 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a30s0)

theorem part14a30s1 : Part 14 30 [true] :=
  @free_part 30 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a30s1)

theorem part14a30s : Part 14 30 [] :=
  @combine 14 30 [] (by decide) part14a30s0 part14a30s1

theorem row14a30n1 : Block 14 30 1 :=
  by
    intro i hl hu
    rw [show i=30 by omega]
    exact finish part14a30s

theorem part14a31s0 : Part 14 31 [false] :=
  @free_part 31 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a31s0)

theorem part14a31s1 : Part 14 31 [true] :=
  @free_part 31 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a31s1)

theorem part14a31s : Part 14 31 [] :=
  @combine 14 31 [] (by decide) part14a31s0 part14a31s1

theorem row14a31n1 : Block 14 31 1 :=
  by
    intro i hl hu
    rw [show i=31 by omega]
    exact finish part14a31s

theorem row14a30n2 : Block 14 30 2 :=
  @merge 14 30 1 1 row14a30n1 row14a31n1

theorem part14a32s0 : Part 14 32 [false] :=
  @free_part 32 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a32s0)

theorem part14a32s1 : Part 14 32 [true] :=
  @free_part 32 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a32s1)

theorem part14a32s : Part 14 32 [] :=
  @combine 14 32 [] (by decide) part14a32s0 part14a32s1

theorem row14a32n1 : Block 14 32 1 :=
  by
    intro i hl hu
    rw [show i=32 by omega]
    exact finish part14a32s

theorem part14a33s0 : Part 14 33 [false] :=
  @free_part 33 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a33s0)

theorem part14a33s1 : Part 14 33 [true] :=
  @free_part 33 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a33s1)

theorem part14a33s : Part 14 33 [] :=
  @combine 14 33 [] (by decide) part14a33s0 part14a33s1

theorem row14a33n1 : Block 14 33 1 :=
  by
    intro i hl hu
    rw [show i=33 by omega]
    exact finish part14a33s

theorem row14a32n2 : Block 14 32 2 :=
  @merge 14 32 1 1 row14a32n1 row14a33n1

theorem row14a30n4 : Block 14 30 4 :=
  @merge 14 30 2 2 row14a30n2 row14a32n2

theorem part14a34s0 : Part 14 34 [false] :=
  @free_part 34 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a34s0)

theorem part14a34s1 : Part 14 34 [true] :=
  @free_part 34 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a34s1)

theorem part14a34s : Part 14 34 [] :=
  @combine 14 34 [] (by decide) part14a34s0 part14a34s1

theorem row14a34n1 : Block 14 34 1 :=
  by
    intro i hl hu
    rw [show i=34 by omega]
    exact finish part14a34s

theorem part14a35s0 : Part 14 35 [false] :=
  @free_part 35 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a35s0)

theorem part14a35s1 : Part 14 35 [true] :=
  @free_part 35 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a35s1)

theorem part14a35s : Part 14 35 [] :=
  @combine 14 35 [] (by decide) part14a35s0 part14a35s1

theorem row14a35n1 : Block 14 35 1 :=
  by
    intro i hl hu
    rw [show i=35 by omega]
    exact finish part14a35s

theorem row14a34n2 : Block 14 34 2 :=
  @merge 14 34 1 1 row14a34n1 row14a35n1

theorem part14a36s0 : Part 14 36 [false] :=
  @free_part 36 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a36s0)

theorem part14a36s1 : Part 14 36 [true] :=
  @free_part 36 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a36s1)

theorem part14a36s : Part 14 36 [] :=
  @combine 14 36 [] (by decide) part14a36s0 part14a36s1

theorem row14a36n1 : Block 14 36 1 :=
  by
    intro i hl hu
    rw [show i=36 by omega]
    exact finish part14a36s

theorem part14a37s0 : Part 14 37 [false] :=
  @free_part 37 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a37s0)

theorem part14a37s1 : Part 14 37 [true] :=
  @free_part 37 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a37s1)

theorem part14a37s : Part 14 37 [] :=
  @combine 14 37 [] (by decide) part14a37s0 part14a37s1

theorem row14a37n1 : Block 14 37 1 :=
  by
    intro i hl hu
    rw [show i=37 by omega]
    exact finish part14a37s

theorem row14a36n2 : Block 14 36 2 :=
  @merge 14 36 1 1 row14a36n1 row14a37n1

theorem row14a34n4 : Block 14 34 4 :=
  @merge 14 34 2 2 row14a34n2 row14a36n2

theorem row14a30n8 : Block 14 30 8 :=
  @merge 14 30 4 4 row14a30n4 row14a34n4

theorem part14a38s0 : Part 14 38 [false] :=
  @free_part 38 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a38s0)

theorem part14a38s1 : Part 14 38 [true] :=
  @free_part 38 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a38s1)

theorem part14a38s : Part 14 38 [] :=
  @combine 14 38 [] (by decide) part14a38s0 part14a38s1

theorem row14a38n1 : Block 14 38 1 :=
  by
    intro i hl hu
    rw [show i=38 by omega]
    exact finish part14a38s

theorem part14a39s0 : Part 14 39 [false] :=
  @free_part 39 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a39s0)

theorem part14a39s1 : Part 14 39 [true] :=
  @free_part 39 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a39s1)

theorem part14a39s : Part 14 39 [] :=
  @combine 14 39 [] (by decide) part14a39s0 part14a39s1

theorem row14a39n1 : Block 14 39 1 :=
  by
    intro i hl hu
    rw [show i=39 by omega]
    exact finish part14a39s

theorem row14a38n2 : Block 14 38 2 :=
  @merge 14 38 1 1 row14a38n1 row14a39n1

theorem part14a40s0 : Part 14 40 [false] :=
  @free_part 40 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a40s0)

theorem part14a40s1 : Part 14 40 [true] :=
  @free_part 40 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a40s1)

theorem part14a40s : Part 14 40 [] :=
  @combine 14 40 [] (by decide) part14a40s0 part14a40s1

theorem row14a40n1 : Block 14 40 1 :=
  by
    intro i hl hu
    rw [show i=40 by omega]
    exact finish part14a40s

theorem part14a41s0 : Part 14 41 [false] :=
  @free_part 41 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a41s0)

theorem part14a41s1 : Part 14 41 [true] :=
  @free_part 41 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a41s1)

theorem part14a41s : Part 14 41 [] :=
  @combine 14 41 [] (by decide) part14a41s0 part14a41s1

theorem row14a41n1 : Block 14 41 1 :=
  by
    intro i hl hu
    rw [show i=41 by omega]
    exact finish part14a41s

theorem row14a40n2 : Block 14 40 2 :=
  @merge 14 40 1 1 row14a40n1 row14a41n1

theorem row14a38n4 : Block 14 38 4 :=
  @merge 14 38 2 2 row14a38n2 row14a40n2

theorem part14a42s0 : Part 14 42 [false] :=
  @free_part 42 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a42s0)

theorem part14a42s1 : Part 14 42 [true] :=
  @free_part 42 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a42s1)

theorem part14a42s : Part 14 42 [] :=
  @combine 14 42 [] (by decide) part14a42s0 part14a42s1

theorem row14a42n1 : Block 14 42 1 :=
  by
    intro i hl hu
    rw [show i=42 by omega]
    exact finish part14a42s

theorem part14a43s0 : Part 14 43 [false] :=
  @free_part 43 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a43s0)

theorem part14a43s1 : Part 14 43 [true] :=
  @free_part 43 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a43s1)

theorem part14a43s : Part 14 43 [] :=
  @combine 14 43 [] (by decide) part14a43s0 part14a43s1

theorem row14a43n1 : Block 14 43 1 :=
  by
    intro i hl hu
    rw [show i=43 by omega]
    exact finish part14a43s

theorem row14a42n2 : Block 14 42 2 :=
  @merge 14 42 1 1 row14a42n1 row14a43n1

theorem part14a44s0 : Part 14 44 [false] :=
  @free_part 44 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a44s0)

theorem part14a44s1 : Part 14 44 [true] :=
  @free_part 44 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a44s1)

theorem part14a44s : Part 14 44 [] :=
  @combine 14 44 [] (by decide) part14a44s0 part14a44s1

theorem row14a44n1 : Block 14 44 1 :=
  by
    intro i hl hu
    rw [show i=44 by omega]
    exact finish part14a44s

theorem part14a45s0 : Part 14 45 [false] :=
  @free_part 45 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a45s0)

theorem part14a45s1 : Part 14 45 [true] :=
  @free_part 45 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a45s1)

theorem part14a45s : Part 14 45 [] :=
  @combine 14 45 [] (by decide) part14a45s0 part14a45s1

theorem row14a45n1 : Block 14 45 1 :=
  by
    intro i hl hu
    rw [show i=45 by omega]
    exact finish part14a45s

theorem row14a44n2 : Block 14 44 2 :=
  @merge 14 44 1 1 row14a44n1 row14a45n1

theorem row14a42n4 : Block 14 42 4 :=
  @merge 14 42 2 2 row14a42n2 row14a44n2

theorem row14a38n8 : Block 14 38 8 :=
  @merge 14 38 4 4 row14a38n4 row14a42n4

theorem row14a30n16 : Block 14 30 16 :=
  @merge 14 30 8 8 row14a30n8 row14a38n8

end PathPeriods.SearchBatch
