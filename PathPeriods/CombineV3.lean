module

public import PathPeriods.LightProof
public import PathPeriods.JoinM14A30N16
public import PathPeriods.DataM14A46N40
public import PathPeriods.DataM14A86N40
public import PathPeriods.DataM14A126N40
public import PathPeriods.DataM14A166N31

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem part14a46s0 : Part 14 46 [false] :=
  @free_part 46 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a46s0)

theorem part14a46s1 : Part 14 46 [true] :=
  @free_part 46 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a46s1)

theorem part14a46s : Part 14 46 [] :=
  @combine 14 46 [] (by decide) part14a46s0 part14a46s1

theorem row14a46n1 : Block 14 46 1 :=
  by
    intro i hl hu
    rw [show i=46 by omega]
    exact finish part14a46s

theorem part14a47s0 : Part 14 47 [false] :=
  @free_part 47 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a47s0)

theorem part14a47s1 : Part 14 47 [true] :=
  @free_part 47 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a47s1)

theorem part14a47s : Part 14 47 [] :=
  @combine 14 47 [] (by decide) part14a47s0 part14a47s1

theorem row14a47n1 : Block 14 47 1 :=
  by
    intro i hl hu
    rw [show i=47 by omega]
    exact finish part14a47s

theorem row14a46n2 : Block 14 46 2 :=
  @merge 14 46 1 1 row14a46n1 row14a47n1

theorem part14a48s0 : Part 14 48 [false] :=
  @free_part 48 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a48s0)

theorem part14a48s1 : Part 14 48 [true] :=
  @free_part 48 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a48s1)

theorem part14a48s : Part 14 48 [] :=
  @combine 14 48 [] (by decide) part14a48s0 part14a48s1

theorem row14a48n1 : Block 14 48 1 :=
  by
    intro i hl hu
    rw [show i=48 by omega]
    exact finish part14a48s

theorem part14a49s0 : Part 14 49 [false] :=
  @free_part 49 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a49s0)

theorem part14a49s1 : Part 14 49 [true] :=
  @free_part 49 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a49s1)

theorem part14a49s : Part 14 49 [] :=
  @combine 14 49 [] (by decide) part14a49s0 part14a49s1

theorem row14a49n1 : Block 14 49 1 :=
  by
    intro i hl hu
    rw [show i=49 by omega]
    exact finish part14a49s

theorem part14a50s0 : Part 14 50 [false] :=
  @free_part 50 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a50s0)

theorem part14a50s1 : Part 14 50 [true] :=
  @free_part 50 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a50s1)

theorem part14a50s : Part 14 50 [] :=
  @combine 14 50 [] (by decide) part14a50s0 part14a50s1

theorem row14a50n1 : Block 14 50 1 :=
  by
    intro i hl hu
    rw [show i=50 by omega]
    exact finish part14a50s

theorem row14a49n2 : Block 14 49 2 :=
  @merge 14 49 1 1 row14a49n1 row14a50n1

theorem row14a48n3 : Block 14 48 3 :=
  @merge 14 48 1 2 row14a48n1 row14a49n2

theorem row14a46n5 : Block 14 46 5 :=
  @merge 14 46 2 3 row14a46n2 row14a48n3

theorem part14a51s0 : Part 14 51 [false] :=
  @free_part 51 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a51s0)

theorem part14a51s1 : Part 14 51 [true] :=
  @free_part 51 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a51s1)

theorem part14a51s : Part 14 51 [] :=
  @combine 14 51 [] (by decide) part14a51s0 part14a51s1

theorem row14a51n1 : Block 14 51 1 :=
  by
    intro i hl hu
    rw [show i=51 by omega]
    exact finish part14a51s

theorem part14a52s0 : Part 14 52 [false] :=
  @free_part 52 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a52s0)

theorem part14a52s1 : Part 14 52 [true] :=
  @free_part 52 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a52s1)

theorem part14a52s : Part 14 52 [] :=
  @combine 14 52 [] (by decide) part14a52s0 part14a52s1

theorem row14a52n1 : Block 14 52 1 :=
  by
    intro i hl hu
    rw [show i=52 by omega]
    exact finish part14a52s

theorem row14a51n2 : Block 14 51 2 :=
  @merge 14 51 1 1 row14a51n1 row14a52n1

theorem part14a53s0 : Part 14 53 [false] :=
  @free_part 53 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a53s0)

theorem part14a53s1 : Part 14 53 [true] :=
  @free_part 53 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a53s1)

theorem part14a53s : Part 14 53 [] :=
  @combine 14 53 [] (by decide) part14a53s0 part14a53s1

theorem row14a53n1 : Block 14 53 1 :=
  by
    intro i hl hu
    rw [show i=53 by omega]
    exact finish part14a53s

theorem part14a54s0 : Part 14 54 [false] :=
  @free_part 54 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a54s0)

theorem part14a54s1 : Part 14 54 [true] :=
  @free_part 54 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a54s1)

theorem part14a54s : Part 14 54 [] :=
  @combine 14 54 [] (by decide) part14a54s0 part14a54s1

theorem row14a54n1 : Block 14 54 1 :=
  by
    intro i hl hu
    rw [show i=54 by omega]
    exact finish part14a54s

theorem part14a55s0 : Part 14 55 [false] :=
  @free_part 55 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a55s0)

theorem part14a55s1 : Part 14 55 [true] :=
  @free_part 55 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a55s1)

theorem part14a55s : Part 14 55 [] :=
  @combine 14 55 [] (by decide) part14a55s0 part14a55s1

theorem row14a55n1 : Block 14 55 1 :=
  by
    intro i hl hu
    rw [show i=55 by omega]
    exact finish part14a55s

theorem row14a54n2 : Block 14 54 2 :=
  @merge 14 54 1 1 row14a54n1 row14a55n1

theorem row14a53n3 : Block 14 53 3 :=
  @merge 14 53 1 2 row14a53n1 row14a54n2

theorem row14a51n5 : Block 14 51 5 :=
  @merge 14 51 2 3 row14a51n2 row14a53n3

theorem row14a46n10 : Block 14 46 10 :=
  @merge 14 46 5 5 row14a46n5 row14a51n5

theorem part14a56s0 : Part 14 56 [false] :=
  @free_part 56 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a56s0)

theorem part14a56s1 : Part 14 56 [true] :=
  @free_part 56 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a56s1)

theorem part14a56s : Part 14 56 [] :=
  @combine 14 56 [] (by decide) part14a56s0 part14a56s1

theorem row14a56n1 : Block 14 56 1 :=
  by
    intro i hl hu
    rw [show i=56 by omega]
    exact finish part14a56s

theorem part14a57s0 : Part 14 57 [false] :=
  @free_part 57 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a57s0)

theorem part14a57s1 : Part 14 57 [true] :=
  @free_part 57 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a57s1)

theorem part14a57s : Part 14 57 [] :=
  @combine 14 57 [] (by decide) part14a57s0 part14a57s1

theorem row14a57n1 : Block 14 57 1 :=
  by
    intro i hl hu
    rw [show i=57 by omega]
    exact finish part14a57s

theorem row14a56n2 : Block 14 56 2 :=
  @merge 14 56 1 1 row14a56n1 row14a57n1

theorem part14a58s0 : Part 14 58 [false] :=
  @free_part 58 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a58s0)

theorem part14a58s1 : Part 14 58 [true] :=
  @free_part 58 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a58s1)

theorem part14a58s : Part 14 58 [] :=
  @combine 14 58 [] (by decide) part14a58s0 part14a58s1

theorem row14a58n1 : Block 14 58 1 :=
  by
    intro i hl hu
    rw [show i=58 by omega]
    exact finish part14a58s

theorem part14a59s0 : Part 14 59 [false] :=
  @free_part 59 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a59s0)

theorem part14a59s1 : Part 14 59 [true] :=
  @free_part 59 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a59s1)

theorem part14a59s : Part 14 59 [] :=
  @combine 14 59 [] (by decide) part14a59s0 part14a59s1

theorem row14a59n1 : Block 14 59 1 :=
  by
    intro i hl hu
    rw [show i=59 by omega]
    exact finish part14a59s

theorem part14a60s0 : Part 14 60 [false] :=
  @free_part 60 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a60s0)

theorem part14a60s1 : Part 14 60 [true] :=
  @free_part 60 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a60s1)

theorem part14a60s : Part 14 60 [] :=
  @combine 14 60 [] (by decide) part14a60s0 part14a60s1

theorem row14a60n1 : Block 14 60 1 :=
  by
    intro i hl hu
    rw [show i=60 by omega]
    exact finish part14a60s

theorem row14a59n2 : Block 14 59 2 :=
  @merge 14 59 1 1 row14a59n1 row14a60n1

theorem row14a58n3 : Block 14 58 3 :=
  @merge 14 58 1 2 row14a58n1 row14a59n2

theorem row14a56n5 : Block 14 56 5 :=
  @merge 14 56 2 3 row14a56n2 row14a58n3

theorem part14a61s0 : Part 14 61 [false] :=
  @free_part 61 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a61s0)

theorem part14a61s1 : Part 14 61 [true] :=
  @free_part 61 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a61s1)

theorem part14a61s : Part 14 61 [] :=
  @combine 14 61 [] (by decide) part14a61s0 part14a61s1

theorem row14a61n1 : Block 14 61 1 :=
  by
    intro i hl hu
    rw [show i=61 by omega]
    exact finish part14a61s

theorem part14a62s0 : Part 14 62 [false] :=
  @free_part 62 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a62s0)

theorem part14a62s1 : Part 14 62 [true] :=
  @free_part 62 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a62s1)

theorem part14a62s : Part 14 62 [] :=
  @combine 14 62 [] (by decide) part14a62s0 part14a62s1

theorem row14a62n1 : Block 14 62 1 :=
  by
    intro i hl hu
    rw [show i=62 by omega]
    exact finish part14a62s

theorem row14a61n2 : Block 14 61 2 :=
  @merge 14 61 1 1 row14a61n1 row14a62n1

theorem part14a63s0 : Part 14 63 [false] :=
  @free_part 63 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a63s0)

theorem part14a63s1 : Part 14 63 [true] :=
  @free_part 63 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a63s1)

theorem part14a63s : Part 14 63 [] :=
  @combine 14 63 [] (by decide) part14a63s0 part14a63s1

theorem row14a63n1 : Block 14 63 1 :=
  by
    intro i hl hu
    rw [show i=63 by omega]
    exact finish part14a63s

theorem part14a64s0 : Part 14 64 [false] :=
  @free_part 64 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a64s0)

theorem part14a64s1 : Part 14 64 [true] :=
  @free_part 64 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a64s1)

theorem part14a64s : Part 14 64 [] :=
  @combine 14 64 [] (by decide) part14a64s0 part14a64s1

theorem row14a64n1 : Block 14 64 1 :=
  by
    intro i hl hu
    rw [show i=64 by omega]
    exact finish part14a64s

theorem part14a65s0 : Part 14 65 [false] :=
  @free_part 65 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a65s0)

theorem part14a65s1 : Part 14 65 [true] :=
  @free_part 65 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a65s1)

theorem part14a65s : Part 14 65 [] :=
  @combine 14 65 [] (by decide) part14a65s0 part14a65s1

theorem row14a65n1 : Block 14 65 1 :=
  by
    intro i hl hu
    rw [show i=65 by omega]
    exact finish part14a65s

theorem row14a64n2 : Block 14 64 2 :=
  @merge 14 64 1 1 row14a64n1 row14a65n1

theorem row14a63n3 : Block 14 63 3 :=
  @merge 14 63 1 2 row14a63n1 row14a64n2

theorem row14a61n5 : Block 14 61 5 :=
  @merge 14 61 2 3 row14a61n2 row14a63n3

theorem row14a56n10 : Block 14 56 10 :=
  @merge 14 56 5 5 row14a56n5 row14a61n5

theorem row14a46n20 : Block 14 46 20 :=
  @merge 14 46 10 10 row14a46n10 row14a56n10

theorem part14a66s0 : Part 14 66 [false] :=
  @free_part 66 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a66s0)

theorem part14a66s1 : Part 14 66 [true] :=
  @free_part 66 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a66s1)

theorem part14a66s : Part 14 66 [] :=
  @combine 14 66 [] (by decide) part14a66s0 part14a66s1

theorem row14a66n1 : Block 14 66 1 :=
  by
    intro i hl hu
    rw [show i=66 by omega]
    exact finish part14a66s

theorem part14a67s0 : Part 14 67 [false] :=
  @free_part 67 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a67s0)

theorem part14a67s1 : Part 14 67 [true] :=
  @free_part 67 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a67s1)

theorem part14a67s : Part 14 67 [] :=
  @combine 14 67 [] (by decide) part14a67s0 part14a67s1

theorem row14a67n1 : Block 14 67 1 :=
  by
    intro i hl hu
    rw [show i=67 by omega]
    exact finish part14a67s

theorem row14a66n2 : Block 14 66 2 :=
  @merge 14 66 1 1 row14a66n1 row14a67n1

theorem part14a68s0 : Part 14 68 [false] :=
  @free_part 68 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a68s0)

theorem part14a68s1 : Part 14 68 [true] :=
  @free_part 68 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a68s1)

theorem part14a68s : Part 14 68 [] :=
  @combine 14 68 [] (by decide) part14a68s0 part14a68s1

theorem row14a68n1 : Block 14 68 1 :=
  by
    intro i hl hu
    rw [show i=68 by omega]
    exact finish part14a68s

theorem part14a69s0 : Part 14 69 [false] :=
  @free_part 69 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a69s0)

theorem part14a69s1 : Part 14 69 [true] :=
  @free_part 69 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a69s1)

theorem part14a69s : Part 14 69 [] :=
  @combine 14 69 [] (by decide) part14a69s0 part14a69s1

theorem row14a69n1 : Block 14 69 1 :=
  by
    intro i hl hu
    rw [show i=69 by omega]
    exact finish part14a69s

theorem part14a70s0 : Part 14 70 [false] :=
  @free_part 70 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a70s0)

theorem part14a70s1 : Part 14 70 [true] :=
  @free_part 70 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a70s1)

theorem part14a70s : Part 14 70 [] :=
  @combine 14 70 [] (by decide) part14a70s0 part14a70s1

theorem row14a70n1 : Block 14 70 1 :=
  by
    intro i hl hu
    rw [show i=70 by omega]
    exact finish part14a70s

theorem row14a69n2 : Block 14 69 2 :=
  @merge 14 69 1 1 row14a69n1 row14a70n1

theorem row14a68n3 : Block 14 68 3 :=
  @merge 14 68 1 2 row14a68n1 row14a69n2

theorem row14a66n5 : Block 14 66 5 :=
  @merge 14 66 2 3 row14a66n2 row14a68n3

theorem part14a71s0 : Part 14 71 [false] :=
  @free_part 71 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a71s0)

theorem part14a71s1 : Part 14 71 [true] :=
  @free_part 71 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a71s1)

theorem part14a71s : Part 14 71 [] :=
  @combine 14 71 [] (by decide) part14a71s0 part14a71s1

theorem row14a71n1 : Block 14 71 1 :=
  by
    intro i hl hu
    rw [show i=71 by omega]
    exact finish part14a71s

theorem part14a72s0 : Part 14 72 [false] :=
  @free_part 72 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a72s0)

theorem part14a72s1 : Part 14 72 [true] :=
  @free_part 72 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a72s1)

theorem part14a72s : Part 14 72 [] :=
  @combine 14 72 [] (by decide) part14a72s0 part14a72s1

theorem row14a72n1 : Block 14 72 1 :=
  by
    intro i hl hu
    rw [show i=72 by omega]
    exact finish part14a72s

theorem row14a71n2 : Block 14 71 2 :=
  @merge 14 71 1 1 row14a71n1 row14a72n1

theorem part14a73s0 : Part 14 73 [false] :=
  @free_part 73 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a73s0)

theorem part14a73s1 : Part 14 73 [true] :=
  @free_part 73 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a73s1)

theorem part14a73s : Part 14 73 [] :=
  @combine 14 73 [] (by decide) part14a73s0 part14a73s1

theorem row14a73n1 : Block 14 73 1 :=
  by
    intro i hl hu
    rw [show i=73 by omega]
    exact finish part14a73s

theorem part14a74s0 : Part 14 74 [false] :=
  @free_part 74 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a74s0)

theorem part14a74s1 : Part 14 74 [true] :=
  @free_part 74 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a74s1)

theorem part14a74s : Part 14 74 [] :=
  @combine 14 74 [] (by decide) part14a74s0 part14a74s1

theorem row14a74n1 : Block 14 74 1 :=
  by
    intro i hl hu
    rw [show i=74 by omega]
    exact finish part14a74s

theorem part14a75s0 : Part 14 75 [false] :=
  @free_part 75 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a75s0)

theorem part14a75s1 : Part 14 75 [true] :=
  @free_part 75 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a75s1)

theorem part14a75s : Part 14 75 [] :=
  @combine 14 75 [] (by decide) part14a75s0 part14a75s1

theorem row14a75n1 : Block 14 75 1 :=
  by
    intro i hl hu
    rw [show i=75 by omega]
    exact finish part14a75s

theorem row14a74n2 : Block 14 74 2 :=
  @merge 14 74 1 1 row14a74n1 row14a75n1

theorem row14a73n3 : Block 14 73 3 :=
  @merge 14 73 1 2 row14a73n1 row14a74n2

theorem row14a71n5 : Block 14 71 5 :=
  @merge 14 71 2 3 row14a71n2 row14a73n3

theorem row14a66n10 : Block 14 66 10 :=
  @merge 14 66 5 5 row14a66n5 row14a71n5

theorem part14a76s0 : Part 14 76 [false] :=
  @free_part 76 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a76s0)

theorem part14a76s1 : Part 14 76 [true] :=
  @free_part 76 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a76s1)

theorem part14a76s : Part 14 76 [] :=
  @combine 14 76 [] (by decide) part14a76s0 part14a76s1

theorem row14a76n1 : Block 14 76 1 :=
  by
    intro i hl hu
    rw [show i=76 by omega]
    exact finish part14a76s

theorem part14a77s0 : Part 14 77 [false] :=
  @free_part 77 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a77s0)

theorem part14a77s1 : Part 14 77 [true] :=
  @free_part 77 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a77s1)

theorem part14a77s : Part 14 77 [] :=
  @combine 14 77 [] (by decide) part14a77s0 part14a77s1

theorem row14a77n1 : Block 14 77 1 :=
  by
    intro i hl hu
    rw [show i=77 by omega]
    exact finish part14a77s

theorem row14a76n2 : Block 14 76 2 :=
  @merge 14 76 1 1 row14a76n1 row14a77n1

theorem part14a78s0 : Part 14 78 [false] :=
  @free_part 78 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a78s0)

theorem part14a78s1 : Part 14 78 [true] :=
  @free_part 78 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a78s1)

theorem part14a78s : Part 14 78 [] :=
  @combine 14 78 [] (by decide) part14a78s0 part14a78s1

theorem row14a78n1 : Block 14 78 1 :=
  by
    intro i hl hu
    rw [show i=78 by omega]
    exact finish part14a78s

theorem part14a79s0 : Part 14 79 [false] :=
  @free_part 79 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a79s0)

theorem part14a79s1 : Part 14 79 [true] :=
  @free_part 79 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a79s1)

theorem part14a79s : Part 14 79 [] :=
  @combine 14 79 [] (by decide) part14a79s0 part14a79s1

theorem row14a79n1 : Block 14 79 1 :=
  by
    intro i hl hu
    rw [show i=79 by omega]
    exact finish part14a79s

theorem part14a80s0 : Part 14 80 [false] :=
  @free_part 80 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a80s0)

theorem part14a80s1 : Part 14 80 [true] :=
  @free_part 80 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a80s1)

theorem part14a80s : Part 14 80 [] :=
  @combine 14 80 [] (by decide) part14a80s0 part14a80s1

theorem row14a80n1 : Block 14 80 1 :=
  by
    intro i hl hu
    rw [show i=80 by omega]
    exact finish part14a80s

theorem row14a79n2 : Block 14 79 2 :=
  @merge 14 79 1 1 row14a79n1 row14a80n1

theorem row14a78n3 : Block 14 78 3 :=
  @merge 14 78 1 2 row14a78n1 row14a79n2

theorem row14a76n5 : Block 14 76 5 :=
  @merge 14 76 2 3 row14a76n2 row14a78n3

theorem part14a81s0 : Part 14 81 [false] :=
  @free_part 81 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a81s0)

theorem part14a81s1 : Part 14 81 [true] :=
  @free_part 81 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a81s1)

theorem part14a81s : Part 14 81 [] :=
  @combine 14 81 [] (by decide) part14a81s0 part14a81s1

theorem row14a81n1 : Block 14 81 1 :=
  by
    intro i hl hu
    rw [show i=81 by omega]
    exact finish part14a81s

theorem part14a82s0 : Part 14 82 [false] :=
  @free_part 82 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a82s0)

theorem part14a82s1 : Part 14 82 [true] :=
  @free_part 82 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a82s1)

theorem part14a82s : Part 14 82 [] :=
  @combine 14 82 [] (by decide) part14a82s0 part14a82s1

theorem row14a82n1 : Block 14 82 1 :=
  by
    intro i hl hu
    rw [show i=82 by omega]
    exact finish part14a82s

theorem row14a81n2 : Block 14 81 2 :=
  @merge 14 81 1 1 row14a81n1 row14a82n1

theorem part14a83s0 : Part 14 83 [false] :=
  @free_part 83 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a83s0)

theorem part14a83s1 : Part 14 83 [true] :=
  @free_part 83 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a83s1)

theorem part14a83s : Part 14 83 [] :=
  @combine 14 83 [] (by decide) part14a83s0 part14a83s1

theorem row14a83n1 : Block 14 83 1 :=
  by
    intro i hl hu
    rw [show i=83 by omega]
    exact finish part14a83s

theorem part14a84s0 : Part 14 84 [false] :=
  @free_part 84 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a84s0)

theorem part14a84s1 : Part 14 84 [true] :=
  @free_part 84 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a84s1)

theorem part14a84s : Part 14 84 [] :=
  @combine 14 84 [] (by decide) part14a84s0 part14a84s1

theorem row14a84n1 : Block 14 84 1 :=
  by
    intro i hl hu
    rw [show i=84 by omega]
    exact finish part14a84s

theorem part14a85s0 : Part 14 85 [false] :=
  @free_part 85 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a85s0)

theorem part14a85s1 : Part 14 85 [true] :=
  @free_part 85 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a85s1)

theorem part14a85s : Part 14 85 [] :=
  @combine 14 85 [] (by decide) part14a85s0 part14a85s1

theorem row14a85n1 : Block 14 85 1 :=
  by
    intro i hl hu
    rw [show i=85 by omega]
    exact finish part14a85s

theorem row14a84n2 : Block 14 84 2 :=
  @merge 14 84 1 1 row14a84n1 row14a85n1

theorem row14a83n3 : Block 14 83 3 :=
  @merge 14 83 1 2 row14a83n1 row14a84n2

theorem row14a81n5 : Block 14 81 5 :=
  @merge 14 81 2 3 row14a81n2 row14a83n3

theorem row14a76n10 : Block 14 76 10 :=
  @merge 14 76 5 5 row14a76n5 row14a81n5

theorem row14a66n20 : Block 14 66 20 :=
  @merge 14 66 10 10 row14a66n10 row14a76n10

theorem row14a46n40 : Block 14 46 40 :=
  @merge 14 46 20 20 row14a46n20 row14a66n20

theorem part14a86s0 : Part 14 86 [false] :=
  @free_part 86 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a86s0)

theorem part14a86s1 : Part 14 86 [true] :=
  @free_part 86 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a86s1)

theorem part14a86s : Part 14 86 [] :=
  @combine 14 86 [] (by decide) part14a86s0 part14a86s1

theorem row14a86n1 : Block 14 86 1 :=
  by
    intro i hl hu
    rw [show i=86 by omega]
    exact finish part14a86s

theorem part14a87s0 : Part 14 87 [false] :=
  @free_part 87 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a87s0)

theorem part14a87s1 : Part 14 87 [true] :=
  @free_part 87 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a87s1)

theorem part14a87s : Part 14 87 [] :=
  @combine 14 87 [] (by decide) part14a87s0 part14a87s1

theorem row14a87n1 : Block 14 87 1 :=
  by
    intro i hl hu
    rw [show i=87 by omega]
    exact finish part14a87s

theorem row14a86n2 : Block 14 86 2 :=
  @merge 14 86 1 1 row14a86n1 row14a87n1

theorem part14a88s0 : Part 14 88 [false] :=
  @free_part 88 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a88s0)

theorem part14a88s1 : Part 14 88 [true] :=
  @free_part 88 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a88s1)

theorem part14a88s : Part 14 88 [] :=
  @combine 14 88 [] (by decide) part14a88s0 part14a88s1

theorem row14a88n1 : Block 14 88 1 :=
  by
    intro i hl hu
    rw [show i=88 by omega]
    exact finish part14a88s

theorem part14a89s0 : Part 14 89 [false] :=
  @free_part 89 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a89s0)

theorem part14a89s1 : Part 14 89 [true] :=
  @free_part 89 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a89s1)

theorem part14a89s : Part 14 89 [] :=
  @combine 14 89 [] (by decide) part14a89s0 part14a89s1

theorem row14a89n1 : Block 14 89 1 :=
  by
    intro i hl hu
    rw [show i=89 by omega]
    exact finish part14a89s

theorem part14a90s0 : Part 14 90 [false] :=
  @free_part 90 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a90s0)

theorem part14a90s1 : Part 14 90 [true] :=
  @free_part 90 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a90s1)

theorem part14a90s : Part 14 90 [] :=
  @combine 14 90 [] (by decide) part14a90s0 part14a90s1

theorem row14a90n1 : Block 14 90 1 :=
  by
    intro i hl hu
    rw [show i=90 by omega]
    exact finish part14a90s

theorem row14a89n2 : Block 14 89 2 :=
  @merge 14 89 1 1 row14a89n1 row14a90n1

theorem row14a88n3 : Block 14 88 3 :=
  @merge 14 88 1 2 row14a88n1 row14a89n2

theorem row14a86n5 : Block 14 86 5 :=
  @merge 14 86 2 3 row14a86n2 row14a88n3

theorem part14a91s0 : Part 14 91 [false] :=
  @free_part 91 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a91s0)

theorem part14a91s1 : Part 14 91 [true] :=
  @free_part 91 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a91s1)

theorem part14a91s : Part 14 91 [] :=
  @combine 14 91 [] (by decide) part14a91s0 part14a91s1

theorem row14a91n1 : Block 14 91 1 :=
  by
    intro i hl hu
    rw [show i=91 by omega]
    exact finish part14a91s

theorem part14a92s0 : Part 14 92 [false] :=
  @free_part 92 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a92s0)

theorem part14a92s1 : Part 14 92 [true] :=
  @free_part 92 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a92s1)

theorem part14a92s : Part 14 92 [] :=
  @combine 14 92 [] (by decide) part14a92s0 part14a92s1

theorem row14a92n1 : Block 14 92 1 :=
  by
    intro i hl hu
    rw [show i=92 by omega]
    exact finish part14a92s

theorem row14a91n2 : Block 14 91 2 :=
  @merge 14 91 1 1 row14a91n1 row14a92n1

theorem part14a93s0 : Part 14 93 [false] :=
  @free_part 93 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a93s0)

theorem part14a93s1 : Part 14 93 [true] :=
  @free_part 93 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a93s1)

theorem part14a93s : Part 14 93 [] :=
  @combine 14 93 [] (by decide) part14a93s0 part14a93s1

theorem row14a93n1 : Block 14 93 1 :=
  by
    intro i hl hu
    rw [show i=93 by omega]
    exact finish part14a93s

theorem part14a94s0 : Part 14 94 [false] :=
  @free_part 94 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a94s0)

theorem part14a94s1 : Part 14 94 [true] :=
  @free_part 94 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a94s1)

theorem part14a94s : Part 14 94 [] :=
  @combine 14 94 [] (by decide) part14a94s0 part14a94s1

theorem row14a94n1 : Block 14 94 1 :=
  by
    intro i hl hu
    rw [show i=94 by omega]
    exact finish part14a94s

theorem part14a95s0 : Part 14 95 [false] :=
  @free_part 95 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a95s0)

theorem part14a95s1 : Part 14 95 [true] :=
  @free_part 95 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a95s1)

theorem part14a95s : Part 14 95 [] :=
  @combine 14 95 [] (by decide) part14a95s0 part14a95s1

theorem row14a95n1 : Block 14 95 1 :=
  by
    intro i hl hu
    rw [show i=95 by omega]
    exact finish part14a95s

theorem row14a94n2 : Block 14 94 2 :=
  @merge 14 94 1 1 row14a94n1 row14a95n1

theorem row14a93n3 : Block 14 93 3 :=
  @merge 14 93 1 2 row14a93n1 row14a94n2

theorem row14a91n5 : Block 14 91 5 :=
  @merge 14 91 2 3 row14a91n2 row14a93n3

theorem row14a86n10 : Block 14 86 10 :=
  @merge 14 86 5 5 row14a86n5 row14a91n5

theorem part14a96s0 : Part 14 96 [false] :=
  @free_part 96 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a96s0)

theorem part14a96s1 : Part 14 96 [true] :=
  @free_part 96 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a96s1)

theorem part14a96s : Part 14 96 [] :=
  @combine 14 96 [] (by decide) part14a96s0 part14a96s1

theorem row14a96n1 : Block 14 96 1 :=
  by
    intro i hl hu
    rw [show i=96 by omega]
    exact finish part14a96s

theorem part14a97s0 : Part 14 97 [false] :=
  @free_part 97 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a97s0)

theorem part14a97s1 : Part 14 97 [true] :=
  @free_part 97 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a97s1)

theorem part14a97s : Part 14 97 [] :=
  @combine 14 97 [] (by decide) part14a97s0 part14a97s1

theorem row14a97n1 : Block 14 97 1 :=
  by
    intro i hl hu
    rw [show i=97 by omega]
    exact finish part14a97s

theorem row14a96n2 : Block 14 96 2 :=
  @merge 14 96 1 1 row14a96n1 row14a97n1

theorem part14a98s0 : Part 14 98 [false] :=
  @free_part 98 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a98s0)

theorem part14a98s1 : Part 14 98 [true] :=
  @free_part 98 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a98s1)

theorem part14a98s : Part 14 98 [] :=
  @combine 14 98 [] (by decide) part14a98s0 part14a98s1

theorem row14a98n1 : Block 14 98 1 :=
  by
    intro i hl hu
    rw [show i=98 by omega]
    exact finish part14a98s

theorem part14a99s0 : Part 14 99 [false] :=
  @free_part 99 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a99s0)

theorem part14a99s1 : Part 14 99 [true] :=
  @free_part 99 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a99s1)

theorem part14a99s : Part 14 99 [] :=
  @combine 14 99 [] (by decide) part14a99s0 part14a99s1

theorem row14a99n1 : Block 14 99 1 :=
  by
    intro i hl hu
    rw [show i=99 by omega]
    exact finish part14a99s

theorem part14a100s0 : Part 14 100 [false] :=
  @free_part 100 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a100s0)

theorem part14a100s1 : Part 14 100 [true] :=
  @free_part 100 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a100s1)

theorem part14a100s : Part 14 100 [] :=
  @combine 14 100 [] (by decide) part14a100s0 part14a100s1

theorem row14a100n1 : Block 14 100 1 :=
  by
    intro i hl hu
    rw [show i=100 by omega]
    exact finish part14a100s

theorem row14a99n2 : Block 14 99 2 :=
  @merge 14 99 1 1 row14a99n1 row14a100n1

theorem row14a98n3 : Block 14 98 3 :=
  @merge 14 98 1 2 row14a98n1 row14a99n2

theorem row14a96n5 : Block 14 96 5 :=
  @merge 14 96 2 3 row14a96n2 row14a98n3

theorem part14a101s0 : Part 14 101 [false] :=
  @free_part 101 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a101s0)

theorem part14a101s1 : Part 14 101 [true] :=
  @free_part 101 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a101s1)

theorem part14a101s : Part 14 101 [] :=
  @combine 14 101 [] (by decide) part14a101s0 part14a101s1

theorem row14a101n1 : Block 14 101 1 :=
  by
    intro i hl hu
    rw [show i=101 by omega]
    exact finish part14a101s

theorem part14a102s0 : Part 14 102 [false] :=
  @free_part 102 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a102s0)

theorem part14a102s1 : Part 14 102 [true] :=
  @free_part 102 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a102s1)

theorem part14a102s : Part 14 102 [] :=
  @combine 14 102 [] (by decide) part14a102s0 part14a102s1

theorem row14a102n1 : Block 14 102 1 :=
  by
    intro i hl hu
    rw [show i=102 by omega]
    exact finish part14a102s

theorem row14a101n2 : Block 14 101 2 :=
  @merge 14 101 1 1 row14a101n1 row14a102n1

theorem part14a103s0 : Part 14 103 [false] :=
  @free_part 103 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a103s0)

theorem part14a103s1 : Part 14 103 [true] :=
  @free_part 103 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a103s1)

theorem part14a103s : Part 14 103 [] :=
  @combine 14 103 [] (by decide) part14a103s0 part14a103s1

theorem row14a103n1 : Block 14 103 1 :=
  by
    intro i hl hu
    rw [show i=103 by omega]
    exact finish part14a103s

theorem part14a104s0 : Part 14 104 [false] :=
  @free_part 104 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a104s0)

theorem part14a104s1 : Part 14 104 [true] :=
  @free_part 104 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a104s1)

theorem part14a104s : Part 14 104 [] :=
  @combine 14 104 [] (by decide) part14a104s0 part14a104s1

theorem row14a104n1 : Block 14 104 1 :=
  by
    intro i hl hu
    rw [show i=104 by omega]
    exact finish part14a104s

theorem part14a105s0 : Part 14 105 [false] :=
  @free_part 105 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a105s0)

theorem part14a105s1 : Part 14 105 [true] :=
  @free_part 105 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a105s1)

theorem part14a105s : Part 14 105 [] :=
  @combine 14 105 [] (by decide) part14a105s0 part14a105s1

theorem row14a105n1 : Block 14 105 1 :=
  by
    intro i hl hu
    rw [show i=105 by omega]
    exact finish part14a105s

theorem row14a104n2 : Block 14 104 2 :=
  @merge 14 104 1 1 row14a104n1 row14a105n1

theorem row14a103n3 : Block 14 103 3 :=
  @merge 14 103 1 2 row14a103n1 row14a104n2

theorem row14a101n5 : Block 14 101 5 :=
  @merge 14 101 2 3 row14a101n2 row14a103n3

theorem row14a96n10 : Block 14 96 10 :=
  @merge 14 96 5 5 row14a96n5 row14a101n5

theorem row14a86n20 : Block 14 86 20 :=
  @merge 14 86 10 10 row14a86n10 row14a96n10

theorem part14a106s0 : Part 14 106 [false] :=
  @free_part 106 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a106s0)

theorem part14a106s1 : Part 14 106 [true] :=
  @free_part 106 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a106s1)

theorem part14a106s : Part 14 106 [] :=
  @combine 14 106 [] (by decide) part14a106s0 part14a106s1

theorem row14a106n1 : Block 14 106 1 :=
  by
    intro i hl hu
    rw [show i=106 by omega]
    exact finish part14a106s

theorem part14a107s0 : Part 14 107 [false] :=
  @free_part 107 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a107s0)

theorem part14a107s1 : Part 14 107 [true] :=
  @free_part 107 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a107s1)

theorem part14a107s : Part 14 107 [] :=
  @combine 14 107 [] (by decide) part14a107s0 part14a107s1

theorem row14a107n1 : Block 14 107 1 :=
  by
    intro i hl hu
    rw [show i=107 by omega]
    exact finish part14a107s

theorem row14a106n2 : Block 14 106 2 :=
  @merge 14 106 1 1 row14a106n1 row14a107n1

theorem part14a108s0 : Part 14 108 [false] :=
  @free_part 108 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a108s0)

theorem part14a108s1 : Part 14 108 [true] :=
  @free_part 108 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a108s1)

theorem part14a108s : Part 14 108 [] :=
  @combine 14 108 [] (by decide) part14a108s0 part14a108s1

theorem row14a108n1 : Block 14 108 1 :=
  by
    intro i hl hu
    rw [show i=108 by omega]
    exact finish part14a108s

theorem part14a109s0 : Part 14 109 [false] :=
  @free_part 109 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a109s0)

theorem part14a109s1 : Part 14 109 [true] :=
  @free_part 109 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a109s1)

theorem part14a109s : Part 14 109 [] :=
  @combine 14 109 [] (by decide) part14a109s0 part14a109s1

theorem row14a109n1 : Block 14 109 1 :=
  by
    intro i hl hu
    rw [show i=109 by omega]
    exact finish part14a109s

theorem part14a110s0 : Part 14 110 [false] :=
  @free_part 110 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a110s0)

theorem part14a110s1 : Part 14 110 [true] :=
  @free_part 110 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a110s1)

theorem part14a110s : Part 14 110 [] :=
  @combine 14 110 [] (by decide) part14a110s0 part14a110s1

theorem row14a110n1 : Block 14 110 1 :=
  by
    intro i hl hu
    rw [show i=110 by omega]
    exact finish part14a110s

theorem row14a109n2 : Block 14 109 2 :=
  @merge 14 109 1 1 row14a109n1 row14a110n1

theorem row14a108n3 : Block 14 108 3 :=
  @merge 14 108 1 2 row14a108n1 row14a109n2

theorem row14a106n5 : Block 14 106 5 :=
  @merge 14 106 2 3 row14a106n2 row14a108n3

theorem part14a111s0 : Part 14 111 [false] :=
  @free_part 111 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a111s0)

theorem part14a111s1 : Part 14 111 [true] :=
  @free_part 111 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a111s1)

theorem part14a111s : Part 14 111 [] :=
  @combine 14 111 [] (by decide) part14a111s0 part14a111s1

theorem row14a111n1 : Block 14 111 1 :=
  by
    intro i hl hu
    rw [show i=111 by omega]
    exact finish part14a111s

theorem part14a112s0 : Part 14 112 [false] :=
  @free_part 112 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a112s0)

theorem part14a112s1 : Part 14 112 [true] :=
  @free_part 112 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a112s1)

theorem part14a112s : Part 14 112 [] :=
  @combine 14 112 [] (by decide) part14a112s0 part14a112s1

theorem row14a112n1 : Block 14 112 1 :=
  by
    intro i hl hu
    rw [show i=112 by omega]
    exact finish part14a112s

theorem row14a111n2 : Block 14 111 2 :=
  @merge 14 111 1 1 row14a111n1 row14a112n1

theorem part14a113s0 : Part 14 113 [false] :=
  @free_part 113 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a113s0)

theorem part14a113s1 : Part 14 113 [true] :=
  @free_part 113 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a113s1)

theorem part14a113s : Part 14 113 [] :=
  @combine 14 113 [] (by decide) part14a113s0 part14a113s1

theorem row14a113n1 : Block 14 113 1 :=
  by
    intro i hl hu
    rw [show i=113 by omega]
    exact finish part14a113s

theorem part14a114s0 : Part 14 114 [false] :=
  @free_part 114 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a114s0)

theorem part14a114s1 : Part 14 114 [true] :=
  @free_part 114 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a114s1)

theorem part14a114s : Part 14 114 [] :=
  @combine 14 114 [] (by decide) part14a114s0 part14a114s1

theorem row14a114n1 : Block 14 114 1 :=
  by
    intro i hl hu
    rw [show i=114 by omega]
    exact finish part14a114s

theorem part14a115s0 : Part 14 115 [false] :=
  @free_part 115 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a115s0)

theorem part14a115s1 : Part 14 115 [true] :=
  @free_part 115 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a115s1)

theorem part14a115s : Part 14 115 [] :=
  @combine 14 115 [] (by decide) part14a115s0 part14a115s1

theorem row14a115n1 : Block 14 115 1 :=
  by
    intro i hl hu
    rw [show i=115 by omega]
    exact finish part14a115s

theorem row14a114n2 : Block 14 114 2 :=
  @merge 14 114 1 1 row14a114n1 row14a115n1

theorem row14a113n3 : Block 14 113 3 :=
  @merge 14 113 1 2 row14a113n1 row14a114n2

theorem row14a111n5 : Block 14 111 5 :=
  @merge 14 111 2 3 row14a111n2 row14a113n3

theorem row14a106n10 : Block 14 106 10 :=
  @merge 14 106 5 5 row14a106n5 row14a111n5

theorem part14a116s0 : Part 14 116 [false] :=
  @free_part 116 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a116s0)

theorem part14a116s1 : Part 14 116 [true] :=
  @free_part 116 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a116s1)

theorem part14a116s : Part 14 116 [] :=
  @combine 14 116 [] (by decide) part14a116s0 part14a116s1

theorem row14a116n1 : Block 14 116 1 :=
  by
    intro i hl hu
    rw [show i=116 by omega]
    exact finish part14a116s

theorem part14a117s0 : Part 14 117 [false] :=
  @free_part 117 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a117s0)

theorem part14a117s1 : Part 14 117 [true] :=
  @free_part 117 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a117s1)

theorem part14a117s : Part 14 117 [] :=
  @combine 14 117 [] (by decide) part14a117s0 part14a117s1

theorem row14a117n1 : Block 14 117 1 :=
  by
    intro i hl hu
    rw [show i=117 by omega]
    exact finish part14a117s

theorem row14a116n2 : Block 14 116 2 :=
  @merge 14 116 1 1 row14a116n1 row14a117n1

theorem part14a118s0 : Part 14 118 [false] :=
  @free_part 118 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a118s0)

theorem part14a118s1 : Part 14 118 [true] :=
  @free_part 118 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a118s1)

theorem part14a118s : Part 14 118 [] :=
  @combine 14 118 [] (by decide) part14a118s0 part14a118s1

theorem row14a118n1 : Block 14 118 1 :=
  by
    intro i hl hu
    rw [show i=118 by omega]
    exact finish part14a118s

theorem part14a119s0 : Part 14 119 [false] :=
  @free_part 119 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a119s0)

theorem part14a119s1 : Part 14 119 [true] :=
  @free_part 119 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a119s1)

theorem part14a119s : Part 14 119 [] :=
  @combine 14 119 [] (by decide) part14a119s0 part14a119s1

theorem row14a119n1 : Block 14 119 1 :=
  by
    intro i hl hu
    rw [show i=119 by omega]
    exact finish part14a119s

theorem part14a120s0 : Part 14 120 [false] :=
  @free_part 120 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a120s0)

theorem part14a120s1 : Part 14 120 [true] :=
  @free_part 120 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a120s1)

theorem part14a120s : Part 14 120 [] :=
  @combine 14 120 [] (by decide) part14a120s0 part14a120s1

theorem row14a120n1 : Block 14 120 1 :=
  by
    intro i hl hu
    rw [show i=120 by omega]
    exact finish part14a120s

theorem row14a119n2 : Block 14 119 2 :=
  @merge 14 119 1 1 row14a119n1 row14a120n1

theorem row14a118n3 : Block 14 118 3 :=
  @merge 14 118 1 2 row14a118n1 row14a119n2

theorem row14a116n5 : Block 14 116 5 :=
  @merge 14 116 2 3 row14a116n2 row14a118n3

theorem part14a121s0 : Part 14 121 [false] :=
  @free_part 121 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a121s0)

theorem part14a121s1 : Part 14 121 [true] :=
  @free_part 121 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a121s1)

theorem part14a121s : Part 14 121 [] :=
  @combine 14 121 [] (by decide) part14a121s0 part14a121s1

theorem row14a121n1 : Block 14 121 1 :=
  by
    intro i hl hu
    rw [show i=121 by omega]
    exact finish part14a121s

theorem part14a122s0 : Part 14 122 [false] :=
  @free_part 122 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a122s0)

theorem part14a122s1 : Part 14 122 [true] :=
  @free_part 122 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a122s1)

theorem part14a122s : Part 14 122 [] :=
  @combine 14 122 [] (by decide) part14a122s0 part14a122s1

theorem row14a122n1 : Block 14 122 1 :=
  by
    intro i hl hu
    rw [show i=122 by omega]
    exact finish part14a122s

theorem row14a121n2 : Block 14 121 2 :=
  @merge 14 121 1 1 row14a121n1 row14a122n1

theorem part14a123s0 : Part 14 123 [false] :=
  @free_part 123 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a123s0)

theorem part14a123s1 : Part 14 123 [true] :=
  @free_part 123 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a123s1)

theorem part14a123s : Part 14 123 [] :=
  @combine 14 123 [] (by decide) part14a123s0 part14a123s1

theorem row14a123n1 : Block 14 123 1 :=
  by
    intro i hl hu
    rw [show i=123 by omega]
    exact finish part14a123s

theorem part14a124s0 : Part 14 124 [false] :=
  @free_part 124 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a124s0)

theorem part14a124s1 : Part 14 124 [true] :=
  @free_part 124 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a124s1)

theorem part14a124s : Part 14 124 [] :=
  @combine 14 124 [] (by decide) part14a124s0 part14a124s1

theorem row14a124n1 : Block 14 124 1 :=
  by
    intro i hl hu
    rw [show i=124 by omega]
    exact finish part14a124s

theorem part14a125s0 : Part 14 125 [false] :=
  @free_part 125 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a125s0)

theorem part14a125s1 : Part 14 125 [true] :=
  @free_part 125 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a125s1)

theorem part14a125s : Part 14 125 [] :=
  @combine 14 125 [] (by decide) part14a125s0 part14a125s1

theorem row14a125n1 : Block 14 125 1 :=
  by
    intro i hl hu
    rw [show i=125 by omega]
    exact finish part14a125s

theorem row14a124n2 : Block 14 124 2 :=
  @merge 14 124 1 1 row14a124n1 row14a125n1

theorem row14a123n3 : Block 14 123 3 :=
  @merge 14 123 1 2 row14a123n1 row14a124n2

theorem row14a121n5 : Block 14 121 5 :=
  @merge 14 121 2 3 row14a121n2 row14a123n3

theorem row14a116n10 : Block 14 116 10 :=
  @merge 14 116 5 5 row14a116n5 row14a121n5

theorem row14a106n20 : Block 14 106 20 :=
  @merge 14 106 10 10 row14a106n10 row14a116n10

theorem row14a86n40 : Block 14 86 40 :=
  @merge 14 86 20 20 row14a86n20 row14a106n20

theorem part14a126s0 : Part 14 126 [false] :=
  @free_part 126 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a126s0)

theorem part14a126s1 : Part 14 126 [true] :=
  @free_part 126 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a126s1)

theorem part14a126s : Part 14 126 [] :=
  @combine 14 126 [] (by decide) part14a126s0 part14a126s1

theorem row14a126n1 : Block 14 126 1 :=
  by
    intro i hl hu
    rw [show i=126 by omega]
    exact finish part14a126s

theorem part14a127s0 : Part 14 127 [false] :=
  @free_part 127 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a127s0)

theorem part14a127s1 : Part 14 127 [true] :=
  @free_part 127 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a127s1)

theorem part14a127s : Part 14 127 [] :=
  @combine 14 127 [] (by decide) part14a127s0 part14a127s1

theorem row14a127n1 : Block 14 127 1 :=
  by
    intro i hl hu
    rw [show i=127 by omega]
    exact finish part14a127s

theorem row14a126n2 : Block 14 126 2 :=
  @merge 14 126 1 1 row14a126n1 row14a127n1

theorem part14a128s0 : Part 14 128 [false] :=
  @free_part 128 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a128s0)

theorem part14a128s1 : Part 14 128 [true] :=
  @free_part 128 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a128s1)

theorem part14a128s : Part 14 128 [] :=
  @combine 14 128 [] (by decide) part14a128s0 part14a128s1

theorem row14a128n1 : Block 14 128 1 :=
  by
    intro i hl hu
    rw [show i=128 by omega]
    exact finish part14a128s

theorem part14a129s0 : Part 14 129 [false] :=
  @free_part 129 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a129s0)

theorem part14a129s1 : Part 14 129 [true] :=
  @free_part 129 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a129s1)

theorem part14a129s : Part 14 129 [] :=
  @combine 14 129 [] (by decide) part14a129s0 part14a129s1

theorem row14a129n1 : Block 14 129 1 :=
  by
    intro i hl hu
    rw [show i=129 by omega]
    exact finish part14a129s

theorem part14a130s0 : Part 14 130 [false] :=
  @free_part 130 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a130s0)

theorem part14a130s1 : Part 14 130 [true] :=
  @free_part 130 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a130s1)

theorem part14a130s : Part 14 130 [] :=
  @combine 14 130 [] (by decide) part14a130s0 part14a130s1

theorem row14a130n1 : Block 14 130 1 :=
  by
    intro i hl hu
    rw [show i=130 by omega]
    exact finish part14a130s

theorem row14a129n2 : Block 14 129 2 :=
  @merge 14 129 1 1 row14a129n1 row14a130n1

theorem row14a128n3 : Block 14 128 3 :=
  @merge 14 128 1 2 row14a128n1 row14a129n2

theorem row14a126n5 : Block 14 126 5 :=
  @merge 14 126 2 3 row14a126n2 row14a128n3

theorem part14a131s0 : Part 14 131 [false] :=
  @free_part 131 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a131s0)

theorem part14a131s1 : Part 14 131 [true] :=
  @free_part 131 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a131s1)

theorem part14a131s : Part 14 131 [] :=
  @combine 14 131 [] (by decide) part14a131s0 part14a131s1

theorem row14a131n1 : Block 14 131 1 :=
  by
    intro i hl hu
    rw [show i=131 by omega]
    exact finish part14a131s

theorem part14a132s0 : Part 14 132 [false] :=
  @free_part 132 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a132s0)

theorem part14a132s1 : Part 14 132 [true] :=
  @free_part 132 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a132s1)

theorem part14a132s : Part 14 132 [] :=
  @combine 14 132 [] (by decide) part14a132s0 part14a132s1

theorem row14a132n1 : Block 14 132 1 :=
  by
    intro i hl hu
    rw [show i=132 by omega]
    exact finish part14a132s

theorem row14a131n2 : Block 14 131 2 :=
  @merge 14 131 1 1 row14a131n1 row14a132n1

theorem part14a133s0 : Part 14 133 [false] :=
  @free_part 133 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a133s0)

theorem part14a133s1 : Part 14 133 [true] :=
  @free_part 133 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a133s1)

theorem part14a133s : Part 14 133 [] :=
  @combine 14 133 [] (by decide) part14a133s0 part14a133s1

theorem row14a133n1 : Block 14 133 1 :=
  by
    intro i hl hu
    rw [show i=133 by omega]
    exact finish part14a133s

theorem part14a134s0 : Part 14 134 [false] :=
  @free_part 134 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a134s0)

theorem part14a134s1 : Part 14 134 [true] :=
  @free_part 134 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a134s1)

theorem part14a134s : Part 14 134 [] :=
  @combine 14 134 [] (by decide) part14a134s0 part14a134s1

theorem row14a134n1 : Block 14 134 1 :=
  by
    intro i hl hu
    rw [show i=134 by omega]
    exact finish part14a134s

theorem part14a135s0 : Part 14 135 [false] :=
  @free_part 135 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a135s0)

theorem part14a135s1 : Part 14 135 [true] :=
  @free_part 135 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a135s1)

theorem part14a135s : Part 14 135 [] :=
  @combine 14 135 [] (by decide) part14a135s0 part14a135s1

theorem row14a135n1 : Block 14 135 1 :=
  by
    intro i hl hu
    rw [show i=135 by omega]
    exact finish part14a135s

theorem row14a134n2 : Block 14 134 2 :=
  @merge 14 134 1 1 row14a134n1 row14a135n1

theorem row14a133n3 : Block 14 133 3 :=
  @merge 14 133 1 2 row14a133n1 row14a134n2

theorem row14a131n5 : Block 14 131 5 :=
  @merge 14 131 2 3 row14a131n2 row14a133n3

theorem row14a126n10 : Block 14 126 10 :=
  @merge 14 126 5 5 row14a126n5 row14a131n5

theorem part14a136s0 : Part 14 136 [false] :=
  @free_part 136 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a136s0)

theorem part14a136s1 : Part 14 136 [true] :=
  @free_part 136 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a136s1)

theorem part14a136s : Part 14 136 [] :=
  @combine 14 136 [] (by decide) part14a136s0 part14a136s1

theorem row14a136n1 : Block 14 136 1 :=
  by
    intro i hl hu
    rw [show i=136 by omega]
    exact finish part14a136s

theorem part14a137s0 : Part 14 137 [false] :=
  @free_part 137 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a137s0)

theorem part14a137s1 : Part 14 137 [true] :=
  @free_part 137 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a137s1)

theorem part14a137s : Part 14 137 [] :=
  @combine 14 137 [] (by decide) part14a137s0 part14a137s1

theorem row14a137n1 : Block 14 137 1 :=
  by
    intro i hl hu
    rw [show i=137 by omega]
    exact finish part14a137s

theorem row14a136n2 : Block 14 136 2 :=
  @merge 14 136 1 1 row14a136n1 row14a137n1

theorem part14a138s0 : Part 14 138 [false] :=
  @free_part 138 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a138s0)

theorem part14a138s1 : Part 14 138 [true] :=
  @free_part 138 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a138s1)

theorem part14a138s : Part 14 138 [] :=
  @combine 14 138 [] (by decide) part14a138s0 part14a138s1

theorem row14a138n1 : Block 14 138 1 :=
  by
    intro i hl hu
    rw [show i=138 by omega]
    exact finish part14a138s

theorem part14a139s0 : Part 14 139 [false] :=
  @free_part 139 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a139s0)

theorem part14a139s1 : Part 14 139 [true] :=
  @free_part 139 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a139s1)

theorem part14a139s : Part 14 139 [] :=
  @combine 14 139 [] (by decide) part14a139s0 part14a139s1

theorem row14a139n1 : Block 14 139 1 :=
  by
    intro i hl hu
    rw [show i=139 by omega]
    exact finish part14a139s

theorem part14a140s0 : Part 14 140 [false] :=
  @free_part 140 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a140s0)

theorem part14a140s1 : Part 14 140 [true] :=
  @free_part 140 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a140s1)

theorem part14a140s : Part 14 140 [] :=
  @combine 14 140 [] (by decide) part14a140s0 part14a140s1

theorem row14a140n1 : Block 14 140 1 :=
  by
    intro i hl hu
    rw [show i=140 by omega]
    exact finish part14a140s

theorem row14a139n2 : Block 14 139 2 :=
  @merge 14 139 1 1 row14a139n1 row14a140n1

theorem row14a138n3 : Block 14 138 3 :=
  @merge 14 138 1 2 row14a138n1 row14a139n2

theorem row14a136n5 : Block 14 136 5 :=
  @merge 14 136 2 3 row14a136n2 row14a138n3

theorem part14a141s0 : Part 14 141 [false] :=
  @free_part 141 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a141s0)

theorem part14a141s1 : Part 14 141 [true] :=
  @free_part 141 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a141s1)

theorem part14a141s : Part 14 141 [] :=
  @combine 14 141 [] (by decide) part14a141s0 part14a141s1

theorem row14a141n1 : Block 14 141 1 :=
  by
    intro i hl hu
    rw [show i=141 by omega]
    exact finish part14a141s

theorem part14a142s0 : Part 14 142 [false] :=
  @free_part 142 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a142s0)

theorem part14a142s1 : Part 14 142 [true] :=
  @free_part 142 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a142s1)

theorem part14a142s : Part 14 142 [] :=
  @combine 14 142 [] (by decide) part14a142s0 part14a142s1

theorem row14a142n1 : Block 14 142 1 :=
  by
    intro i hl hu
    rw [show i=142 by omega]
    exact finish part14a142s

theorem row14a141n2 : Block 14 141 2 :=
  @merge 14 141 1 1 row14a141n1 row14a142n1

theorem part14a143s0 : Part 14 143 [false] :=
  @free_part 143 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a143s0)

theorem part14a143s1 : Part 14 143 [true] :=
  @free_part 143 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a143s1)

theorem part14a143s : Part 14 143 [] :=
  @combine 14 143 [] (by decide) part14a143s0 part14a143s1

theorem row14a143n1 : Block 14 143 1 :=
  by
    intro i hl hu
    rw [show i=143 by omega]
    exact finish part14a143s

theorem part14a144s0 : Part 14 144 [false] :=
  @free_part 144 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a144s0)

theorem part14a144s1 : Part 14 144 [true] :=
  @free_part 144 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a144s1)

theorem part14a144s : Part 14 144 [] :=
  @combine 14 144 [] (by decide) part14a144s0 part14a144s1

theorem row14a144n1 : Block 14 144 1 :=
  by
    intro i hl hu
    rw [show i=144 by omega]
    exact finish part14a144s

theorem part14a145s0 : Part 14 145 [false] :=
  @free_part 145 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a145s0)

theorem part14a145s1 : Part 14 145 [true] :=
  @free_part 145 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a145s1)

theorem part14a145s : Part 14 145 [] :=
  @combine 14 145 [] (by decide) part14a145s0 part14a145s1

theorem row14a145n1 : Block 14 145 1 :=
  by
    intro i hl hu
    rw [show i=145 by omega]
    exact finish part14a145s

theorem row14a144n2 : Block 14 144 2 :=
  @merge 14 144 1 1 row14a144n1 row14a145n1

theorem row14a143n3 : Block 14 143 3 :=
  @merge 14 143 1 2 row14a143n1 row14a144n2

theorem row14a141n5 : Block 14 141 5 :=
  @merge 14 141 2 3 row14a141n2 row14a143n3

theorem row14a136n10 : Block 14 136 10 :=
  @merge 14 136 5 5 row14a136n5 row14a141n5

theorem row14a126n20 : Block 14 126 20 :=
  @merge 14 126 10 10 row14a126n10 row14a136n10

theorem part14a146s0 : Part 14 146 [false] :=
  @free_part 146 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a146s0)

theorem part14a146s1 : Part 14 146 [true] :=
  @free_part 146 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a146s1)

theorem part14a146s : Part 14 146 [] :=
  @combine 14 146 [] (by decide) part14a146s0 part14a146s1

theorem row14a146n1 : Block 14 146 1 :=
  by
    intro i hl hu
    rw [show i=146 by omega]
    exact finish part14a146s

theorem part14a147s0 : Part 14 147 [false] :=
  @free_part 147 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a147s0)

theorem part14a147s1 : Part 14 147 [true] :=
  @free_part 147 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a147s1)

theorem part14a147s : Part 14 147 [] :=
  @combine 14 147 [] (by decide) part14a147s0 part14a147s1

theorem row14a147n1 : Block 14 147 1 :=
  by
    intro i hl hu
    rw [show i=147 by omega]
    exact finish part14a147s

theorem row14a146n2 : Block 14 146 2 :=
  @merge 14 146 1 1 row14a146n1 row14a147n1

theorem part14a148s0 : Part 14 148 [false] :=
  @free_part 148 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a148s0)

theorem part14a148s1 : Part 14 148 [true] :=
  @free_part 148 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a148s1)

theorem part14a148s : Part 14 148 [] :=
  @combine 14 148 [] (by decide) part14a148s0 part14a148s1

theorem row14a148n1 : Block 14 148 1 :=
  by
    intro i hl hu
    rw [show i=148 by omega]
    exact finish part14a148s

theorem part14a149s0 : Part 14 149 [false] :=
  @free_part 149 12 [false] (by decide) (by decide) (Light.liftFree Light.cpart14a149s0)

theorem part14a149s1 : Part 14 149 [true] :=
  @free_part 149 12 [true] (by decide) (by decide) (Light.liftFree Light.cpart14a149s1)

theorem part14a149s : Part 14 149 [] :=
  @combine 14 149 [] (by decide) part14a149s0 part14a149s1

theorem row14a149n1 : Block 14 149 1 :=
  by
    intro i hl hu
    rw [show i=149 by omega]
    exact finish part14a149s

theorem part14a150s00 : Part 14 150 [false,false] :=
  @free_part 150 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a150s00)

theorem part14a150s10 : Part 14 150 [true,false] :=
  @free_part 150 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a150s10)

theorem part14a150s0 : Part 14 150 [false] :=
  @combine 14 150 [false] (by decide) part14a150s00 part14a150s10

theorem part14a150s01 : Part 14 150 [false,true] :=
  @free_part 150 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a150s01)

theorem part14a150s11 : Part 14 150 [true,true] :=
  @free_part 150 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a150s11)

theorem part14a150s1 : Part 14 150 [true] :=
  @combine 14 150 [true] (by decide) part14a150s01 part14a150s11

theorem part14a150s : Part 14 150 [] :=
  @combine 14 150 [] (by decide) part14a150s0 part14a150s1

theorem row14a150n1 : Block 14 150 1 :=
  by
    intro i hl hu
    rw [show i=150 by omega]
    exact finish part14a150s

theorem row14a149n2 : Block 14 149 2 :=
  @merge 14 149 1 1 row14a149n1 row14a150n1

theorem row14a148n3 : Block 14 148 3 :=
  @merge 14 148 1 2 row14a148n1 row14a149n2

theorem row14a146n5 : Block 14 146 5 :=
  @merge 14 146 2 3 row14a146n2 row14a148n3

theorem part14a151s00 : Part 14 151 [false,false] :=
  @free_part 151 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a151s00)

theorem part14a151s10 : Part 14 151 [true,false] :=
  @free_part 151 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a151s10)

theorem part14a151s0 : Part 14 151 [false] :=
  @combine 14 151 [false] (by decide) part14a151s00 part14a151s10

theorem part14a151s01 : Part 14 151 [false,true] :=
  @free_part 151 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a151s01)

theorem part14a151s11 : Part 14 151 [true,true] :=
  @free_part 151 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a151s11)

theorem part14a151s1 : Part 14 151 [true] :=
  @combine 14 151 [true] (by decide) part14a151s01 part14a151s11

theorem part14a151s : Part 14 151 [] :=
  @combine 14 151 [] (by decide) part14a151s0 part14a151s1

theorem row14a151n1 : Block 14 151 1 :=
  by
    intro i hl hu
    rw [show i=151 by omega]
    exact finish part14a151s

theorem part14a152s00 : Part 14 152 [false,false] :=
  @free_part 152 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a152s00)

theorem part14a152s10 : Part 14 152 [true,false] :=
  @free_part 152 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a152s10)

theorem part14a152s0 : Part 14 152 [false] :=
  @combine 14 152 [false] (by decide) part14a152s00 part14a152s10

theorem part14a152s01 : Part 14 152 [false,true] :=
  @free_part 152 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a152s01)

theorem part14a152s11 : Part 14 152 [true,true] :=
  @free_part 152 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a152s11)

theorem part14a152s1 : Part 14 152 [true] :=
  @combine 14 152 [true] (by decide) part14a152s01 part14a152s11

theorem part14a152s : Part 14 152 [] :=
  @combine 14 152 [] (by decide) part14a152s0 part14a152s1

theorem row14a152n1 : Block 14 152 1 :=
  by
    intro i hl hu
    rw [show i=152 by omega]
    exact finish part14a152s

theorem row14a151n2 : Block 14 151 2 :=
  @merge 14 151 1 1 row14a151n1 row14a152n1

theorem part14a153s00 : Part 14 153 [false,false] :=
  @free_part 153 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a153s00)

theorem part14a153s10 : Part 14 153 [true,false] :=
  @free_part 153 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a153s10)

theorem part14a153s0 : Part 14 153 [false] :=
  @combine 14 153 [false] (by decide) part14a153s00 part14a153s10

theorem part14a153s01 : Part 14 153 [false,true] :=
  @free_part 153 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a153s01)

theorem part14a153s11 : Part 14 153 [true,true] :=
  @free_part 153 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a153s11)

theorem part14a153s1 : Part 14 153 [true] :=
  @combine 14 153 [true] (by decide) part14a153s01 part14a153s11

theorem part14a153s : Part 14 153 [] :=
  @combine 14 153 [] (by decide) part14a153s0 part14a153s1

theorem row14a153n1 : Block 14 153 1 :=
  by
    intro i hl hu
    rw [show i=153 by omega]
    exact finish part14a153s

theorem part14a154s00 : Part 14 154 [false,false] :=
  @free_part 154 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a154s00)

theorem part14a154s10 : Part 14 154 [true,false] :=
  @free_part 154 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a154s10)

theorem part14a154s0 : Part 14 154 [false] :=
  @combine 14 154 [false] (by decide) part14a154s00 part14a154s10

theorem part14a154s01 : Part 14 154 [false,true] :=
  @free_part 154 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a154s01)

theorem part14a154s11 : Part 14 154 [true,true] :=
  @free_part 154 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a154s11)

theorem part14a154s1 : Part 14 154 [true] :=
  @combine 14 154 [true] (by decide) part14a154s01 part14a154s11

theorem part14a154s : Part 14 154 [] :=
  @combine 14 154 [] (by decide) part14a154s0 part14a154s1

theorem row14a154n1 : Block 14 154 1 :=
  by
    intro i hl hu
    rw [show i=154 by omega]
    exact finish part14a154s

theorem part14a155s00 : Part 14 155 [false,false] :=
  @free_part 155 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a155s00)

theorem part14a155s10 : Part 14 155 [true,false] :=
  @free_part 155 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a155s10)

theorem part14a155s0 : Part 14 155 [false] :=
  @combine 14 155 [false] (by decide) part14a155s00 part14a155s10

theorem part14a155s01 : Part 14 155 [false,true] :=
  @free_part 155 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a155s01)

theorem part14a155s11 : Part 14 155 [true,true] :=
  @free_part 155 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a155s11)

theorem part14a155s1 : Part 14 155 [true] :=
  @combine 14 155 [true] (by decide) part14a155s01 part14a155s11

theorem part14a155s : Part 14 155 [] :=
  @combine 14 155 [] (by decide) part14a155s0 part14a155s1

theorem row14a155n1 : Block 14 155 1 :=
  by
    intro i hl hu
    rw [show i=155 by omega]
    exact finish part14a155s

theorem row14a154n2 : Block 14 154 2 :=
  @merge 14 154 1 1 row14a154n1 row14a155n1

theorem row14a153n3 : Block 14 153 3 :=
  @merge 14 153 1 2 row14a153n1 row14a154n2

theorem row14a151n5 : Block 14 151 5 :=
  @merge 14 151 2 3 row14a151n2 row14a153n3

theorem row14a146n10 : Block 14 146 10 :=
  @merge 14 146 5 5 row14a146n5 row14a151n5

theorem part14a156s00 : Part 14 156 [false,false] :=
  @free_part 156 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a156s00)

theorem part14a156s10 : Part 14 156 [true,false] :=
  @free_part 156 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a156s10)

theorem part14a156s0 : Part 14 156 [false] :=
  @combine 14 156 [false] (by decide) part14a156s00 part14a156s10

theorem part14a156s01 : Part 14 156 [false,true] :=
  @free_part 156 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a156s01)

theorem part14a156s11 : Part 14 156 [true,true] :=
  @free_part 156 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a156s11)

theorem part14a156s1 : Part 14 156 [true] :=
  @combine 14 156 [true] (by decide) part14a156s01 part14a156s11

theorem part14a156s : Part 14 156 [] :=
  @combine 14 156 [] (by decide) part14a156s0 part14a156s1

theorem row14a156n1 : Block 14 156 1 :=
  by
    intro i hl hu
    rw [show i=156 by omega]
    exact finish part14a156s

theorem part14a157s00 : Part 14 157 [false,false] :=
  @free_part 157 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a157s00)

theorem part14a157s10 : Part 14 157 [true,false] :=
  @free_part 157 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a157s10)

theorem part14a157s0 : Part 14 157 [false] :=
  @combine 14 157 [false] (by decide) part14a157s00 part14a157s10

theorem part14a157s01 : Part 14 157 [false,true] :=
  @free_part 157 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a157s01)

theorem part14a157s11 : Part 14 157 [true,true] :=
  @free_part 157 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a157s11)

theorem part14a157s1 : Part 14 157 [true] :=
  @combine 14 157 [true] (by decide) part14a157s01 part14a157s11

theorem part14a157s : Part 14 157 [] :=
  @combine 14 157 [] (by decide) part14a157s0 part14a157s1

theorem row14a157n1 : Block 14 157 1 :=
  by
    intro i hl hu
    rw [show i=157 by omega]
    exact finish part14a157s

theorem row14a156n2 : Block 14 156 2 :=
  @merge 14 156 1 1 row14a156n1 row14a157n1

theorem part14a158s00 : Part 14 158 [false,false] :=
  @free_part 158 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a158s00)

theorem part14a158s10 : Part 14 158 [true,false] :=
  @free_part 158 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a158s10)

theorem part14a158s0 : Part 14 158 [false] :=
  @combine 14 158 [false] (by decide) part14a158s00 part14a158s10

theorem part14a158s01 : Part 14 158 [false,true] :=
  @free_part 158 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a158s01)

theorem part14a158s11 : Part 14 158 [true,true] :=
  @free_part 158 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a158s11)

theorem part14a158s1 : Part 14 158 [true] :=
  @combine 14 158 [true] (by decide) part14a158s01 part14a158s11

theorem part14a158s : Part 14 158 [] :=
  @combine 14 158 [] (by decide) part14a158s0 part14a158s1

theorem row14a158n1 : Block 14 158 1 :=
  by
    intro i hl hu
    rw [show i=158 by omega]
    exact finish part14a158s

theorem part14a159s00 : Part 14 159 [false,false] :=
  @free_part 159 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a159s00)

theorem part14a159s10 : Part 14 159 [true,false] :=
  @free_part 159 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a159s10)

theorem part14a159s0 : Part 14 159 [false] :=
  @combine 14 159 [false] (by decide) part14a159s00 part14a159s10

theorem part14a159s01 : Part 14 159 [false,true] :=
  @free_part 159 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a159s01)

theorem part14a159s11 : Part 14 159 [true,true] :=
  @free_part 159 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a159s11)

theorem part14a159s1 : Part 14 159 [true] :=
  @combine 14 159 [true] (by decide) part14a159s01 part14a159s11

theorem part14a159s : Part 14 159 [] :=
  @combine 14 159 [] (by decide) part14a159s0 part14a159s1

theorem row14a159n1 : Block 14 159 1 :=
  by
    intro i hl hu
    rw [show i=159 by omega]
    exact finish part14a159s

theorem part14a160s00 : Part 14 160 [false,false] :=
  @free_part 160 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a160s00)

theorem part14a160s10 : Part 14 160 [true,false] :=
  @free_part 160 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a160s10)

theorem part14a160s0 : Part 14 160 [false] :=
  @combine 14 160 [false] (by decide) part14a160s00 part14a160s10

theorem part14a160s01 : Part 14 160 [false,true] :=
  @free_part 160 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a160s01)

theorem part14a160s11 : Part 14 160 [true,true] :=
  @free_part 160 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a160s11)

theorem part14a160s1 : Part 14 160 [true] :=
  @combine 14 160 [true] (by decide) part14a160s01 part14a160s11

theorem part14a160s : Part 14 160 [] :=
  @combine 14 160 [] (by decide) part14a160s0 part14a160s1

theorem row14a160n1 : Block 14 160 1 :=
  by
    intro i hl hu
    rw [show i=160 by omega]
    exact finish part14a160s

theorem row14a159n2 : Block 14 159 2 :=
  @merge 14 159 1 1 row14a159n1 row14a160n1

theorem row14a158n3 : Block 14 158 3 :=
  @merge 14 158 1 2 row14a158n1 row14a159n2

theorem row14a156n5 : Block 14 156 5 :=
  @merge 14 156 2 3 row14a156n2 row14a158n3

theorem part14a161s00 : Part 14 161 [false,false] :=
  @free_part 161 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a161s00)

theorem part14a161s10 : Part 14 161 [true,false] :=
  @free_part 161 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a161s10)

theorem part14a161s0 : Part 14 161 [false] :=
  @combine 14 161 [false] (by decide) part14a161s00 part14a161s10

theorem part14a161s01 : Part 14 161 [false,true] :=
  @free_part 161 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a161s01)

theorem part14a161s11 : Part 14 161 [true,true] :=
  @free_part 161 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a161s11)

theorem part14a161s1 : Part 14 161 [true] :=
  @combine 14 161 [true] (by decide) part14a161s01 part14a161s11

theorem part14a161s : Part 14 161 [] :=
  @combine 14 161 [] (by decide) part14a161s0 part14a161s1

theorem row14a161n1 : Block 14 161 1 :=
  by
    intro i hl hu
    rw [show i=161 by omega]
    exact finish part14a161s

theorem part14a162s00 : Part 14 162 [false,false] :=
  @free_part 162 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a162s00)

theorem part14a162s10 : Part 14 162 [true,false] :=
  @free_part 162 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a162s10)

theorem part14a162s0 : Part 14 162 [false] :=
  @combine 14 162 [false] (by decide) part14a162s00 part14a162s10

theorem part14a162s01 : Part 14 162 [false,true] :=
  @free_part 162 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a162s01)

theorem part14a162s11 : Part 14 162 [true,true] :=
  @free_part 162 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a162s11)

theorem part14a162s1 : Part 14 162 [true] :=
  @combine 14 162 [true] (by decide) part14a162s01 part14a162s11

theorem part14a162s : Part 14 162 [] :=
  @combine 14 162 [] (by decide) part14a162s0 part14a162s1

theorem row14a162n1 : Block 14 162 1 :=
  by
    intro i hl hu
    rw [show i=162 by omega]
    exact finish part14a162s

theorem row14a161n2 : Block 14 161 2 :=
  @merge 14 161 1 1 row14a161n1 row14a162n1

theorem part14a163s00 : Part 14 163 [false,false] :=
  @free_part 163 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a163s00)

theorem part14a163s10 : Part 14 163 [true,false] :=
  @free_part 163 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a163s10)

theorem part14a163s0 : Part 14 163 [false] :=
  @combine 14 163 [false] (by decide) part14a163s00 part14a163s10

theorem part14a163s01 : Part 14 163 [false,true] :=
  @free_part 163 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a163s01)

theorem part14a163s11 : Part 14 163 [true,true] :=
  @free_part 163 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a163s11)

theorem part14a163s1 : Part 14 163 [true] :=
  @combine 14 163 [true] (by decide) part14a163s01 part14a163s11

theorem part14a163s : Part 14 163 [] :=
  @combine 14 163 [] (by decide) part14a163s0 part14a163s1

theorem row14a163n1 : Block 14 163 1 :=
  by
    intro i hl hu
    rw [show i=163 by omega]
    exact finish part14a163s

theorem part14a164s00 : Part 14 164 [false,false] :=
  @free_part 164 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a164s00)

theorem part14a164s10 : Part 14 164 [true,false] :=
  @free_part 164 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a164s10)

theorem part14a164s0 : Part 14 164 [false] :=
  @combine 14 164 [false] (by decide) part14a164s00 part14a164s10

theorem part14a164s01 : Part 14 164 [false,true] :=
  @free_part 164 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a164s01)

theorem part14a164s11 : Part 14 164 [true,true] :=
  @free_part 164 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a164s11)

theorem part14a164s1 : Part 14 164 [true] :=
  @combine 14 164 [true] (by decide) part14a164s01 part14a164s11

theorem part14a164s : Part 14 164 [] :=
  @combine 14 164 [] (by decide) part14a164s0 part14a164s1

theorem row14a164n1 : Block 14 164 1 :=
  by
    intro i hl hu
    rw [show i=164 by omega]
    exact finish part14a164s

theorem part14a165s00 : Part 14 165 [false,false] :=
  @free_part 165 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a165s00)

theorem part14a165s10 : Part 14 165 [true,false] :=
  @free_part 165 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a165s10)

theorem part14a165s0 : Part 14 165 [false] :=
  @combine 14 165 [false] (by decide) part14a165s00 part14a165s10

theorem part14a165s01 : Part 14 165 [false,true] :=
  @free_part 165 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a165s01)

theorem part14a165s11 : Part 14 165 [true,true] :=
  @free_part 165 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a165s11)

theorem part14a165s1 : Part 14 165 [true] :=
  @combine 14 165 [true] (by decide) part14a165s01 part14a165s11

theorem part14a165s : Part 14 165 [] :=
  @combine 14 165 [] (by decide) part14a165s0 part14a165s1

theorem row14a165n1 : Block 14 165 1 :=
  by
    intro i hl hu
    rw [show i=165 by omega]
    exact finish part14a165s

theorem row14a164n2 : Block 14 164 2 :=
  @merge 14 164 1 1 row14a164n1 row14a165n1

theorem row14a163n3 : Block 14 163 3 :=
  @merge 14 163 1 2 row14a163n1 row14a164n2

theorem row14a161n5 : Block 14 161 5 :=
  @merge 14 161 2 3 row14a161n2 row14a163n3

theorem row14a156n10 : Block 14 156 10 :=
  @merge 14 156 5 5 row14a156n5 row14a161n5

theorem row14a146n20 : Block 14 146 20 :=
  @merge 14 146 10 10 row14a146n10 row14a156n10

theorem row14a126n40 : Block 14 126 40 :=
  @merge 14 126 20 20 row14a126n20 row14a146n20

theorem part14a166s00 : Part 14 166 [false,false] :=
  @free_part 166 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a166s00)

theorem part14a166s10 : Part 14 166 [true,false] :=
  @free_part 166 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a166s10)

theorem part14a166s0 : Part 14 166 [false] :=
  @combine 14 166 [false] (by decide) part14a166s00 part14a166s10

theorem part14a166s01 : Part 14 166 [false,true] :=
  @free_part 166 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a166s01)

theorem part14a166s11 : Part 14 166 [true,true] :=
  @free_part 166 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a166s11)

theorem part14a166s1 : Part 14 166 [true] :=
  @combine 14 166 [true] (by decide) part14a166s01 part14a166s11

theorem part14a166s : Part 14 166 [] :=
  @combine 14 166 [] (by decide) part14a166s0 part14a166s1

theorem row14a166n1 : Block 14 166 1 :=
  by
    intro i hl hu
    rw [show i=166 by omega]
    exact finish part14a166s

theorem part14a167s00 : Part 14 167 [false,false] :=
  @free_part 167 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a167s00)

theorem part14a167s10 : Part 14 167 [true,false] :=
  @free_part 167 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a167s10)

theorem part14a167s0 : Part 14 167 [false] :=
  @combine 14 167 [false] (by decide) part14a167s00 part14a167s10

theorem part14a167s01 : Part 14 167 [false,true] :=
  @free_part 167 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a167s01)

theorem part14a167s11 : Part 14 167 [true,true] :=
  @free_part 167 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a167s11)

theorem part14a167s1 : Part 14 167 [true] :=
  @combine 14 167 [true] (by decide) part14a167s01 part14a167s11

theorem part14a167s : Part 14 167 [] :=
  @combine 14 167 [] (by decide) part14a167s0 part14a167s1

theorem row14a167n1 : Block 14 167 1 :=
  by
    intro i hl hu
    rw [show i=167 by omega]
    exact finish part14a167s

theorem part14a168s00 : Part 14 168 [false,false] :=
  @free_part 168 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a168s00)

theorem part14a168s10 : Part 14 168 [true,false] :=
  @free_part 168 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a168s10)

theorem part14a168s0 : Part 14 168 [false] :=
  @combine 14 168 [false] (by decide) part14a168s00 part14a168s10

theorem part14a168s01 : Part 14 168 [false,true] :=
  @free_part 168 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a168s01)

theorem part14a168s11 : Part 14 168 [true,true] :=
  @free_part 168 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a168s11)

theorem part14a168s1 : Part 14 168 [true] :=
  @combine 14 168 [true] (by decide) part14a168s01 part14a168s11

theorem part14a168s : Part 14 168 [] :=
  @combine 14 168 [] (by decide) part14a168s0 part14a168s1

theorem row14a168n1 : Block 14 168 1 :=
  by
    intro i hl hu
    rw [show i=168 by omega]
    exact finish part14a168s

theorem row14a167n2 : Block 14 167 2 :=
  @merge 14 167 1 1 row14a167n1 row14a168n1

theorem row14a166n3 : Block 14 166 3 :=
  @merge 14 166 1 2 row14a166n1 row14a167n2

theorem part14a169s00 : Part 14 169 [false,false] :=
  @free_part 169 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a169s00)

theorem part14a169s10 : Part 14 169 [true,false] :=
  @free_part 169 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a169s10)

theorem part14a169s0 : Part 14 169 [false] :=
  @combine 14 169 [false] (by decide) part14a169s00 part14a169s10

theorem part14a169s01 : Part 14 169 [false,true] :=
  @free_part 169 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a169s01)

theorem part14a169s11 : Part 14 169 [true,true] :=
  @free_part 169 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a169s11)

theorem part14a169s1 : Part 14 169 [true] :=
  @combine 14 169 [true] (by decide) part14a169s01 part14a169s11

theorem part14a169s : Part 14 169 [] :=
  @combine 14 169 [] (by decide) part14a169s0 part14a169s1

theorem row14a169n1 : Block 14 169 1 :=
  by
    intro i hl hu
    rw [show i=169 by omega]
    exact finish part14a169s

theorem part14a170s00 : Part 14 170 [false,false] :=
  @free_part 170 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a170s00)

theorem part14a170s10 : Part 14 170 [true,false] :=
  @free_part 170 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a170s10)

theorem part14a170s0 : Part 14 170 [false] :=
  @combine 14 170 [false] (by decide) part14a170s00 part14a170s10

theorem part14a170s01 : Part 14 170 [false,true] :=
  @free_part 170 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a170s01)

theorem part14a170s11 : Part 14 170 [true,true] :=
  @free_part 170 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a170s11)

theorem part14a170s1 : Part 14 170 [true] :=
  @combine 14 170 [true] (by decide) part14a170s01 part14a170s11

theorem part14a170s : Part 14 170 [] :=
  @combine 14 170 [] (by decide) part14a170s0 part14a170s1

theorem row14a170n1 : Block 14 170 1 :=
  by
    intro i hl hu
    rw [show i=170 by omega]
    exact finish part14a170s

theorem row14a169n2 : Block 14 169 2 :=
  @merge 14 169 1 1 row14a169n1 row14a170n1

theorem part14a171s00 : Part 14 171 [false,false] :=
  @free_part 171 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a171s00)

theorem part14a171s10 : Part 14 171 [true,false] :=
  @free_part 171 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a171s10)

theorem part14a171s0 : Part 14 171 [false] :=
  @combine 14 171 [false] (by decide) part14a171s00 part14a171s10

theorem part14a171s01 : Part 14 171 [false,true] :=
  @free_part 171 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a171s01)

theorem part14a171s11 : Part 14 171 [true,true] :=
  @free_part 171 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a171s11)

theorem part14a171s1 : Part 14 171 [true] :=
  @combine 14 171 [true] (by decide) part14a171s01 part14a171s11

theorem part14a171s : Part 14 171 [] :=
  @combine 14 171 [] (by decide) part14a171s0 part14a171s1

theorem row14a171n1 : Block 14 171 1 :=
  by
    intro i hl hu
    rw [show i=171 by omega]
    exact finish part14a171s

theorem part14a172s00 : Part 14 172 [false,false] :=
  @free_part 172 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a172s00)

theorem part14a172s10 : Part 14 172 [true,false] :=
  @free_part 172 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a172s10)

theorem part14a172s0 : Part 14 172 [false] :=
  @combine 14 172 [false] (by decide) part14a172s00 part14a172s10

theorem part14a172s01 : Part 14 172 [false,true] :=
  @free_part 172 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a172s01)

theorem part14a172s11 : Part 14 172 [true,true] :=
  @free_part 172 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a172s11)

theorem part14a172s1 : Part 14 172 [true] :=
  @combine 14 172 [true] (by decide) part14a172s01 part14a172s11

theorem part14a172s : Part 14 172 [] :=
  @combine 14 172 [] (by decide) part14a172s0 part14a172s1

theorem row14a172n1 : Block 14 172 1 :=
  by
    intro i hl hu
    rw [show i=172 by omega]
    exact finish part14a172s

theorem row14a171n2 : Block 14 171 2 :=
  @merge 14 171 1 1 row14a171n1 row14a172n1

theorem row14a169n4 : Block 14 169 4 :=
  @merge 14 169 2 2 row14a169n2 row14a171n2

theorem row14a166n7 : Block 14 166 7 :=
  @merge 14 166 3 4 row14a166n3 row14a169n4

theorem part14a173s00 : Part 14 173 [false,false] :=
  @free_part 173 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a173s00)

theorem part14a173s10 : Part 14 173 [true,false] :=
  @free_part 173 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a173s10)

theorem part14a173s0 : Part 14 173 [false] :=
  @combine 14 173 [false] (by decide) part14a173s00 part14a173s10

theorem part14a173s01 : Part 14 173 [false,true] :=
  @free_part 173 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a173s01)

theorem part14a173s11 : Part 14 173 [true,true] :=
  @free_part 173 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a173s11)

theorem part14a173s1 : Part 14 173 [true] :=
  @combine 14 173 [true] (by decide) part14a173s01 part14a173s11

theorem part14a173s : Part 14 173 [] :=
  @combine 14 173 [] (by decide) part14a173s0 part14a173s1

theorem row14a173n1 : Block 14 173 1 :=
  by
    intro i hl hu
    rw [show i=173 by omega]
    exact finish part14a173s

theorem part14a174s00 : Part 14 174 [false,false] :=
  @free_part 174 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a174s00)

theorem part14a174s10 : Part 14 174 [true,false] :=
  @free_part 174 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a174s10)

theorem part14a174s0 : Part 14 174 [false] :=
  @combine 14 174 [false] (by decide) part14a174s00 part14a174s10

theorem part14a174s01 : Part 14 174 [false,true] :=
  @free_part 174 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a174s01)

theorem part14a174s11 : Part 14 174 [true,true] :=
  @free_part 174 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a174s11)

theorem part14a174s1 : Part 14 174 [true] :=
  @combine 14 174 [true] (by decide) part14a174s01 part14a174s11

theorem part14a174s : Part 14 174 [] :=
  @combine 14 174 [] (by decide) part14a174s0 part14a174s1

theorem row14a174n1 : Block 14 174 1 :=
  by
    intro i hl hu
    rw [show i=174 by omega]
    exact finish part14a174s

theorem row14a173n2 : Block 14 173 2 :=
  @merge 14 173 1 1 row14a173n1 row14a174n1

theorem part14a175s00 : Part 14 175 [false,false] :=
  @free_part 175 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a175s00)

theorem part14a175s10 : Part 14 175 [true,false] :=
  @free_part 175 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a175s10)

theorem part14a175s0 : Part 14 175 [false] :=
  @combine 14 175 [false] (by decide) part14a175s00 part14a175s10

theorem part14a175s01 : Part 14 175 [false,true] :=
  @free_part 175 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a175s01)

theorem part14a175s11 : Part 14 175 [true,true] :=
  @free_part 175 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a175s11)

theorem part14a175s1 : Part 14 175 [true] :=
  @combine 14 175 [true] (by decide) part14a175s01 part14a175s11

theorem part14a175s : Part 14 175 [] :=
  @combine 14 175 [] (by decide) part14a175s0 part14a175s1

theorem row14a175n1 : Block 14 175 1 :=
  by
    intro i hl hu
    rw [show i=175 by omega]
    exact finish part14a175s

theorem part14a176s00 : Part 14 176 [false,false] :=
  @free_part 176 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a176s00)

theorem part14a176s10 : Part 14 176 [true,false] :=
  @free_part 176 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a176s10)

theorem part14a176s0 : Part 14 176 [false] :=
  @combine 14 176 [false] (by decide) part14a176s00 part14a176s10

theorem part14a176s01 : Part 14 176 [false,true] :=
  @free_part 176 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a176s01)

theorem part14a176s11 : Part 14 176 [true,true] :=
  @free_part 176 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a176s11)

theorem part14a176s1 : Part 14 176 [true] :=
  @combine 14 176 [true] (by decide) part14a176s01 part14a176s11

theorem part14a176s : Part 14 176 [] :=
  @combine 14 176 [] (by decide) part14a176s0 part14a176s1

theorem row14a176n1 : Block 14 176 1 :=
  by
    intro i hl hu
    rw [show i=176 by omega]
    exact finish part14a176s

theorem row14a175n2 : Block 14 175 2 :=
  @merge 14 175 1 1 row14a175n1 row14a176n1

theorem row14a173n4 : Block 14 173 4 :=
  @merge 14 173 2 2 row14a173n2 row14a175n2

theorem part14a177s00 : Part 14 177 [false,false] :=
  @free_part 177 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a177s00)

theorem part14a177s10 : Part 14 177 [true,false] :=
  @free_part 177 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a177s10)

theorem part14a177s0 : Part 14 177 [false] :=
  @combine 14 177 [false] (by decide) part14a177s00 part14a177s10

theorem part14a177s01 : Part 14 177 [false,true] :=
  @free_part 177 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a177s01)

theorem part14a177s11 : Part 14 177 [true,true] :=
  @free_part 177 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a177s11)

theorem part14a177s1 : Part 14 177 [true] :=
  @combine 14 177 [true] (by decide) part14a177s01 part14a177s11

theorem part14a177s : Part 14 177 [] :=
  @combine 14 177 [] (by decide) part14a177s0 part14a177s1

theorem row14a177n1 : Block 14 177 1 :=
  by
    intro i hl hu
    rw [show i=177 by omega]
    exact finish part14a177s

theorem part14a178s00 : Part 14 178 [false,false] :=
  @free_part 178 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a178s00)

theorem part14a178s10 : Part 14 178 [true,false] :=
  @free_part 178 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a178s10)

theorem part14a178s0 : Part 14 178 [false] :=
  @combine 14 178 [false] (by decide) part14a178s00 part14a178s10

theorem part14a178s01 : Part 14 178 [false,true] :=
  @free_part 178 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a178s01)

theorem part14a178s11 : Part 14 178 [true,true] :=
  @free_part 178 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a178s11)

theorem part14a178s1 : Part 14 178 [true] :=
  @combine 14 178 [true] (by decide) part14a178s01 part14a178s11

theorem part14a178s : Part 14 178 [] :=
  @combine 14 178 [] (by decide) part14a178s0 part14a178s1

theorem row14a178n1 : Block 14 178 1 :=
  by
    intro i hl hu
    rw [show i=178 by omega]
    exact finish part14a178s

theorem row14a177n2 : Block 14 177 2 :=
  @merge 14 177 1 1 row14a177n1 row14a178n1

theorem part14a179s00 : Part 14 179 [false,false] :=
  @free_part 179 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a179s00)

theorem part14a179s10 : Part 14 179 [true,false] :=
  @free_part 179 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a179s10)

theorem part14a179s0 : Part 14 179 [false] :=
  @combine 14 179 [false] (by decide) part14a179s00 part14a179s10

theorem part14a179s01 : Part 14 179 [false,true] :=
  @free_part 179 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a179s01)

theorem part14a179s11 : Part 14 179 [true,true] :=
  @free_part 179 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a179s11)

theorem part14a179s1 : Part 14 179 [true] :=
  @combine 14 179 [true] (by decide) part14a179s01 part14a179s11

theorem part14a179s : Part 14 179 [] :=
  @combine 14 179 [] (by decide) part14a179s0 part14a179s1

theorem row14a179n1 : Block 14 179 1 :=
  by
    intro i hl hu
    rw [show i=179 by omega]
    exact finish part14a179s

theorem part14a180s00 : Part 14 180 [false,false] :=
  @free_part 180 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a180s00)

theorem part14a180s10 : Part 14 180 [true,false] :=
  @free_part 180 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a180s10)

theorem part14a180s0 : Part 14 180 [false] :=
  @combine 14 180 [false] (by decide) part14a180s00 part14a180s10

theorem part14a180s01 : Part 14 180 [false,true] :=
  @free_part 180 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a180s01)

theorem part14a180s11 : Part 14 180 [true,true] :=
  @free_part 180 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a180s11)

theorem part14a180s1 : Part 14 180 [true] :=
  @combine 14 180 [true] (by decide) part14a180s01 part14a180s11

theorem part14a180s : Part 14 180 [] :=
  @combine 14 180 [] (by decide) part14a180s0 part14a180s1

theorem row14a180n1 : Block 14 180 1 :=
  by
    intro i hl hu
    rw [show i=180 by omega]
    exact finish part14a180s

theorem row14a179n2 : Block 14 179 2 :=
  @merge 14 179 1 1 row14a179n1 row14a180n1

theorem row14a177n4 : Block 14 177 4 :=
  @merge 14 177 2 2 row14a177n2 row14a179n2

theorem row14a173n8 : Block 14 173 8 :=
  @merge 14 173 4 4 row14a173n4 row14a177n4

theorem row14a166n15 : Block 14 166 15 :=
  @merge 14 166 7 8 row14a166n7 row14a173n8

theorem part14a181s00 : Part 14 181 [false,false] :=
  @free_part 181 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a181s00)

theorem part14a181s10 : Part 14 181 [true,false] :=
  @free_part 181 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a181s10)

theorem part14a181s0 : Part 14 181 [false] :=
  @combine 14 181 [false] (by decide) part14a181s00 part14a181s10

theorem part14a181s01 : Part 14 181 [false,true] :=
  @free_part 181 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a181s01)

theorem part14a181s11 : Part 14 181 [true,true] :=
  @free_part 181 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a181s11)

theorem part14a181s1 : Part 14 181 [true] :=
  @combine 14 181 [true] (by decide) part14a181s01 part14a181s11

theorem part14a181s : Part 14 181 [] :=
  @combine 14 181 [] (by decide) part14a181s0 part14a181s1

theorem row14a181n1 : Block 14 181 1 :=
  by
    intro i hl hu
    rw [show i=181 by omega]
    exact finish part14a181s

theorem part14a182s00 : Part 14 182 [false,false] :=
  @free_part 182 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a182s00)

theorem part14a182s10 : Part 14 182 [true,false] :=
  @free_part 182 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a182s10)

theorem part14a182s0 : Part 14 182 [false] :=
  @combine 14 182 [false] (by decide) part14a182s00 part14a182s10

theorem part14a182s01 : Part 14 182 [false,true] :=
  @free_part 182 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a182s01)

theorem part14a182s11 : Part 14 182 [true,true] :=
  @free_part 182 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a182s11)

theorem part14a182s1 : Part 14 182 [true] :=
  @combine 14 182 [true] (by decide) part14a182s01 part14a182s11

theorem part14a182s : Part 14 182 [] :=
  @combine 14 182 [] (by decide) part14a182s0 part14a182s1

theorem row14a182n1 : Block 14 182 1 :=
  by
    intro i hl hu
    rw [show i=182 by omega]
    exact finish part14a182s

theorem row14a181n2 : Block 14 181 2 :=
  @merge 14 181 1 1 row14a181n1 row14a182n1

theorem part14a183s00 : Part 14 183 [false,false] :=
  @free_part 183 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a183s00)

theorem part14a183s10 : Part 14 183 [true,false] :=
  @free_part 183 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a183s10)

theorem part14a183s0 : Part 14 183 [false] :=
  @combine 14 183 [false] (by decide) part14a183s00 part14a183s10

theorem part14a183s01 : Part 14 183 [false,true] :=
  @free_part 183 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a183s01)

theorem part14a183s11 : Part 14 183 [true,true] :=
  @free_part 183 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a183s11)

theorem part14a183s1 : Part 14 183 [true] :=
  @combine 14 183 [true] (by decide) part14a183s01 part14a183s11

theorem part14a183s : Part 14 183 [] :=
  @combine 14 183 [] (by decide) part14a183s0 part14a183s1

theorem row14a183n1 : Block 14 183 1 :=
  by
    intro i hl hu
    rw [show i=183 by omega]
    exact finish part14a183s

theorem part14a184s00 : Part 14 184 [false,false] :=
  @free_part 184 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a184s00)

theorem part14a184s10 : Part 14 184 [true,false] :=
  @free_part 184 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a184s10)

theorem part14a184s0 : Part 14 184 [false] :=
  @combine 14 184 [false] (by decide) part14a184s00 part14a184s10

theorem part14a184s01 : Part 14 184 [false,true] :=
  @free_part 184 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a184s01)

theorem part14a184s11 : Part 14 184 [true,true] :=
  @free_part 184 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a184s11)

theorem part14a184s1 : Part 14 184 [true] :=
  @combine 14 184 [true] (by decide) part14a184s01 part14a184s11

theorem part14a184s : Part 14 184 [] :=
  @combine 14 184 [] (by decide) part14a184s0 part14a184s1

theorem row14a184n1 : Block 14 184 1 :=
  by
    intro i hl hu
    rw [show i=184 by omega]
    exact finish part14a184s

theorem row14a183n2 : Block 14 183 2 :=
  @merge 14 183 1 1 row14a183n1 row14a184n1

theorem row14a181n4 : Block 14 181 4 :=
  @merge 14 181 2 2 row14a181n2 row14a183n2

theorem part14a185s00 : Part 14 185 [false,false] :=
  @free_part 185 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a185s00)

theorem part14a185s10 : Part 14 185 [true,false] :=
  @free_part 185 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a185s10)

theorem part14a185s0 : Part 14 185 [false] :=
  @combine 14 185 [false] (by decide) part14a185s00 part14a185s10

theorem part14a185s01 : Part 14 185 [false,true] :=
  @free_part 185 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a185s01)

theorem part14a185s11 : Part 14 185 [true,true] :=
  @free_part 185 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a185s11)

theorem part14a185s1 : Part 14 185 [true] :=
  @combine 14 185 [true] (by decide) part14a185s01 part14a185s11

theorem part14a185s : Part 14 185 [] :=
  @combine 14 185 [] (by decide) part14a185s0 part14a185s1

theorem row14a185n1 : Block 14 185 1 :=
  by
    intro i hl hu
    rw [show i=185 by omega]
    exact finish part14a185s

theorem part14a186s00 : Part 14 186 [false,false] :=
  @free_part 186 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a186s00)

theorem part14a186s10 : Part 14 186 [true,false] :=
  @free_part 186 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a186s10)

theorem part14a186s0 : Part 14 186 [false] :=
  @combine 14 186 [false] (by decide) part14a186s00 part14a186s10

theorem part14a186s01 : Part 14 186 [false,true] :=
  @free_part 186 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a186s01)

theorem part14a186s11 : Part 14 186 [true,true] :=
  @free_part 186 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a186s11)

theorem part14a186s1 : Part 14 186 [true] :=
  @combine 14 186 [true] (by decide) part14a186s01 part14a186s11

theorem part14a186s : Part 14 186 [] :=
  @combine 14 186 [] (by decide) part14a186s0 part14a186s1

theorem row14a186n1 : Block 14 186 1 :=
  by
    intro i hl hu
    rw [show i=186 by omega]
    exact finish part14a186s

theorem row14a185n2 : Block 14 185 2 :=
  @merge 14 185 1 1 row14a185n1 row14a186n1

theorem part14a187s00 : Part 14 187 [false,false] :=
  @free_part 187 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a187s00)

theorem part14a187s10 : Part 14 187 [true,false] :=
  @free_part 187 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a187s10)

theorem part14a187s0 : Part 14 187 [false] :=
  @combine 14 187 [false] (by decide) part14a187s00 part14a187s10

theorem part14a187s01 : Part 14 187 [false,true] :=
  @free_part 187 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a187s01)

theorem part14a187s11 : Part 14 187 [true,true] :=
  @free_part 187 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a187s11)

theorem part14a187s1 : Part 14 187 [true] :=
  @combine 14 187 [true] (by decide) part14a187s01 part14a187s11

theorem part14a187s : Part 14 187 [] :=
  @combine 14 187 [] (by decide) part14a187s0 part14a187s1

theorem row14a187n1 : Block 14 187 1 :=
  by
    intro i hl hu
    rw [show i=187 by omega]
    exact finish part14a187s

theorem part14a188s00 : Part 14 188 [false,false] :=
  @free_part 188 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a188s00)

theorem part14a188s10 : Part 14 188 [true,false] :=
  @free_part 188 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a188s10)

theorem part14a188s0 : Part 14 188 [false] :=
  @combine 14 188 [false] (by decide) part14a188s00 part14a188s10

theorem part14a188s01 : Part 14 188 [false,true] :=
  @free_part 188 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a188s01)

theorem part14a188s11 : Part 14 188 [true,true] :=
  @free_part 188 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a188s11)

theorem part14a188s1 : Part 14 188 [true] :=
  @combine 14 188 [true] (by decide) part14a188s01 part14a188s11

theorem part14a188s : Part 14 188 [] :=
  @combine 14 188 [] (by decide) part14a188s0 part14a188s1

theorem row14a188n1 : Block 14 188 1 :=
  by
    intro i hl hu
    rw [show i=188 by omega]
    exact finish part14a188s

theorem row14a187n2 : Block 14 187 2 :=
  @merge 14 187 1 1 row14a187n1 row14a188n1

theorem row14a185n4 : Block 14 185 4 :=
  @merge 14 185 2 2 row14a185n2 row14a187n2

theorem row14a181n8 : Block 14 181 8 :=
  @merge 14 181 4 4 row14a181n4 row14a185n4

theorem part14a189s00 : Part 14 189 [false,false] :=
  @free_part 189 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a189s00)

theorem part14a189s10 : Part 14 189 [true,false] :=
  @free_part 189 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a189s10)

theorem part14a189s0 : Part 14 189 [false] :=
  @combine 14 189 [false] (by decide) part14a189s00 part14a189s10

theorem part14a189s01 : Part 14 189 [false,true] :=
  @free_part 189 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a189s01)

theorem part14a189s11 : Part 14 189 [true,true] :=
  @free_part 189 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a189s11)

theorem part14a189s1 : Part 14 189 [true] :=
  @combine 14 189 [true] (by decide) part14a189s01 part14a189s11

theorem part14a189s : Part 14 189 [] :=
  @combine 14 189 [] (by decide) part14a189s0 part14a189s1

theorem row14a189n1 : Block 14 189 1 :=
  by
    intro i hl hu
    rw [show i=189 by omega]
    exact finish part14a189s

theorem part14a190s00 : Part 14 190 [false,false] :=
  @free_part 190 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a190s00)

theorem part14a190s10 : Part 14 190 [true,false] :=
  @free_part 190 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a190s10)

theorem part14a190s0 : Part 14 190 [false] :=
  @combine 14 190 [false] (by decide) part14a190s00 part14a190s10

theorem part14a190s01 : Part 14 190 [false,true] :=
  @free_part 190 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a190s01)

theorem part14a190s11 : Part 14 190 [true,true] :=
  @free_part 190 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a190s11)

theorem part14a190s1 : Part 14 190 [true] :=
  @combine 14 190 [true] (by decide) part14a190s01 part14a190s11

theorem part14a190s : Part 14 190 [] :=
  @combine 14 190 [] (by decide) part14a190s0 part14a190s1

theorem row14a190n1 : Block 14 190 1 :=
  by
    intro i hl hu
    rw [show i=190 by omega]
    exact finish part14a190s

theorem row14a189n2 : Block 14 189 2 :=
  @merge 14 189 1 1 row14a189n1 row14a190n1

theorem part14a191s00 : Part 14 191 [false,false] :=
  @free_part 191 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a191s00)

theorem part14a191s10 : Part 14 191 [true,false] :=
  @free_part 191 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a191s10)

theorem part14a191s0 : Part 14 191 [false] :=
  @combine 14 191 [false] (by decide) part14a191s00 part14a191s10

theorem part14a191s01 : Part 14 191 [false,true] :=
  @free_part 191 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a191s01)

theorem part14a191s11 : Part 14 191 [true,true] :=
  @free_part 191 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a191s11)

theorem part14a191s1 : Part 14 191 [true] :=
  @combine 14 191 [true] (by decide) part14a191s01 part14a191s11

theorem part14a191s : Part 14 191 [] :=
  @combine 14 191 [] (by decide) part14a191s0 part14a191s1

theorem row14a191n1 : Block 14 191 1 :=
  by
    intro i hl hu
    rw [show i=191 by omega]
    exact finish part14a191s

theorem part14a192s00 : Part 14 192 [false,false] :=
  @free_part 192 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a192s00)

theorem part14a192s10 : Part 14 192 [true,false] :=
  @free_part 192 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a192s10)

theorem part14a192s0 : Part 14 192 [false] :=
  @combine 14 192 [false] (by decide) part14a192s00 part14a192s10

theorem part14a192s01 : Part 14 192 [false,true] :=
  @free_part 192 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a192s01)

theorem part14a192s11 : Part 14 192 [true,true] :=
  @free_part 192 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a192s11)

theorem part14a192s1 : Part 14 192 [true] :=
  @combine 14 192 [true] (by decide) part14a192s01 part14a192s11

theorem part14a192s : Part 14 192 [] :=
  @combine 14 192 [] (by decide) part14a192s0 part14a192s1

theorem row14a192n1 : Block 14 192 1 :=
  by
    intro i hl hu
    rw [show i=192 by omega]
    exact finish part14a192s

theorem row14a191n2 : Block 14 191 2 :=
  @merge 14 191 1 1 row14a191n1 row14a192n1

theorem row14a189n4 : Block 14 189 4 :=
  @merge 14 189 2 2 row14a189n2 row14a191n2

theorem part14a193s00 : Part 14 193 [false,false] :=
  @free_part 193 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a193s00)

theorem part14a193s10 : Part 14 193 [true,false] :=
  @free_part 193 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a193s10)

theorem part14a193s0 : Part 14 193 [false] :=
  @combine 14 193 [false] (by decide) part14a193s00 part14a193s10

theorem part14a193s01 : Part 14 193 [false,true] :=
  @free_part 193 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a193s01)

theorem part14a193s11 : Part 14 193 [true,true] :=
  @free_part 193 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a193s11)

theorem part14a193s1 : Part 14 193 [true] :=
  @combine 14 193 [true] (by decide) part14a193s01 part14a193s11

theorem part14a193s : Part 14 193 [] :=
  @combine 14 193 [] (by decide) part14a193s0 part14a193s1

theorem row14a193n1 : Block 14 193 1 :=
  by
    intro i hl hu
    rw [show i=193 by omega]
    exact finish part14a193s

theorem part14a194s00 : Part 14 194 [false,false] :=
  @free_part 194 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a194s00)

theorem part14a194s10 : Part 14 194 [true,false] :=
  @free_part 194 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a194s10)

theorem part14a194s0 : Part 14 194 [false] :=
  @combine 14 194 [false] (by decide) part14a194s00 part14a194s10

theorem part14a194s01 : Part 14 194 [false,true] :=
  @free_part 194 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a194s01)

theorem part14a194s11 : Part 14 194 [true,true] :=
  @free_part 194 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a194s11)

theorem part14a194s1 : Part 14 194 [true] :=
  @combine 14 194 [true] (by decide) part14a194s01 part14a194s11

theorem part14a194s : Part 14 194 [] :=
  @combine 14 194 [] (by decide) part14a194s0 part14a194s1

theorem row14a194n1 : Block 14 194 1 :=
  by
    intro i hl hu
    rw [show i=194 by omega]
    exact finish part14a194s

theorem row14a193n2 : Block 14 193 2 :=
  @merge 14 193 1 1 row14a193n1 row14a194n1

theorem part14a195s00 : Part 14 195 [false,false] :=
  @free_part 195 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a195s00)

theorem part14a195s10 : Part 14 195 [true,false] :=
  @free_part 195 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a195s10)

theorem part14a195s0 : Part 14 195 [false] :=
  @combine 14 195 [false] (by decide) part14a195s00 part14a195s10

theorem part14a195s01 : Part 14 195 [false,true] :=
  @free_part 195 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a195s01)

theorem part14a195s11 : Part 14 195 [true,true] :=
  @free_part 195 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a195s11)

theorem part14a195s1 : Part 14 195 [true] :=
  @combine 14 195 [true] (by decide) part14a195s01 part14a195s11

theorem part14a195s : Part 14 195 [] :=
  @combine 14 195 [] (by decide) part14a195s0 part14a195s1

theorem row14a195n1 : Block 14 195 1 :=
  by
    intro i hl hu
    rw [show i=195 by omega]
    exact finish part14a195s

theorem part14a196s00 : Part 14 196 [false,false] :=
  @free_part 196 11 [false,false] (by decide) (by decide) (Light.liftFree Light.cpart14a196s00)

theorem part14a196s10 : Part 14 196 [true,false] :=
  @free_part 196 11 [true,false] (by decide) (by decide) (Light.liftFree Light.cpart14a196s10)

theorem part14a196s0 : Part 14 196 [false] :=
  @combine 14 196 [false] (by decide) part14a196s00 part14a196s10

theorem part14a196s01 : Part 14 196 [false,true] :=
  @free_part 196 11 [false,true] (by decide) (by decide) (Light.liftFree Light.cpart14a196s01)

theorem part14a196s11 : Part 14 196 [true,true] :=
  @free_part 196 11 [true,true] (by decide) (by decide) (Light.liftFree Light.cpart14a196s11)

theorem part14a196s1 : Part 14 196 [true] :=
  @combine 14 196 [true] (by decide) part14a196s01 part14a196s11

theorem part14a196s : Part 14 196 [] :=
  @combine 14 196 [] (by decide) part14a196s0 part14a196s1

theorem row14a196n1 : Block 14 196 1 :=
  by
    intro i hl hu
    rw [show i=196 by omega]
    exact finish part14a196s

theorem row14a195n2 : Block 14 195 2 :=
  @merge 14 195 1 1 row14a195n1 row14a196n1

theorem row14a193n4 : Block 14 193 4 :=
  @merge 14 193 2 2 row14a193n2 row14a195n2

theorem row14a189n8 : Block 14 189 8 :=
  @merge 14 189 4 4 row14a189n4 row14a193n4

theorem row14a181n16 : Block 14 181 16 :=
  @merge 14 181 8 8 row14a181n8 row14a189n8

theorem row14a166n31 : Block 14 166 31 :=
  @merge 14 166 15 16 row14a166n15 row14a181n16

theorem row14a30n56 : Block 14 30 56 :=
  @merge 14 30 16 40 row14a30n16 row14a46n40

theorem row14a126n71 : Block 14 126 71 :=
  @merge 14 126 40 31 row14a126n40 row14a166n31

theorem row14a86n111 : Block 14 86 111 :=
  @merge 14 86 40 71 row14a86n40 row14a126n71

theorem row14a30n167 : Block 14 30 167 :=
  @merge 14 30 56 111 row14a30n56 row14a86n111

end PathPeriods.SearchBatch
