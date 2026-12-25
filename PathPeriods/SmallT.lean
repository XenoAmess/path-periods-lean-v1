module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.BatchSmall
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem row3a8n8 : Block 3 8 8 :=
  certified 2 8 8 (by decide) (by decide) (by decide +kernel)

theorem row3a16n9 : Block 3 16 9 :=
  certified 2 16 9 (by decide) (by decide) (by decide +kernel)

theorem row3a8n17 : Block 3 8 17 :=
  @merge 3 8 8 9 row3a8n8 row3a16n9

theorem row3a25n9 : Block 3 25 9 :=
  certified 2 25 9 (by decide) (by decide) (by decide +kernel)

theorem row3a34n9 : Block 3 34 9 :=
  certified 2 34 9 (by decide) (by decide) (by decide +kernel)

theorem row3a25n18 : Block 3 25 18 :=
  @merge 3 25 9 9 row3a25n9 row3a34n9

theorem row3a8n35 : Block 3 8 35 :=
  @merge 3 8 17 18 row3a8n17 row3a25n18

theorem row4a10n11 : Block 4 10 11 :=
  certified 3 10 11 (by decide) (by decide) (by decide +kernel)

theorem row4a21n12 : Block 4 21 12 :=
  certified 3 21 12 (by decide) (by decide) (by decide +kernel)

theorem row4a10n23 : Block 4 10 23 :=
  @merge 4 10 11 12 row4a10n11 row4a21n12

theorem row4a33n12 : Block 4 33 12 :=
  certified 3 33 12 (by decide) (by decide) (by decide +kernel)

theorem row4a45n12 : Block 4 45 12 :=
  certified 3 45 12 (by decide) (by decide) (by decide +kernel)

theorem row4a33n24 : Block 4 33 24 :=
  @merge 4 33 12 12 row4a33n12 row4a45n12

theorem row4a10n47 : Block 4 10 47 :=
  @merge 4 10 23 24 row4a10n23 row4a33n24

theorem row5a12n7 : Block 5 12 7 :=
  certified 4 12 7 (by decide) (by decide) (by decide +kernel)

theorem row5a19n7 : Block 5 19 7 :=
  certified 4 19 7 (by decide) (by decide) (by decide +kernel)

theorem row5a12n14 : Block 5 12 14 :=
  @merge 5 12 7 7 row5a12n7 row5a19n7

theorem row5a26n7 : Block 5 26 7 :=
  certified 4 26 7 (by decide) (by decide) (by decide +kernel)

theorem row5a33n8 : Block 5 33 8 :=
  certified 4 33 8 (by decide) (by decide) (by decide +kernel)

theorem row5a26n15 : Block 5 26 15 :=
  @merge 5 26 7 8 row5a26n7 row5a33n8

theorem row5a12n29 : Block 5 12 29 :=
  @merge 5 12 14 15 row5a12n14 row5a26n15

theorem row5a41n7 : Block 5 41 7 :=
  certified 4 41 7 (by decide) (by decide) (by decide +kernel)

theorem row5a48n8 : Block 5 48 8 :=
  certified 4 48 8 (by decide) (by decide) (by decide +kernel)

theorem row5a41n15 : Block 5 41 15 :=
  @merge 5 41 7 8 row5a41n7 row5a48n8

theorem row5a56n7 : Block 5 56 7 :=
  certified 4 56 7 (by decide) (by decide) (by decide +kernel)

theorem row5a63n8 : Block 5 63 8 :=
  certified 4 63 8 (by decide) (by decide) (by decide +kernel)

theorem row5a56n15 : Block 5 56 15 :=
  @merge 5 56 7 8 row5a56n7 row5a63n8

theorem row5a41n30 : Block 5 41 30 :=
  @merge 5 41 15 15 row5a41n15 row5a56n15

theorem row5a12n59 : Block 5 12 59 :=
  @merge 5 12 29 30 row5a12n29 row5a41n30

end PathPeriods.BatchSmall
