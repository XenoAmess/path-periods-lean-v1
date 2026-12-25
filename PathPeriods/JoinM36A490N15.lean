module

public import PathPeriods.LightProof
public import PathPeriods.DataM36A490N15
public import PathPeriods.TopSlice

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s36a490u21 : After 36 490 21 14 :=
  after_end 490 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a490u21)

theorem s36a490u15 : After 36 490 15 20 :=
  after_step 490 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a490u15) s36a490u21

theorem s36a490u10 : After 36 490 10 25 :=
  after_step 490 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a490u10) s36a490u15

theorem s36a490u6 : After 36 490 6 29 :=
  after_step 490 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a490u6) s36a490u10

theorem s36a490u3 : After 36 490 3 32 :=
  after_step 490 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a490u3) s36a490u6

theorem s36a490u0 : After 36 490 0 35 :=
  after_step 490 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a490u0) s36a490u3

theorem row36a490n1 : Block 36 490 1 :=
  after_row 490 35 (by decide) s36a490u0

theorem s36a491u21 : After 36 491 21 14 :=
  after_end 491 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a491u21)

theorem s36a491u15 : After 36 491 15 20 :=
  after_step 491 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a491u15) s36a491u21

theorem s36a491u10 : After 36 491 10 25 :=
  after_step 491 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a491u10) s36a491u15

theorem s36a491u6 : After 36 491 6 29 :=
  after_step 491 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a491u6) s36a491u10

theorem s36a491u3 : After 36 491 3 32 :=
  after_step 491 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a491u3) s36a491u6

theorem s36a491u0 : After 36 491 0 35 :=
  after_step 491 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a491u0) s36a491u3

theorem row36a491n1 : Block 36 491 1 :=
  after_row 491 35 (by decide) s36a491u0

theorem s36a492u21 : After 36 492 21 14 :=
  after_end 492 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a492u21)

theorem s36a492u15 : After 36 492 15 20 :=
  after_step 492 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a492u15) s36a492u21

theorem s36a492u10 : After 36 492 10 25 :=
  after_step 492 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a492u10) s36a492u15

theorem s36a492u6 : After 36 492 6 29 :=
  after_step 492 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a492u6) s36a492u10

theorem s36a492u3 : After 36 492 3 32 :=
  after_step 492 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a492u3) s36a492u6

theorem s36a492u0 : After 36 492 0 35 :=
  after_step 492 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a492u0) s36a492u3

theorem row36a492n1 : Block 36 492 1 :=
  after_row 492 35 (by decide) s36a492u0

theorem row36a491n2 : Block 36 491 2 :=
  @merge 36 491 1 1 row36a491n1 row36a492n1

theorem row36a490n3 : Block 36 490 3 :=
  @merge 36 490 1 2 row36a490n1 row36a491n2

theorem s36a493u21 : After 36 493 21 14 :=
  after_end 493 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a493u21)

theorem s36a493u15 : After 36 493 15 20 :=
  after_step 493 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a493u15) s36a493u21

theorem s36a493u10 : After 36 493 10 25 :=
  after_step 493 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a493u10) s36a493u15

theorem s36a493u6 : After 36 493 6 29 :=
  after_step 493 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a493u6) s36a493u10

theorem s36a493u3 : After 36 493 3 32 :=
  after_step 493 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a493u3) s36a493u6

theorem s36a493u0 : After 36 493 0 35 :=
  after_step 493 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a493u0) s36a493u3

theorem row36a493n1 : Block 36 493 1 :=
  after_row 493 35 (by decide) s36a493u0

theorem s36a494u21 : After 36 494 21 14 :=
  after_end 494 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a494u21)

theorem s36a494u15 : After 36 494 15 20 :=
  after_step 494 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a494u15) s36a494u21

theorem s36a494u10 : After 36 494 10 25 :=
  after_step 494 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a494u10) s36a494u15

theorem s36a494u6 : After 36 494 6 29 :=
  after_step 494 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a494u6) s36a494u10

theorem s36a494u3 : After 36 494 3 32 :=
  after_step 494 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a494u3) s36a494u6

theorem s36a494u0 : After 36 494 0 35 :=
  after_step 494 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a494u0) s36a494u3

theorem row36a494n1 : Block 36 494 1 :=
  after_row 494 35 (by decide) s36a494u0

theorem row36a493n2 : Block 36 493 2 :=
  @merge 36 493 1 1 row36a493n1 row36a494n1

theorem s36a495u21 : After 36 495 21 14 :=
  after_end 495 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a495u21)

theorem s36a495u15 : After 36 495 15 20 :=
  after_step 495 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a495u15) s36a495u21

theorem s36a495u10 : After 36 495 10 25 :=
  after_step 495 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a495u10) s36a495u15

theorem s36a495u6 : After 36 495 6 29 :=
  after_step 495 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a495u6) s36a495u10

theorem s36a495u3 : After 36 495 3 32 :=
  after_step 495 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a495u3) s36a495u6

theorem s36a495u0 : After 36 495 0 35 :=
  after_step 495 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a495u0) s36a495u3

theorem row36a495n1 : Block 36 495 1 :=
  after_row 495 35 (by decide) s36a495u0

theorem s36a496u21 : After 36 496 21 14 :=
  after_end 496 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a496u21)

theorem s36a496u15 : After 36 496 15 20 :=
  after_step 496 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a496u15) s36a496u21

theorem s36a496u10 : After 36 496 10 25 :=
  after_step 496 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a496u10) s36a496u15

theorem s36a496u6 : After 36 496 6 29 :=
  after_step 496 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a496u6) s36a496u10

theorem s36a496u3 : After 36 496 3 32 :=
  after_step 496 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a496u3) s36a496u6

theorem s36a496u0 : After 36 496 0 35 :=
  after_step 496 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a496u0) s36a496u3

theorem row36a496n1 : Block 36 496 1 :=
  after_row 496 35 (by decide) s36a496u0

theorem row36a495n2 : Block 36 495 2 :=
  @merge 36 495 1 1 row36a495n1 row36a496n1

theorem row36a493n4 : Block 36 493 4 :=
  @merge 36 493 2 2 row36a493n2 row36a495n2

theorem row36a490n7 : Block 36 490 7 :=
  @merge 36 490 3 4 row36a490n3 row36a493n4

theorem s36a497u19 : After 36 497 19 16 :=
  after_end 497 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a497u19)

theorem s36a497u14 : After 36 497 14 21 :=
  after_step 497 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a497u14) s36a497u19

theorem s36a497u10 : After 36 497 10 25 :=
  after_step 497 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a497u10) s36a497u14

theorem s36a497u6 : After 36 497 6 29 :=
  after_step 497 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a497u6) s36a497u10

theorem s36a497u3 : After 36 497 3 32 :=
  after_step 497 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a497u3) s36a497u6

theorem s36a497u0 : After 36 497 0 35 :=
  after_step 497 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a497u0) s36a497u3

theorem row36a497n1 : Block 36 497 1 :=
  after_row 497 35 (by decide) s36a497u0

theorem s36a498u19 : After 36 498 19 16 :=
  after_end 498 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a498u19)

theorem s36a498u14 : After 36 498 14 21 :=
  after_step 498 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a498u14) s36a498u19

theorem s36a498u10 : After 36 498 10 25 :=
  after_step 498 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a498u10) s36a498u14

theorem s36a498u6 : After 36 498 6 29 :=
  after_step 498 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a498u6) s36a498u10

theorem s36a498u3 : After 36 498 3 32 :=
  after_step 498 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a498u3) s36a498u6

theorem s36a498u0 : After 36 498 0 35 :=
  after_step 498 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a498u0) s36a498u3

theorem row36a498n1 : Block 36 498 1 :=
  after_row 498 35 (by decide) s36a498u0

theorem row36a497n2 : Block 36 497 2 :=
  @merge 36 497 1 1 row36a497n1 row36a498n1

theorem s36a499u19 : After 36 499 19 16 :=
  after_end 499 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a499u19)

theorem s36a499u14 : After 36 499 14 21 :=
  after_step 499 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a499u14) s36a499u19

theorem s36a499u10 : After 36 499 10 25 :=
  after_step 499 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a499u10) s36a499u14

theorem s36a499u6 : After 36 499 6 29 :=
  after_step 499 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a499u6) s36a499u10

theorem s36a499u3 : After 36 499 3 32 :=
  after_step 499 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a499u3) s36a499u6

theorem s36a499u0 : After 36 499 0 35 :=
  after_step 499 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a499u0) s36a499u3

theorem row36a499n1 : Block 36 499 1 :=
  after_row 499 35 (by decide) s36a499u0

theorem s36a500u19 : After 36 500 19 16 :=
  after_end 500 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a500u19)

theorem s36a500u14 : After 36 500 14 21 :=
  after_step 500 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a500u14) s36a500u19

theorem s36a500u10 : After 36 500 10 25 :=
  after_step 500 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a500u10) s36a500u14

theorem s36a500u6 : After 36 500 6 29 :=
  after_step 500 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a500u6) s36a500u10

theorem s36a500u3 : After 36 500 3 32 :=
  after_step 500 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a500u3) s36a500u6

theorem s36a500u0 : After 36 500 0 35 :=
  after_step 500 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a500u0) s36a500u3

theorem row36a500n1 : Block 36 500 1 :=
  after_row 500 35 (by decide) s36a500u0

theorem row36a499n2 : Block 36 499 2 :=
  @merge 36 499 1 1 row36a499n1 row36a500n1

theorem row36a497n4 : Block 36 497 4 :=
  @merge 36 497 2 2 row36a497n2 row36a499n2

theorem s36a501u19 : After 36 501 19 16 :=
  after_end 501 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a501u19)

theorem s36a501u14 : After 36 501 14 21 :=
  after_step 501 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a501u14) s36a501u19

theorem s36a501u10 : After 36 501 10 25 :=
  after_step 501 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a501u10) s36a501u14

theorem s36a501u6 : After 36 501 6 29 :=
  after_step 501 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a501u6) s36a501u10

theorem s36a501u3 : After 36 501 3 32 :=
  after_step 501 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a501u3) s36a501u6

theorem s36a501u0 : After 36 501 0 35 :=
  after_step 501 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a501u0) s36a501u3

theorem row36a501n1 : Block 36 501 1 :=
  after_row 501 35 (by decide) s36a501u0

theorem s36a502u19 : After 36 502 19 16 :=
  after_end 502 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a502u19)

theorem s36a502u14 : After 36 502 14 21 :=
  after_step 502 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a502u14) s36a502u19

theorem s36a502u10 : After 36 502 10 25 :=
  after_step 502 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a502u10) s36a502u14

theorem s36a502u6 : After 36 502 6 29 :=
  after_step 502 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a502u6) s36a502u10

theorem s36a502u3 : After 36 502 3 32 :=
  after_step 502 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a502u3) s36a502u6

theorem s36a502u0 : After 36 502 0 35 :=
  after_step 502 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a502u0) s36a502u3

theorem row36a502n1 : Block 36 502 1 :=
  after_row 502 35 (by decide) s36a502u0

theorem row36a501n2 : Block 36 501 2 :=
  @merge 36 501 1 1 row36a501n1 row36a502n1

theorem s36a503u19 : After 36 503 19 16 :=
  after_end 503 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a503u19)

theorem s36a503u14 : After 36 503 14 21 :=
  after_step 503 14 16 4 (by decide) (by decide) (Light.liftEarly Light.cs36a503u14) s36a503u19

theorem s36a503u10 : After 36 503 10 25 :=
  after_step 503 10 21 3 (by decide) (by decide) (Light.liftEarly Light.cs36a503u10) s36a503u14

theorem s36a503u6 : After 36 503 6 29 :=
  after_step 503 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a503u6) s36a503u10

theorem s36a503u3 : After 36 503 3 32 :=
  after_step 503 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a503u3) s36a503u6

theorem s36a503u0 : After 36 503 0 35 :=
  after_step 503 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a503u0) s36a503u3

theorem row36a503n1 : Block 36 503 1 :=
  after_row 503 35 (by decide) s36a503u0

theorem row36a504n1 : Block 36 504 1 :=
  BatchTop.row36a504n1

theorem row36a503n2 : Block 36 503 2 :=
  @merge 36 503 1 1 row36a503n1 row36a504n1

theorem row36a501n4 : Block 36 501 4 :=
  @merge 36 501 2 2 row36a501n2 row36a503n2

theorem row36a497n8 : Block 36 497 8 :=
  @merge 36 497 4 4 row36a497n4 row36a501n4

theorem row36a490n15 : Block 36 490 15 :=
  @merge 36 490 7 8 row36a490n7 row36a497n8

end PathPeriods.SearchBatch
