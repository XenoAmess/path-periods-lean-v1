module

public import PathPeriods.LightProof
public import PathPeriods.DataM17A36N36

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s17a36u0 : After 17 36 0 16 :=
  after_end 36 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a36u0)

theorem row17a36n1 : Block 17 36 1 :=
  after_row 36 16 (by decide) s17a36u0

theorem s17a37u0 : After 17 37 0 16 :=
  after_end 37 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a37u0)

theorem row17a37n1 : Block 17 37 1 :=
  after_row 37 16 (by decide) s17a37u0

theorem row17a36n2 : Block 17 36 2 :=
  @merge 17 36 1 1 row17a36n1 row17a37n1

theorem s17a38u0 : After 17 38 0 16 :=
  after_end 38 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a38u0)

theorem row17a38n1 : Block 17 38 1 :=
  after_row 38 16 (by decide) s17a38u0

theorem s17a39u0 : After 17 39 0 16 :=
  after_end 39 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a39u0)

theorem row17a39n1 : Block 17 39 1 :=
  after_row 39 16 (by decide) s17a39u0

theorem row17a38n2 : Block 17 38 2 :=
  @merge 17 38 1 1 row17a38n1 row17a39n1

theorem row17a36n4 : Block 17 36 4 :=
  @merge 17 36 2 2 row17a36n2 row17a38n2

theorem s17a40u0 : After 17 40 0 16 :=
  after_end 40 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a40u0)

theorem row17a40n1 : Block 17 40 1 :=
  after_row 40 16 (by decide) s17a40u0

theorem s17a41u0 : After 17 41 0 16 :=
  after_end 41 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a41u0)

theorem row17a41n1 : Block 17 41 1 :=
  after_row 41 16 (by decide) s17a41u0

theorem row17a40n2 : Block 17 40 2 :=
  @merge 17 40 1 1 row17a40n1 row17a41n1

theorem s17a42u0 : After 17 42 0 16 :=
  after_end 42 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a42u0)

theorem row17a42n1 : Block 17 42 1 :=
  after_row 42 16 (by decide) s17a42u0

theorem s17a43u0 : After 17 43 0 16 :=
  after_end 43 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a43u0)

theorem row17a43n1 : Block 17 43 1 :=
  after_row 43 16 (by decide) s17a43u0

theorem s17a44u0 : After 17 44 0 16 :=
  after_end 44 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a44u0)

theorem row17a44n1 : Block 17 44 1 :=
  after_row 44 16 (by decide) s17a44u0

theorem row17a43n2 : Block 17 43 2 :=
  @merge 17 43 1 1 row17a43n1 row17a44n1

theorem row17a42n3 : Block 17 42 3 :=
  @merge 17 42 1 2 row17a42n1 row17a43n2

theorem row17a40n5 : Block 17 40 5 :=
  @merge 17 40 2 3 row17a40n2 row17a42n3

theorem row17a36n9 : Block 17 36 9 :=
  @merge 17 36 4 5 row17a36n4 row17a40n5

theorem s17a45u0 : After 17 45 0 16 :=
  after_end 45 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a45u0)

theorem row17a45n1 : Block 17 45 1 :=
  after_row 45 16 (by decide) s17a45u0

theorem s17a46u0 : After 17 46 0 16 :=
  after_end 46 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a46u0)

theorem row17a46n1 : Block 17 46 1 :=
  after_row 46 16 (by decide) s17a46u0

theorem row17a45n2 : Block 17 45 2 :=
  @merge 17 45 1 1 row17a45n1 row17a46n1

theorem s17a47u0 : After 17 47 0 16 :=
  after_end 47 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a47u0)

theorem row17a47n1 : Block 17 47 1 :=
  after_row 47 16 (by decide) s17a47u0

theorem s17a48u0 : After 17 48 0 16 :=
  after_end 48 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a48u0)

theorem row17a48n1 : Block 17 48 1 :=
  after_row 48 16 (by decide) s17a48u0

theorem row17a47n2 : Block 17 47 2 :=
  @merge 17 47 1 1 row17a47n1 row17a48n1

theorem row17a45n4 : Block 17 45 4 :=
  @merge 17 45 2 2 row17a45n2 row17a47n2

theorem s17a49u0 : After 17 49 0 16 :=
  after_end 49 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a49u0)

theorem row17a49n1 : Block 17 49 1 :=
  after_row 49 16 (by decide) s17a49u0

theorem s17a50u0 : After 17 50 0 16 :=
  after_end 50 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a50u0)

theorem row17a50n1 : Block 17 50 1 :=
  after_row 50 16 (by decide) s17a50u0

theorem row17a49n2 : Block 17 49 2 :=
  @merge 17 49 1 1 row17a49n1 row17a50n1

theorem s17a51u0 : After 17 51 0 16 :=
  after_end 51 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a51u0)

theorem row17a51n1 : Block 17 51 1 :=
  after_row 51 16 (by decide) s17a51u0

theorem s17a52u0 : After 17 52 0 16 :=
  after_end 52 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a52u0)

theorem row17a52n1 : Block 17 52 1 :=
  after_row 52 16 (by decide) s17a52u0

theorem s17a53u0 : After 17 53 0 16 :=
  after_end 53 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a53u0)

theorem row17a53n1 : Block 17 53 1 :=
  after_row 53 16 (by decide) s17a53u0

theorem row17a52n2 : Block 17 52 2 :=
  @merge 17 52 1 1 row17a52n1 row17a53n1

theorem row17a51n3 : Block 17 51 3 :=
  @merge 17 51 1 2 row17a51n1 row17a52n2

theorem row17a49n5 : Block 17 49 5 :=
  @merge 17 49 2 3 row17a49n2 row17a51n3

theorem row17a45n9 : Block 17 45 9 :=
  @merge 17 45 4 5 row17a45n4 row17a49n5

theorem row17a36n18 : Block 17 36 18 :=
  @merge 17 36 9 9 row17a36n9 row17a45n9

theorem s17a54u0 : After 17 54 0 16 :=
  after_end 54 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a54u0)

theorem row17a54n1 : Block 17 54 1 :=
  after_row 54 16 (by decide) s17a54u0

theorem s17a55u0 : After 17 55 0 16 :=
  after_end 55 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a55u0)

theorem row17a55n1 : Block 17 55 1 :=
  after_row 55 16 (by decide) s17a55u0

theorem row17a54n2 : Block 17 54 2 :=
  @merge 17 54 1 1 row17a54n1 row17a55n1

theorem s17a56u0 : After 17 56 0 16 :=
  after_end 56 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a56u0)

theorem row17a56n1 : Block 17 56 1 :=
  after_row 56 16 (by decide) s17a56u0

theorem s17a57u0 : After 17 57 0 16 :=
  after_end 57 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a57u0)

theorem row17a57n1 : Block 17 57 1 :=
  after_row 57 16 (by decide) s17a57u0

theorem row17a56n2 : Block 17 56 2 :=
  @merge 17 56 1 1 row17a56n1 row17a57n1

theorem row17a54n4 : Block 17 54 4 :=
  @merge 17 54 2 2 row17a54n2 row17a56n2

theorem s17a58u0 : After 17 58 0 16 :=
  after_end 58 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a58u0)

theorem row17a58n1 : Block 17 58 1 :=
  after_row 58 16 (by decide) s17a58u0

theorem s17a59u0 : After 17 59 0 16 :=
  after_end 59 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a59u0)

theorem row17a59n1 : Block 17 59 1 :=
  after_row 59 16 (by decide) s17a59u0

theorem row17a58n2 : Block 17 58 2 :=
  @merge 17 58 1 1 row17a58n1 row17a59n1

theorem s17a60u0 : After 17 60 0 16 :=
  after_end 60 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a60u0)

theorem row17a60n1 : Block 17 60 1 :=
  after_row 60 16 (by decide) s17a60u0

theorem s17a61u0 : After 17 61 0 16 :=
  after_end 61 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a61u0)

theorem row17a61n1 : Block 17 61 1 :=
  after_row 61 16 (by decide) s17a61u0

theorem s17a62u0 : After 17 62 0 16 :=
  after_end 62 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a62u0)

theorem row17a62n1 : Block 17 62 1 :=
  after_row 62 16 (by decide) s17a62u0

theorem row17a61n2 : Block 17 61 2 :=
  @merge 17 61 1 1 row17a61n1 row17a62n1

theorem row17a60n3 : Block 17 60 3 :=
  @merge 17 60 1 2 row17a60n1 row17a61n2

theorem row17a58n5 : Block 17 58 5 :=
  @merge 17 58 2 3 row17a58n2 row17a60n3

theorem row17a54n9 : Block 17 54 9 :=
  @merge 17 54 4 5 row17a54n4 row17a58n5

theorem s17a63u0 : After 17 63 0 16 :=
  after_end 63 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a63u0)

theorem row17a63n1 : Block 17 63 1 :=
  after_row 63 16 (by decide) s17a63u0

theorem s17a64u0 : After 17 64 0 16 :=
  after_end 64 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a64u0)

theorem row17a64n1 : Block 17 64 1 :=
  after_row 64 16 (by decide) s17a64u0

theorem row17a63n2 : Block 17 63 2 :=
  @merge 17 63 1 1 row17a63n1 row17a64n1

theorem s17a65u0 : After 17 65 0 16 :=
  after_end 65 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a65u0)

theorem row17a65n1 : Block 17 65 1 :=
  after_row 65 16 (by decide) s17a65u0

theorem s17a66u0 : After 17 66 0 16 :=
  after_end 66 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a66u0)

theorem row17a66n1 : Block 17 66 1 :=
  after_row 66 16 (by decide) s17a66u0

theorem row17a65n2 : Block 17 65 2 :=
  @merge 17 65 1 1 row17a65n1 row17a66n1

theorem row17a63n4 : Block 17 63 4 :=
  @merge 17 63 2 2 row17a63n2 row17a65n2

theorem s17a67u0 : After 17 67 0 16 :=
  after_end 67 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a67u0)

theorem row17a67n1 : Block 17 67 1 :=
  after_row 67 16 (by decide) s17a67u0

theorem s17a68u0 : After 17 68 0 16 :=
  after_end 68 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a68u0)

theorem row17a68n1 : Block 17 68 1 :=
  after_row 68 16 (by decide) s17a68u0

theorem row17a67n2 : Block 17 67 2 :=
  @merge 17 67 1 1 row17a67n1 row17a68n1

theorem s17a69u0 : After 17 69 0 16 :=
  after_end 69 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a69u0)

theorem row17a69n1 : Block 17 69 1 :=
  after_row 69 16 (by decide) s17a69u0

theorem s17a70u0 : After 17 70 0 16 :=
  after_end 70 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a70u0)

theorem row17a70n1 : Block 17 70 1 :=
  after_row 70 16 (by decide) s17a70u0

theorem s17a71u0 : After 17 71 0 16 :=
  after_end 71 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a71u0)

theorem row17a71n1 : Block 17 71 1 :=
  after_row 71 16 (by decide) s17a71u0

theorem row17a70n2 : Block 17 70 2 :=
  @merge 17 70 1 1 row17a70n1 row17a71n1

theorem row17a69n3 : Block 17 69 3 :=
  @merge 17 69 1 2 row17a69n1 row17a70n2

theorem row17a67n5 : Block 17 67 5 :=
  @merge 17 67 2 3 row17a67n2 row17a69n3

theorem row17a63n9 : Block 17 63 9 :=
  @merge 17 63 4 5 row17a63n4 row17a67n5

theorem row17a54n18 : Block 17 54 18 :=
  @merge 17 54 9 9 row17a54n9 row17a63n9

theorem row17a36n36 : Block 17 36 36 :=
  @merge 17 36 18 18 row17a36n18 row17a54n18

end PathPeriods.SearchBatch
