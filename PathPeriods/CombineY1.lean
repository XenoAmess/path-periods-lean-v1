module

public import PathPeriods.LightProof
public import PathPeriods.DataM21A44N90
public import PathPeriods.DataM21A134N90
public import PathPeriods.DataM21A224N71
public import PathPeriods.DataM22A46N65
public import PathPeriods.DataM22A111N65
public import PathPeriods.DataM22A176N65
public import PathPeriods.DataM22A241N65
public import PathPeriods.DataM22A306N3
public import PathPeriods.DataM23A48N65
public import PathPeriods.DataM23A113N65
public import PathPeriods.DataM23A178N65
public import PathPeriods.DataM23A243N65
public import PathPeriods.DataM23A308N15
public import PathPeriods.DataM24A50N65
public import PathPeriods.DataM24A115N65

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s21a44u0 : After 21 44 0 20 :=
  after_end 44 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a44u0)

theorem row21a44n1 : Block 21 44 1 :=
  after_row 44 20 (by decide) s21a44u0

theorem s21a45u0 : After 21 45 0 20 :=
  after_end 45 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a45u0)

theorem row21a45n1 : Block 21 45 1 :=
  after_row 45 20 (by decide) s21a45u0

theorem row21a44n2 : Block 21 44 2 :=
  @merge 21 44 1 1 row21a44n1 row21a45n1

theorem s21a46u0 : After 21 46 0 20 :=
  after_end 46 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a46u0)

theorem row21a46n1 : Block 21 46 1 :=
  after_row 46 20 (by decide) s21a46u0

theorem s21a47u0 : After 21 47 0 20 :=
  after_end 47 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a47u0)

theorem row21a47n1 : Block 21 47 1 :=
  after_row 47 20 (by decide) s21a47u0

theorem s21a48u0 : After 21 48 0 20 :=
  after_end 48 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a48u0)

theorem row21a48n1 : Block 21 48 1 :=
  after_row 48 20 (by decide) s21a48u0

theorem row21a47n2 : Block 21 47 2 :=
  @merge 21 47 1 1 row21a47n1 row21a48n1

theorem row21a46n3 : Block 21 46 3 :=
  @merge 21 46 1 2 row21a46n1 row21a47n2

theorem row21a44n5 : Block 21 44 5 :=
  @merge 21 44 2 3 row21a44n2 row21a46n3

theorem s21a49u0 : After 21 49 0 20 :=
  after_end 49 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a49u0)

theorem row21a49n1 : Block 21 49 1 :=
  after_row 49 20 (by decide) s21a49u0

theorem s21a50u0 : After 21 50 0 20 :=
  after_end 50 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a50u0)

theorem row21a50n1 : Block 21 50 1 :=
  after_row 50 20 (by decide) s21a50u0

theorem s21a51u0 : After 21 51 0 20 :=
  after_end 51 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a51u0)

theorem row21a51n1 : Block 21 51 1 :=
  after_row 51 20 (by decide) s21a51u0

theorem row21a50n2 : Block 21 50 2 :=
  @merge 21 50 1 1 row21a50n1 row21a51n1

theorem row21a49n3 : Block 21 49 3 :=
  @merge 21 49 1 2 row21a49n1 row21a50n2

theorem s21a52u0 : After 21 52 0 20 :=
  after_end 52 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a52u0)

theorem row21a52n1 : Block 21 52 1 :=
  after_row 52 20 (by decide) s21a52u0

theorem s21a53u0 : After 21 53 0 20 :=
  after_end 53 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a53u0)

theorem row21a53n1 : Block 21 53 1 :=
  after_row 53 20 (by decide) s21a53u0

theorem s21a54u0 : After 21 54 0 20 :=
  after_end 54 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a54u0)

theorem row21a54n1 : Block 21 54 1 :=
  after_row 54 20 (by decide) s21a54u0

theorem row21a53n2 : Block 21 53 2 :=
  @merge 21 53 1 1 row21a53n1 row21a54n1

theorem row21a52n3 : Block 21 52 3 :=
  @merge 21 52 1 2 row21a52n1 row21a53n2

theorem row21a49n6 : Block 21 49 6 :=
  @merge 21 49 3 3 row21a49n3 row21a52n3

theorem row21a44n11 : Block 21 44 11 :=
  @merge 21 44 5 6 row21a44n5 row21a49n6

theorem s21a55u0 : After 21 55 0 20 :=
  after_end 55 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a55u0)

theorem row21a55n1 : Block 21 55 1 :=
  after_row 55 20 (by decide) s21a55u0

theorem s21a56u0 : After 21 56 0 20 :=
  after_end 56 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a56u0)

theorem row21a56n1 : Block 21 56 1 :=
  after_row 56 20 (by decide) s21a56u0

theorem row21a55n2 : Block 21 55 2 :=
  @merge 21 55 1 1 row21a55n1 row21a56n1

theorem s21a57u0 : After 21 57 0 20 :=
  after_end 57 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a57u0)

theorem row21a57n1 : Block 21 57 1 :=
  after_row 57 20 (by decide) s21a57u0

theorem s21a58u0 : After 21 58 0 20 :=
  after_end 58 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a58u0)

theorem row21a58n1 : Block 21 58 1 :=
  after_row 58 20 (by decide) s21a58u0

theorem s21a59u0 : After 21 59 0 20 :=
  after_end 59 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a59u0)

theorem row21a59n1 : Block 21 59 1 :=
  after_row 59 20 (by decide) s21a59u0

theorem row21a58n2 : Block 21 58 2 :=
  @merge 21 58 1 1 row21a58n1 row21a59n1

theorem row21a57n3 : Block 21 57 3 :=
  @merge 21 57 1 2 row21a57n1 row21a58n2

theorem row21a55n5 : Block 21 55 5 :=
  @merge 21 55 2 3 row21a55n2 row21a57n3

theorem s21a60u0 : After 21 60 0 20 :=
  after_end 60 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a60u0)

theorem row21a60n1 : Block 21 60 1 :=
  after_row 60 20 (by decide) s21a60u0

theorem s21a61u0 : After 21 61 0 20 :=
  after_end 61 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a61u0)

theorem row21a61n1 : Block 21 61 1 :=
  after_row 61 20 (by decide) s21a61u0

theorem s21a62u0 : After 21 62 0 20 :=
  after_end 62 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a62u0)

theorem row21a62n1 : Block 21 62 1 :=
  after_row 62 20 (by decide) s21a62u0

theorem row21a61n2 : Block 21 61 2 :=
  @merge 21 61 1 1 row21a61n1 row21a62n1

theorem row21a60n3 : Block 21 60 3 :=
  @merge 21 60 1 2 row21a60n1 row21a61n2

theorem s21a63u0 : After 21 63 0 20 :=
  after_end 63 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a63u0)

theorem row21a63n1 : Block 21 63 1 :=
  after_row 63 20 (by decide) s21a63u0

theorem s21a64u0 : After 21 64 0 20 :=
  after_end 64 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a64u0)

theorem row21a64n1 : Block 21 64 1 :=
  after_row 64 20 (by decide) s21a64u0

theorem s21a65u0 : After 21 65 0 20 :=
  after_end 65 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a65u0)

theorem row21a65n1 : Block 21 65 1 :=
  after_row 65 20 (by decide) s21a65u0

theorem row21a64n2 : Block 21 64 2 :=
  @merge 21 64 1 1 row21a64n1 row21a65n1

theorem row21a63n3 : Block 21 63 3 :=
  @merge 21 63 1 2 row21a63n1 row21a64n2

theorem row21a60n6 : Block 21 60 6 :=
  @merge 21 60 3 3 row21a60n3 row21a63n3

theorem row21a55n11 : Block 21 55 11 :=
  @merge 21 55 5 6 row21a55n5 row21a60n6

theorem row21a44n22 : Block 21 44 22 :=
  @merge 21 44 11 11 row21a44n11 row21a55n11

theorem s21a66u0 : After 21 66 0 20 :=
  after_end 66 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a66u0)

theorem row21a66n1 : Block 21 66 1 :=
  after_row 66 20 (by decide) s21a66u0

theorem s21a67u0 : After 21 67 0 20 :=
  after_end 67 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a67u0)

theorem row21a67n1 : Block 21 67 1 :=
  after_row 67 20 (by decide) s21a67u0

theorem row21a66n2 : Block 21 66 2 :=
  @merge 21 66 1 1 row21a66n1 row21a67n1

theorem s21a68u0 : After 21 68 0 20 :=
  after_end 68 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a68u0)

theorem row21a68n1 : Block 21 68 1 :=
  after_row 68 20 (by decide) s21a68u0

theorem s21a69u0 : After 21 69 0 20 :=
  after_end 69 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a69u0)

theorem row21a69n1 : Block 21 69 1 :=
  after_row 69 20 (by decide) s21a69u0

theorem s21a70u0 : After 21 70 0 20 :=
  after_end 70 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a70u0)

theorem row21a70n1 : Block 21 70 1 :=
  after_row 70 20 (by decide) s21a70u0

theorem row21a69n2 : Block 21 69 2 :=
  @merge 21 69 1 1 row21a69n1 row21a70n1

theorem row21a68n3 : Block 21 68 3 :=
  @merge 21 68 1 2 row21a68n1 row21a69n2

theorem row21a66n5 : Block 21 66 5 :=
  @merge 21 66 2 3 row21a66n2 row21a68n3

theorem s21a71u0 : After 21 71 0 20 :=
  after_end 71 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a71u0)

theorem row21a71n1 : Block 21 71 1 :=
  after_row 71 20 (by decide) s21a71u0

theorem s21a72u0 : After 21 72 0 20 :=
  after_end 72 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a72u0)

theorem row21a72n1 : Block 21 72 1 :=
  after_row 72 20 (by decide) s21a72u0

theorem s21a73u0 : After 21 73 0 20 :=
  after_end 73 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a73u0)

theorem row21a73n1 : Block 21 73 1 :=
  after_row 73 20 (by decide) s21a73u0

theorem row21a72n2 : Block 21 72 2 :=
  @merge 21 72 1 1 row21a72n1 row21a73n1

theorem row21a71n3 : Block 21 71 3 :=
  @merge 21 71 1 2 row21a71n1 row21a72n2

theorem s21a74u0 : After 21 74 0 20 :=
  after_end 74 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a74u0)

theorem row21a74n1 : Block 21 74 1 :=
  after_row 74 20 (by decide) s21a74u0

theorem s21a75u0 : After 21 75 0 20 :=
  after_end 75 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a75u0)

theorem row21a75n1 : Block 21 75 1 :=
  after_row 75 20 (by decide) s21a75u0

theorem s21a76u0 : After 21 76 0 20 :=
  after_end 76 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a76u0)

theorem row21a76n1 : Block 21 76 1 :=
  after_row 76 20 (by decide) s21a76u0

theorem row21a75n2 : Block 21 75 2 :=
  @merge 21 75 1 1 row21a75n1 row21a76n1

theorem row21a74n3 : Block 21 74 3 :=
  @merge 21 74 1 2 row21a74n1 row21a75n2

theorem row21a71n6 : Block 21 71 6 :=
  @merge 21 71 3 3 row21a71n3 row21a74n3

theorem row21a66n11 : Block 21 66 11 :=
  @merge 21 66 5 6 row21a66n5 row21a71n6

theorem s21a77u0 : After 21 77 0 20 :=
  after_end 77 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a77u0)

theorem row21a77n1 : Block 21 77 1 :=
  after_row 77 20 (by decide) s21a77u0

theorem s21a78u0 : After 21 78 0 20 :=
  after_end 78 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a78u0)

theorem row21a78n1 : Block 21 78 1 :=
  after_row 78 20 (by decide) s21a78u0

theorem s21a79u0 : After 21 79 0 20 :=
  after_end 79 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a79u0)

theorem row21a79n1 : Block 21 79 1 :=
  after_row 79 20 (by decide) s21a79u0

theorem row21a78n2 : Block 21 78 2 :=
  @merge 21 78 1 1 row21a78n1 row21a79n1

theorem row21a77n3 : Block 21 77 3 :=
  @merge 21 77 1 2 row21a77n1 row21a78n2

theorem s21a80u0 : After 21 80 0 20 :=
  after_end 80 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a80u0)

theorem row21a80n1 : Block 21 80 1 :=
  after_row 80 20 (by decide) s21a80u0

theorem s21a81u0 : After 21 81 0 20 :=
  after_end 81 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a81u0)

theorem row21a81n1 : Block 21 81 1 :=
  after_row 81 20 (by decide) s21a81u0

theorem s21a82u0 : After 21 82 0 20 :=
  after_end 82 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a82u0)

theorem row21a82n1 : Block 21 82 1 :=
  after_row 82 20 (by decide) s21a82u0

theorem row21a81n2 : Block 21 81 2 :=
  @merge 21 81 1 1 row21a81n1 row21a82n1

theorem row21a80n3 : Block 21 80 3 :=
  @merge 21 80 1 2 row21a80n1 row21a81n2

theorem row21a77n6 : Block 21 77 6 :=
  @merge 21 77 3 3 row21a77n3 row21a80n3

theorem s21a83u0 : After 21 83 0 20 :=
  after_end 83 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a83u0)

theorem row21a83n1 : Block 21 83 1 :=
  after_row 83 20 (by decide) s21a83u0

theorem s21a84u0 : After 21 84 0 20 :=
  after_end 84 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a84u0)

theorem row21a84n1 : Block 21 84 1 :=
  after_row 84 20 (by decide) s21a84u0

theorem s21a85u0 : After 21 85 0 20 :=
  after_end 85 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a85u0)

theorem row21a85n1 : Block 21 85 1 :=
  after_row 85 20 (by decide) s21a85u0

theorem row21a84n2 : Block 21 84 2 :=
  @merge 21 84 1 1 row21a84n1 row21a85n1

theorem row21a83n3 : Block 21 83 3 :=
  @merge 21 83 1 2 row21a83n1 row21a84n2

theorem s21a86u0 : After 21 86 0 20 :=
  after_end 86 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a86u0)

theorem row21a86n1 : Block 21 86 1 :=
  after_row 86 20 (by decide) s21a86u0

theorem s21a87u0 : After 21 87 0 20 :=
  after_end 87 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a87u0)

theorem row21a87n1 : Block 21 87 1 :=
  after_row 87 20 (by decide) s21a87u0

theorem s21a88u0 : After 21 88 0 20 :=
  after_end 88 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a88u0)

theorem row21a88n1 : Block 21 88 1 :=
  after_row 88 20 (by decide) s21a88u0

theorem row21a87n2 : Block 21 87 2 :=
  @merge 21 87 1 1 row21a87n1 row21a88n1

theorem row21a86n3 : Block 21 86 3 :=
  @merge 21 86 1 2 row21a86n1 row21a87n2

theorem row21a83n6 : Block 21 83 6 :=
  @merge 21 83 3 3 row21a83n3 row21a86n3

theorem row21a77n12 : Block 21 77 12 :=
  @merge 21 77 6 6 row21a77n6 row21a83n6

theorem row21a66n23 : Block 21 66 23 :=
  @merge 21 66 11 12 row21a66n11 row21a77n12

theorem row21a44n45 : Block 21 44 45 :=
  @merge 21 44 22 23 row21a44n22 row21a66n23

theorem s21a89u0 : After 21 89 0 20 :=
  after_end 89 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a89u0)

theorem row21a89n1 : Block 21 89 1 :=
  after_row 89 20 (by decide) s21a89u0

theorem s21a90u0 : After 21 90 0 20 :=
  after_end 90 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a90u0)

theorem row21a90n1 : Block 21 90 1 :=
  after_row 90 20 (by decide) s21a90u0

theorem row21a89n2 : Block 21 89 2 :=
  @merge 21 89 1 1 row21a89n1 row21a90n1

theorem s21a91u0 : After 21 91 0 20 :=
  after_end 91 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a91u0)

theorem row21a91n1 : Block 21 91 1 :=
  after_row 91 20 (by decide) s21a91u0

theorem s21a92u0 : After 21 92 0 20 :=
  after_end 92 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a92u0)

theorem row21a92n1 : Block 21 92 1 :=
  after_row 92 20 (by decide) s21a92u0

theorem s21a93u0 : After 21 93 0 20 :=
  after_end 93 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a93u0)

theorem row21a93n1 : Block 21 93 1 :=
  after_row 93 20 (by decide) s21a93u0

theorem row21a92n2 : Block 21 92 2 :=
  @merge 21 92 1 1 row21a92n1 row21a93n1

theorem row21a91n3 : Block 21 91 3 :=
  @merge 21 91 1 2 row21a91n1 row21a92n2

theorem row21a89n5 : Block 21 89 5 :=
  @merge 21 89 2 3 row21a89n2 row21a91n3

theorem s21a94u0 : After 21 94 0 20 :=
  after_end 94 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a94u0)

theorem row21a94n1 : Block 21 94 1 :=
  after_row 94 20 (by decide) s21a94u0

theorem s21a95u0 : After 21 95 0 20 :=
  after_end 95 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a95u0)

theorem row21a95n1 : Block 21 95 1 :=
  after_row 95 20 (by decide) s21a95u0

theorem s21a96u0 : After 21 96 0 20 :=
  after_end 96 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a96u0)

theorem row21a96n1 : Block 21 96 1 :=
  after_row 96 20 (by decide) s21a96u0

theorem row21a95n2 : Block 21 95 2 :=
  @merge 21 95 1 1 row21a95n1 row21a96n1

theorem row21a94n3 : Block 21 94 3 :=
  @merge 21 94 1 2 row21a94n1 row21a95n2

theorem s21a97u0 : After 21 97 0 20 :=
  after_end 97 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a97u0)

theorem row21a97n1 : Block 21 97 1 :=
  after_row 97 20 (by decide) s21a97u0

theorem s21a98u0 : After 21 98 0 20 :=
  after_end 98 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a98u0)

theorem row21a98n1 : Block 21 98 1 :=
  after_row 98 20 (by decide) s21a98u0

theorem s21a99u0 : After 21 99 0 20 :=
  after_end 99 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a99u0)

theorem row21a99n1 : Block 21 99 1 :=
  after_row 99 20 (by decide) s21a99u0

theorem row21a98n2 : Block 21 98 2 :=
  @merge 21 98 1 1 row21a98n1 row21a99n1

theorem row21a97n3 : Block 21 97 3 :=
  @merge 21 97 1 2 row21a97n1 row21a98n2

theorem row21a94n6 : Block 21 94 6 :=
  @merge 21 94 3 3 row21a94n3 row21a97n3

theorem row21a89n11 : Block 21 89 11 :=
  @merge 21 89 5 6 row21a89n5 row21a94n6

theorem s21a100u0 : After 21 100 0 20 :=
  after_end 100 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a100u0)

theorem row21a100n1 : Block 21 100 1 :=
  after_row 100 20 (by decide) s21a100u0

theorem s21a101u0 : After 21 101 0 20 :=
  after_end 101 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a101u0)

theorem row21a101n1 : Block 21 101 1 :=
  after_row 101 20 (by decide) s21a101u0

theorem row21a100n2 : Block 21 100 2 :=
  @merge 21 100 1 1 row21a100n1 row21a101n1

theorem s21a102u0 : After 21 102 0 20 :=
  after_end 102 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a102u0)

theorem row21a102n1 : Block 21 102 1 :=
  after_row 102 20 (by decide) s21a102u0

theorem s21a103u0 : After 21 103 0 20 :=
  after_end 103 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a103u0)

theorem row21a103n1 : Block 21 103 1 :=
  after_row 103 20 (by decide) s21a103u0

theorem s21a104u0 : After 21 104 0 20 :=
  after_end 104 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a104u0)

theorem row21a104n1 : Block 21 104 1 :=
  after_row 104 20 (by decide) s21a104u0

theorem row21a103n2 : Block 21 103 2 :=
  @merge 21 103 1 1 row21a103n1 row21a104n1

theorem row21a102n3 : Block 21 102 3 :=
  @merge 21 102 1 2 row21a102n1 row21a103n2

theorem row21a100n5 : Block 21 100 5 :=
  @merge 21 100 2 3 row21a100n2 row21a102n3

theorem s21a105u0 : After 21 105 0 20 :=
  after_end 105 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a105u0)

theorem row21a105n1 : Block 21 105 1 :=
  after_row 105 20 (by decide) s21a105u0

theorem s21a106u0 : After 21 106 0 20 :=
  after_end 106 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a106u0)

theorem row21a106n1 : Block 21 106 1 :=
  after_row 106 20 (by decide) s21a106u0

theorem s21a107u0 : After 21 107 0 20 :=
  after_end 107 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a107u0)

theorem row21a107n1 : Block 21 107 1 :=
  after_row 107 20 (by decide) s21a107u0

theorem row21a106n2 : Block 21 106 2 :=
  @merge 21 106 1 1 row21a106n1 row21a107n1

theorem row21a105n3 : Block 21 105 3 :=
  @merge 21 105 1 2 row21a105n1 row21a106n2

theorem s21a108u0 : After 21 108 0 20 :=
  after_end 108 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a108u0)

theorem row21a108n1 : Block 21 108 1 :=
  after_row 108 20 (by decide) s21a108u0

theorem s21a109u0 : After 21 109 0 20 :=
  after_end 109 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a109u0)

theorem row21a109n1 : Block 21 109 1 :=
  after_row 109 20 (by decide) s21a109u0

theorem s21a110u0 : After 21 110 0 20 :=
  after_end 110 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a110u0)

theorem row21a110n1 : Block 21 110 1 :=
  after_row 110 20 (by decide) s21a110u0

theorem row21a109n2 : Block 21 109 2 :=
  @merge 21 109 1 1 row21a109n1 row21a110n1

theorem row21a108n3 : Block 21 108 3 :=
  @merge 21 108 1 2 row21a108n1 row21a109n2

theorem row21a105n6 : Block 21 105 6 :=
  @merge 21 105 3 3 row21a105n3 row21a108n3

theorem row21a100n11 : Block 21 100 11 :=
  @merge 21 100 5 6 row21a100n5 row21a105n6

theorem row21a89n22 : Block 21 89 22 :=
  @merge 21 89 11 11 row21a89n11 row21a100n11

theorem s21a111u0 : After 21 111 0 20 :=
  after_end 111 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a111u0)

theorem row21a111n1 : Block 21 111 1 :=
  after_row 111 20 (by decide) s21a111u0

theorem s21a112u0 : After 21 112 0 20 :=
  after_end 112 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a112u0)

theorem row21a112n1 : Block 21 112 1 :=
  after_row 112 20 (by decide) s21a112u0

theorem row21a111n2 : Block 21 111 2 :=
  @merge 21 111 1 1 row21a111n1 row21a112n1

theorem s21a113u0 : After 21 113 0 20 :=
  after_end 113 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a113u0)

theorem row21a113n1 : Block 21 113 1 :=
  after_row 113 20 (by decide) s21a113u0

theorem s21a114u0 : After 21 114 0 20 :=
  after_end 114 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a114u0)

theorem row21a114n1 : Block 21 114 1 :=
  after_row 114 20 (by decide) s21a114u0

theorem s21a115u0 : After 21 115 0 20 :=
  after_end 115 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a115u0)

theorem row21a115n1 : Block 21 115 1 :=
  after_row 115 20 (by decide) s21a115u0

theorem row21a114n2 : Block 21 114 2 :=
  @merge 21 114 1 1 row21a114n1 row21a115n1

theorem row21a113n3 : Block 21 113 3 :=
  @merge 21 113 1 2 row21a113n1 row21a114n2

theorem row21a111n5 : Block 21 111 5 :=
  @merge 21 111 2 3 row21a111n2 row21a113n3

theorem s21a116u0 : After 21 116 0 20 :=
  after_end 116 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a116u0)

theorem row21a116n1 : Block 21 116 1 :=
  after_row 116 20 (by decide) s21a116u0

theorem s21a117u0 : After 21 117 0 20 :=
  after_end 117 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a117u0)

theorem row21a117n1 : Block 21 117 1 :=
  after_row 117 20 (by decide) s21a117u0

theorem s21a118u0 : After 21 118 0 20 :=
  after_end 118 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a118u0)

theorem row21a118n1 : Block 21 118 1 :=
  after_row 118 20 (by decide) s21a118u0

theorem row21a117n2 : Block 21 117 2 :=
  @merge 21 117 1 1 row21a117n1 row21a118n1

theorem row21a116n3 : Block 21 116 3 :=
  @merge 21 116 1 2 row21a116n1 row21a117n2

theorem s21a119u0 : After 21 119 0 20 :=
  after_end 119 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a119u0)

theorem row21a119n1 : Block 21 119 1 :=
  after_row 119 20 (by decide) s21a119u0

theorem s21a120u0 : After 21 120 0 20 :=
  after_end 120 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a120u0)

theorem row21a120n1 : Block 21 120 1 :=
  after_row 120 20 (by decide) s21a120u0

theorem s21a121u0 : After 21 121 0 20 :=
  after_end 121 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a121u0)

theorem row21a121n1 : Block 21 121 1 :=
  after_row 121 20 (by decide) s21a121u0

theorem row21a120n2 : Block 21 120 2 :=
  @merge 21 120 1 1 row21a120n1 row21a121n1

theorem row21a119n3 : Block 21 119 3 :=
  @merge 21 119 1 2 row21a119n1 row21a120n2

theorem row21a116n6 : Block 21 116 6 :=
  @merge 21 116 3 3 row21a116n3 row21a119n3

theorem row21a111n11 : Block 21 111 11 :=
  @merge 21 111 5 6 row21a111n5 row21a116n6

theorem s21a122u0 : After 21 122 0 20 :=
  after_end 122 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a122u0)

theorem row21a122n1 : Block 21 122 1 :=
  after_row 122 20 (by decide) s21a122u0

theorem s21a123u0 : After 21 123 0 20 :=
  after_end 123 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a123u0)

theorem row21a123n1 : Block 21 123 1 :=
  after_row 123 20 (by decide) s21a123u0

theorem s21a124u0 : After 21 124 0 20 :=
  after_end 124 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a124u0)

theorem row21a124n1 : Block 21 124 1 :=
  after_row 124 20 (by decide) s21a124u0

theorem row21a123n2 : Block 21 123 2 :=
  @merge 21 123 1 1 row21a123n1 row21a124n1

theorem row21a122n3 : Block 21 122 3 :=
  @merge 21 122 1 2 row21a122n1 row21a123n2

theorem s21a125u0 : After 21 125 0 20 :=
  after_end 125 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a125u0)

theorem row21a125n1 : Block 21 125 1 :=
  after_row 125 20 (by decide) s21a125u0

theorem s21a126u0 : After 21 126 0 20 :=
  after_end 126 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a126u0)

theorem row21a126n1 : Block 21 126 1 :=
  after_row 126 20 (by decide) s21a126u0

theorem s21a127u0 : After 21 127 0 20 :=
  after_end 127 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a127u0)

theorem row21a127n1 : Block 21 127 1 :=
  after_row 127 20 (by decide) s21a127u0

theorem row21a126n2 : Block 21 126 2 :=
  @merge 21 126 1 1 row21a126n1 row21a127n1

theorem row21a125n3 : Block 21 125 3 :=
  @merge 21 125 1 2 row21a125n1 row21a126n2

theorem row21a122n6 : Block 21 122 6 :=
  @merge 21 122 3 3 row21a122n3 row21a125n3

theorem s21a128u0 : After 21 128 0 20 :=
  after_end 128 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a128u0)

theorem row21a128n1 : Block 21 128 1 :=
  after_row 128 20 (by decide) s21a128u0

theorem s21a129u0 : After 21 129 0 20 :=
  after_end 129 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a129u0)

theorem row21a129n1 : Block 21 129 1 :=
  after_row 129 20 (by decide) s21a129u0

theorem s21a130u0 : After 21 130 0 20 :=
  after_end 130 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a130u0)

theorem row21a130n1 : Block 21 130 1 :=
  after_row 130 20 (by decide) s21a130u0

theorem row21a129n2 : Block 21 129 2 :=
  @merge 21 129 1 1 row21a129n1 row21a130n1

theorem row21a128n3 : Block 21 128 3 :=
  @merge 21 128 1 2 row21a128n1 row21a129n2

theorem s21a131u0 : After 21 131 0 20 :=
  after_end 131 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a131u0)

theorem row21a131n1 : Block 21 131 1 :=
  after_row 131 20 (by decide) s21a131u0

theorem s21a132u0 : After 21 132 0 20 :=
  after_end 132 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a132u0)

theorem row21a132n1 : Block 21 132 1 :=
  after_row 132 20 (by decide) s21a132u0

theorem s21a133u0 : After 21 133 0 20 :=
  after_end 133 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a133u0)

theorem row21a133n1 : Block 21 133 1 :=
  after_row 133 20 (by decide) s21a133u0

theorem row21a132n2 : Block 21 132 2 :=
  @merge 21 132 1 1 row21a132n1 row21a133n1

theorem row21a131n3 : Block 21 131 3 :=
  @merge 21 131 1 2 row21a131n1 row21a132n2

theorem row21a128n6 : Block 21 128 6 :=
  @merge 21 128 3 3 row21a128n3 row21a131n3

theorem row21a122n12 : Block 21 122 12 :=
  @merge 21 122 6 6 row21a122n6 row21a128n6

theorem row21a111n23 : Block 21 111 23 :=
  @merge 21 111 11 12 row21a111n11 row21a122n12

theorem row21a89n45 : Block 21 89 45 :=
  @merge 21 89 22 23 row21a89n22 row21a111n23

theorem row21a44n90 : Block 21 44 90 :=
  @merge 21 44 45 45 row21a44n45 row21a89n45

theorem s21a134u0 : After 21 134 0 20 :=
  after_end 134 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a134u0)

theorem row21a134n1 : Block 21 134 1 :=
  after_row 134 20 (by decide) s21a134u0

theorem s21a135u0 : After 21 135 0 20 :=
  after_end 135 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a135u0)

theorem row21a135n1 : Block 21 135 1 :=
  after_row 135 20 (by decide) s21a135u0

theorem row21a134n2 : Block 21 134 2 :=
  @merge 21 134 1 1 row21a134n1 row21a135n1

theorem s21a136u0 : After 21 136 0 20 :=
  after_end 136 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a136u0)

theorem row21a136n1 : Block 21 136 1 :=
  after_row 136 20 (by decide) s21a136u0

theorem s21a137u0 : After 21 137 0 20 :=
  after_end 137 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a137u0)

theorem row21a137n1 : Block 21 137 1 :=
  after_row 137 20 (by decide) s21a137u0

theorem s21a138u0 : After 21 138 0 20 :=
  after_end 138 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a138u0)

theorem row21a138n1 : Block 21 138 1 :=
  after_row 138 20 (by decide) s21a138u0

theorem row21a137n2 : Block 21 137 2 :=
  @merge 21 137 1 1 row21a137n1 row21a138n1

theorem row21a136n3 : Block 21 136 3 :=
  @merge 21 136 1 2 row21a136n1 row21a137n2

theorem row21a134n5 : Block 21 134 5 :=
  @merge 21 134 2 3 row21a134n2 row21a136n3

theorem s21a139u0 : After 21 139 0 20 :=
  after_end 139 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a139u0)

theorem row21a139n1 : Block 21 139 1 :=
  after_row 139 20 (by decide) s21a139u0

theorem s21a140u0 : After 21 140 0 20 :=
  after_end 140 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a140u0)

theorem row21a140n1 : Block 21 140 1 :=
  after_row 140 20 (by decide) s21a140u0

theorem s21a141u0 : After 21 141 0 20 :=
  after_end 141 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a141u0)

theorem row21a141n1 : Block 21 141 1 :=
  after_row 141 20 (by decide) s21a141u0

theorem row21a140n2 : Block 21 140 2 :=
  @merge 21 140 1 1 row21a140n1 row21a141n1

theorem row21a139n3 : Block 21 139 3 :=
  @merge 21 139 1 2 row21a139n1 row21a140n2

theorem s21a142u0 : After 21 142 0 20 :=
  after_end 142 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a142u0)

theorem row21a142n1 : Block 21 142 1 :=
  after_row 142 20 (by decide) s21a142u0

theorem s21a143u0 : After 21 143 0 20 :=
  after_end 143 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a143u0)

theorem row21a143n1 : Block 21 143 1 :=
  after_row 143 20 (by decide) s21a143u0

theorem s21a144u0 : After 21 144 0 20 :=
  after_end 144 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a144u0)

theorem row21a144n1 : Block 21 144 1 :=
  after_row 144 20 (by decide) s21a144u0

theorem row21a143n2 : Block 21 143 2 :=
  @merge 21 143 1 1 row21a143n1 row21a144n1

theorem row21a142n3 : Block 21 142 3 :=
  @merge 21 142 1 2 row21a142n1 row21a143n2

theorem row21a139n6 : Block 21 139 6 :=
  @merge 21 139 3 3 row21a139n3 row21a142n3

theorem row21a134n11 : Block 21 134 11 :=
  @merge 21 134 5 6 row21a134n5 row21a139n6

theorem s21a145u0 : After 21 145 0 20 :=
  after_end 145 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a145u0)

theorem row21a145n1 : Block 21 145 1 :=
  after_row 145 20 (by decide) s21a145u0

theorem s21a146u0 : After 21 146 0 20 :=
  after_end 146 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a146u0)

theorem row21a146n1 : Block 21 146 1 :=
  after_row 146 20 (by decide) s21a146u0

theorem row21a145n2 : Block 21 145 2 :=
  @merge 21 145 1 1 row21a145n1 row21a146n1

theorem s21a147u0 : After 21 147 0 20 :=
  after_end 147 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a147u0)

theorem row21a147n1 : Block 21 147 1 :=
  after_row 147 20 (by decide) s21a147u0

theorem s21a148u0 : After 21 148 0 20 :=
  after_end 148 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a148u0)

theorem row21a148n1 : Block 21 148 1 :=
  after_row 148 20 (by decide) s21a148u0

theorem s21a149u0 : After 21 149 0 20 :=
  after_end 149 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a149u0)

theorem row21a149n1 : Block 21 149 1 :=
  after_row 149 20 (by decide) s21a149u0

theorem row21a148n2 : Block 21 148 2 :=
  @merge 21 148 1 1 row21a148n1 row21a149n1

theorem row21a147n3 : Block 21 147 3 :=
  @merge 21 147 1 2 row21a147n1 row21a148n2

theorem row21a145n5 : Block 21 145 5 :=
  @merge 21 145 2 3 row21a145n2 row21a147n3

theorem s21a150u0 : After 21 150 0 20 :=
  after_end 150 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a150u0)

theorem row21a150n1 : Block 21 150 1 :=
  after_row 150 20 (by decide) s21a150u0

theorem s21a151u0 : After 21 151 0 20 :=
  after_end 151 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a151u0)

theorem row21a151n1 : Block 21 151 1 :=
  after_row 151 20 (by decide) s21a151u0

theorem s21a152u0 : After 21 152 0 20 :=
  after_end 152 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a152u0)

theorem row21a152n1 : Block 21 152 1 :=
  after_row 152 20 (by decide) s21a152u0

theorem row21a151n2 : Block 21 151 2 :=
  @merge 21 151 1 1 row21a151n1 row21a152n1

theorem row21a150n3 : Block 21 150 3 :=
  @merge 21 150 1 2 row21a150n1 row21a151n2

theorem s21a153u0 : After 21 153 0 20 :=
  after_end 153 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a153u0)

theorem row21a153n1 : Block 21 153 1 :=
  after_row 153 20 (by decide) s21a153u0

theorem s21a154u0 : After 21 154 0 20 :=
  after_end 154 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a154u0)

theorem row21a154n1 : Block 21 154 1 :=
  after_row 154 20 (by decide) s21a154u0

theorem s21a155u0 : After 21 155 0 20 :=
  after_end 155 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a155u0)

theorem row21a155n1 : Block 21 155 1 :=
  after_row 155 20 (by decide) s21a155u0

theorem row21a154n2 : Block 21 154 2 :=
  @merge 21 154 1 1 row21a154n1 row21a155n1

theorem row21a153n3 : Block 21 153 3 :=
  @merge 21 153 1 2 row21a153n1 row21a154n2

theorem row21a150n6 : Block 21 150 6 :=
  @merge 21 150 3 3 row21a150n3 row21a153n3

theorem row21a145n11 : Block 21 145 11 :=
  @merge 21 145 5 6 row21a145n5 row21a150n6

theorem row21a134n22 : Block 21 134 22 :=
  @merge 21 134 11 11 row21a134n11 row21a145n11

theorem s21a156u0 : After 21 156 0 20 :=
  after_end 156 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a156u0)

theorem row21a156n1 : Block 21 156 1 :=
  after_row 156 20 (by decide) s21a156u0

theorem s21a157u0 : After 21 157 0 20 :=
  after_end 157 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a157u0)

theorem row21a157n1 : Block 21 157 1 :=
  after_row 157 20 (by decide) s21a157u0

theorem row21a156n2 : Block 21 156 2 :=
  @merge 21 156 1 1 row21a156n1 row21a157n1

theorem s21a158u0 : After 21 158 0 20 :=
  after_end 158 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a158u0)

theorem row21a158n1 : Block 21 158 1 :=
  after_row 158 20 (by decide) s21a158u0

theorem s21a159u0 : After 21 159 0 20 :=
  after_end 159 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a159u0)

theorem row21a159n1 : Block 21 159 1 :=
  after_row 159 20 (by decide) s21a159u0

theorem s21a160u0 : After 21 160 0 20 :=
  after_end 160 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a160u0)

theorem row21a160n1 : Block 21 160 1 :=
  after_row 160 20 (by decide) s21a160u0

theorem row21a159n2 : Block 21 159 2 :=
  @merge 21 159 1 1 row21a159n1 row21a160n1

theorem row21a158n3 : Block 21 158 3 :=
  @merge 21 158 1 2 row21a158n1 row21a159n2

theorem row21a156n5 : Block 21 156 5 :=
  @merge 21 156 2 3 row21a156n2 row21a158n3

theorem s21a161u0 : After 21 161 0 20 :=
  after_end 161 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a161u0)

theorem row21a161n1 : Block 21 161 1 :=
  after_row 161 20 (by decide) s21a161u0

theorem s21a162u0 : After 21 162 0 20 :=
  after_end 162 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a162u0)

theorem row21a162n1 : Block 21 162 1 :=
  after_row 162 20 (by decide) s21a162u0

theorem s21a163u0 : After 21 163 0 20 :=
  after_end 163 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a163u0)

theorem row21a163n1 : Block 21 163 1 :=
  after_row 163 20 (by decide) s21a163u0

theorem row21a162n2 : Block 21 162 2 :=
  @merge 21 162 1 1 row21a162n1 row21a163n1

theorem row21a161n3 : Block 21 161 3 :=
  @merge 21 161 1 2 row21a161n1 row21a162n2

theorem s21a164u0 : After 21 164 0 20 :=
  after_end 164 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a164u0)

theorem row21a164n1 : Block 21 164 1 :=
  after_row 164 20 (by decide) s21a164u0

theorem s21a165u0 : After 21 165 0 20 :=
  after_end 165 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a165u0)

theorem row21a165n1 : Block 21 165 1 :=
  after_row 165 20 (by decide) s21a165u0

theorem s21a166u0 : After 21 166 0 20 :=
  after_end 166 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a166u0)

theorem row21a166n1 : Block 21 166 1 :=
  after_row 166 20 (by decide) s21a166u0

theorem row21a165n2 : Block 21 165 2 :=
  @merge 21 165 1 1 row21a165n1 row21a166n1

theorem row21a164n3 : Block 21 164 3 :=
  @merge 21 164 1 2 row21a164n1 row21a165n2

theorem row21a161n6 : Block 21 161 6 :=
  @merge 21 161 3 3 row21a161n3 row21a164n3

theorem row21a156n11 : Block 21 156 11 :=
  @merge 21 156 5 6 row21a156n5 row21a161n6

theorem s21a167u0 : After 21 167 0 20 :=
  after_end 167 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a167u0)

theorem row21a167n1 : Block 21 167 1 :=
  after_row 167 20 (by decide) s21a167u0

theorem s21a168u0 : After 21 168 0 20 :=
  after_end 168 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a168u0)

theorem row21a168n1 : Block 21 168 1 :=
  after_row 168 20 (by decide) s21a168u0

theorem s21a169u0 : After 21 169 0 20 :=
  after_end 169 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a169u0)

theorem row21a169n1 : Block 21 169 1 :=
  after_row 169 20 (by decide) s21a169u0

theorem row21a168n2 : Block 21 168 2 :=
  @merge 21 168 1 1 row21a168n1 row21a169n1

theorem row21a167n3 : Block 21 167 3 :=
  @merge 21 167 1 2 row21a167n1 row21a168n2

theorem s21a170u0 : After 21 170 0 20 :=
  after_end 170 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a170u0)

theorem row21a170n1 : Block 21 170 1 :=
  after_row 170 20 (by decide) s21a170u0

theorem s21a171u0 : After 21 171 0 20 :=
  after_end 171 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a171u0)

theorem row21a171n1 : Block 21 171 1 :=
  after_row 171 20 (by decide) s21a171u0

theorem s21a172u0 : After 21 172 0 20 :=
  after_end 172 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a172u0)

theorem row21a172n1 : Block 21 172 1 :=
  after_row 172 20 (by decide) s21a172u0

theorem row21a171n2 : Block 21 171 2 :=
  @merge 21 171 1 1 row21a171n1 row21a172n1

theorem row21a170n3 : Block 21 170 3 :=
  @merge 21 170 1 2 row21a170n1 row21a171n2

theorem row21a167n6 : Block 21 167 6 :=
  @merge 21 167 3 3 row21a167n3 row21a170n3

theorem s21a173u0 : After 21 173 0 20 :=
  after_end 173 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a173u0)

theorem row21a173n1 : Block 21 173 1 :=
  after_row 173 20 (by decide) s21a173u0

theorem s21a174u0 : After 21 174 0 20 :=
  after_end 174 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a174u0)

theorem row21a174n1 : Block 21 174 1 :=
  after_row 174 20 (by decide) s21a174u0

theorem s21a175u0 : After 21 175 0 20 :=
  after_end 175 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a175u0)

theorem row21a175n1 : Block 21 175 1 :=
  after_row 175 20 (by decide) s21a175u0

theorem row21a174n2 : Block 21 174 2 :=
  @merge 21 174 1 1 row21a174n1 row21a175n1

theorem row21a173n3 : Block 21 173 3 :=
  @merge 21 173 1 2 row21a173n1 row21a174n2

theorem s21a176u0 : After 21 176 0 20 :=
  after_end 176 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a176u0)

theorem row21a176n1 : Block 21 176 1 :=
  after_row 176 20 (by decide) s21a176u0

theorem s21a177u0 : After 21 177 0 20 :=
  after_end 177 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a177u0)

theorem row21a177n1 : Block 21 177 1 :=
  after_row 177 20 (by decide) s21a177u0

theorem s21a178u0 : After 21 178 0 20 :=
  after_end 178 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a178u0)

theorem row21a178n1 : Block 21 178 1 :=
  after_row 178 20 (by decide) s21a178u0

theorem row21a177n2 : Block 21 177 2 :=
  @merge 21 177 1 1 row21a177n1 row21a178n1

theorem row21a176n3 : Block 21 176 3 :=
  @merge 21 176 1 2 row21a176n1 row21a177n2

theorem row21a173n6 : Block 21 173 6 :=
  @merge 21 173 3 3 row21a173n3 row21a176n3

theorem row21a167n12 : Block 21 167 12 :=
  @merge 21 167 6 6 row21a167n6 row21a173n6

theorem row21a156n23 : Block 21 156 23 :=
  @merge 21 156 11 12 row21a156n11 row21a167n12

theorem row21a134n45 : Block 21 134 45 :=
  @merge 21 134 22 23 row21a134n22 row21a156n23

theorem s21a179u0 : After 21 179 0 20 :=
  after_end 179 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a179u0)

theorem row21a179n1 : Block 21 179 1 :=
  after_row 179 20 (by decide) s21a179u0

theorem s21a180u0 : After 21 180 0 20 :=
  after_end 180 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a180u0)

theorem row21a180n1 : Block 21 180 1 :=
  after_row 180 20 (by decide) s21a180u0

theorem row21a179n2 : Block 21 179 2 :=
  @merge 21 179 1 1 row21a179n1 row21a180n1

theorem s21a181u0 : After 21 181 0 20 :=
  after_end 181 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a181u0)

theorem row21a181n1 : Block 21 181 1 :=
  after_row 181 20 (by decide) s21a181u0

theorem s21a182u0 : After 21 182 0 20 :=
  after_end 182 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a182u0)

theorem row21a182n1 : Block 21 182 1 :=
  after_row 182 20 (by decide) s21a182u0

theorem s21a183u0 : After 21 183 0 20 :=
  after_end 183 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a183u0)

theorem row21a183n1 : Block 21 183 1 :=
  after_row 183 20 (by decide) s21a183u0

theorem row21a182n2 : Block 21 182 2 :=
  @merge 21 182 1 1 row21a182n1 row21a183n1

theorem row21a181n3 : Block 21 181 3 :=
  @merge 21 181 1 2 row21a181n1 row21a182n2

theorem row21a179n5 : Block 21 179 5 :=
  @merge 21 179 2 3 row21a179n2 row21a181n3

theorem s21a184u0 : After 21 184 0 20 :=
  after_end 184 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a184u0)

theorem row21a184n1 : Block 21 184 1 :=
  after_row 184 20 (by decide) s21a184u0

theorem s21a185u0 : After 21 185 0 20 :=
  after_end 185 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a185u0)

theorem row21a185n1 : Block 21 185 1 :=
  after_row 185 20 (by decide) s21a185u0

theorem s21a186u0 : After 21 186 0 20 :=
  after_end 186 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a186u0)

theorem row21a186n1 : Block 21 186 1 :=
  after_row 186 20 (by decide) s21a186u0

theorem row21a185n2 : Block 21 185 2 :=
  @merge 21 185 1 1 row21a185n1 row21a186n1

theorem row21a184n3 : Block 21 184 3 :=
  @merge 21 184 1 2 row21a184n1 row21a185n2

theorem s21a187u0 : After 21 187 0 20 :=
  after_end 187 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a187u0)

theorem row21a187n1 : Block 21 187 1 :=
  after_row 187 20 (by decide) s21a187u0

theorem s21a188u0 : After 21 188 0 20 :=
  after_end 188 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a188u0)

theorem row21a188n1 : Block 21 188 1 :=
  after_row 188 20 (by decide) s21a188u0

theorem s21a189u0 : After 21 189 0 20 :=
  after_end 189 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a189u0)

theorem row21a189n1 : Block 21 189 1 :=
  after_row 189 20 (by decide) s21a189u0

theorem row21a188n2 : Block 21 188 2 :=
  @merge 21 188 1 1 row21a188n1 row21a189n1

theorem row21a187n3 : Block 21 187 3 :=
  @merge 21 187 1 2 row21a187n1 row21a188n2

theorem row21a184n6 : Block 21 184 6 :=
  @merge 21 184 3 3 row21a184n3 row21a187n3

theorem row21a179n11 : Block 21 179 11 :=
  @merge 21 179 5 6 row21a179n5 row21a184n6

theorem s21a190u0 : After 21 190 0 20 :=
  after_end 190 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a190u0)

theorem row21a190n1 : Block 21 190 1 :=
  after_row 190 20 (by decide) s21a190u0

theorem s21a191u0 : After 21 191 0 20 :=
  after_end 191 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a191u0)

theorem row21a191n1 : Block 21 191 1 :=
  after_row 191 20 (by decide) s21a191u0

theorem row21a190n2 : Block 21 190 2 :=
  @merge 21 190 1 1 row21a190n1 row21a191n1

theorem s21a192u0 : After 21 192 0 20 :=
  after_end 192 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a192u0)

theorem row21a192n1 : Block 21 192 1 :=
  after_row 192 20 (by decide) s21a192u0

theorem s21a193u0 : After 21 193 0 20 :=
  after_end 193 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a193u0)

theorem row21a193n1 : Block 21 193 1 :=
  after_row 193 20 (by decide) s21a193u0

theorem s21a194u0 : After 21 194 0 20 :=
  after_end 194 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a194u0)

theorem row21a194n1 : Block 21 194 1 :=
  after_row 194 20 (by decide) s21a194u0

theorem row21a193n2 : Block 21 193 2 :=
  @merge 21 193 1 1 row21a193n1 row21a194n1

theorem row21a192n3 : Block 21 192 3 :=
  @merge 21 192 1 2 row21a192n1 row21a193n2

theorem row21a190n5 : Block 21 190 5 :=
  @merge 21 190 2 3 row21a190n2 row21a192n3

theorem s21a195u0 : After 21 195 0 20 :=
  after_end 195 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a195u0)

theorem row21a195n1 : Block 21 195 1 :=
  after_row 195 20 (by decide) s21a195u0

theorem s21a196u0 : After 21 196 0 20 :=
  after_end 196 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a196u0)

theorem row21a196n1 : Block 21 196 1 :=
  after_row 196 20 (by decide) s21a196u0

theorem s21a197u0 : After 21 197 0 20 :=
  after_end 197 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a197u0)

theorem row21a197n1 : Block 21 197 1 :=
  after_row 197 20 (by decide) s21a197u0

theorem row21a196n2 : Block 21 196 2 :=
  @merge 21 196 1 1 row21a196n1 row21a197n1

theorem row21a195n3 : Block 21 195 3 :=
  @merge 21 195 1 2 row21a195n1 row21a196n2

theorem s21a198u0 : After 21 198 0 20 :=
  after_end 198 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a198u0)

theorem row21a198n1 : Block 21 198 1 :=
  after_row 198 20 (by decide) s21a198u0

theorem s21a199u0 : After 21 199 0 20 :=
  after_end 199 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a199u0)

theorem row21a199n1 : Block 21 199 1 :=
  after_row 199 20 (by decide) s21a199u0

theorem s21a200u0 : After 21 200 0 20 :=
  after_end 200 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a200u0)

theorem row21a200n1 : Block 21 200 1 :=
  after_row 200 20 (by decide) s21a200u0

theorem row21a199n2 : Block 21 199 2 :=
  @merge 21 199 1 1 row21a199n1 row21a200n1

theorem row21a198n3 : Block 21 198 3 :=
  @merge 21 198 1 2 row21a198n1 row21a199n2

theorem row21a195n6 : Block 21 195 6 :=
  @merge 21 195 3 3 row21a195n3 row21a198n3

theorem row21a190n11 : Block 21 190 11 :=
  @merge 21 190 5 6 row21a190n5 row21a195n6

theorem row21a179n22 : Block 21 179 22 :=
  @merge 21 179 11 11 row21a179n11 row21a190n11

theorem s21a201u0 : After 21 201 0 20 :=
  after_end 201 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a201u0)

theorem row21a201n1 : Block 21 201 1 :=
  after_row 201 20 (by decide) s21a201u0

theorem s21a202u0 : After 21 202 0 20 :=
  after_end 202 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a202u0)

theorem row21a202n1 : Block 21 202 1 :=
  after_row 202 20 (by decide) s21a202u0

theorem row21a201n2 : Block 21 201 2 :=
  @merge 21 201 1 1 row21a201n1 row21a202n1

theorem s21a203u0 : After 21 203 0 20 :=
  after_end 203 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a203u0)

theorem row21a203n1 : Block 21 203 1 :=
  after_row 203 20 (by decide) s21a203u0

theorem s21a204u0 : After 21 204 0 20 :=
  after_end 204 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a204u0)

theorem row21a204n1 : Block 21 204 1 :=
  after_row 204 20 (by decide) s21a204u0

theorem s21a205u0 : After 21 205 0 20 :=
  after_end 205 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a205u0)

theorem row21a205n1 : Block 21 205 1 :=
  after_row 205 20 (by decide) s21a205u0

theorem row21a204n2 : Block 21 204 2 :=
  @merge 21 204 1 1 row21a204n1 row21a205n1

theorem row21a203n3 : Block 21 203 3 :=
  @merge 21 203 1 2 row21a203n1 row21a204n2

theorem row21a201n5 : Block 21 201 5 :=
  @merge 21 201 2 3 row21a201n2 row21a203n3

theorem s21a206u0 : After 21 206 0 20 :=
  after_end 206 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a206u0)

theorem row21a206n1 : Block 21 206 1 :=
  after_row 206 20 (by decide) s21a206u0

theorem s21a207u0 : After 21 207 0 20 :=
  after_end 207 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a207u0)

theorem row21a207n1 : Block 21 207 1 :=
  after_row 207 20 (by decide) s21a207u0

theorem s21a208u0 : After 21 208 0 20 :=
  after_end 208 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a208u0)

theorem row21a208n1 : Block 21 208 1 :=
  after_row 208 20 (by decide) s21a208u0

theorem row21a207n2 : Block 21 207 2 :=
  @merge 21 207 1 1 row21a207n1 row21a208n1

theorem row21a206n3 : Block 21 206 3 :=
  @merge 21 206 1 2 row21a206n1 row21a207n2

theorem s21a209u0 : After 21 209 0 20 :=
  after_end 209 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a209u0)

theorem row21a209n1 : Block 21 209 1 :=
  after_row 209 20 (by decide) s21a209u0

theorem s21a210u0 : After 21 210 0 20 :=
  after_end 210 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a210u0)

theorem row21a210n1 : Block 21 210 1 :=
  after_row 210 20 (by decide) s21a210u0

theorem s21a211u0 : After 21 211 0 20 :=
  after_end 211 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a211u0)

theorem row21a211n1 : Block 21 211 1 :=
  after_row 211 20 (by decide) s21a211u0

theorem row21a210n2 : Block 21 210 2 :=
  @merge 21 210 1 1 row21a210n1 row21a211n1

theorem row21a209n3 : Block 21 209 3 :=
  @merge 21 209 1 2 row21a209n1 row21a210n2

theorem row21a206n6 : Block 21 206 6 :=
  @merge 21 206 3 3 row21a206n3 row21a209n3

theorem row21a201n11 : Block 21 201 11 :=
  @merge 21 201 5 6 row21a201n5 row21a206n6

theorem s21a212u0 : After 21 212 0 20 :=
  after_end 212 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a212u0)

theorem row21a212n1 : Block 21 212 1 :=
  after_row 212 20 (by decide) s21a212u0

theorem s21a213u0 : After 21 213 0 20 :=
  after_end 213 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a213u0)

theorem row21a213n1 : Block 21 213 1 :=
  after_row 213 20 (by decide) s21a213u0

theorem s21a214u0 : After 21 214 0 20 :=
  after_end 214 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a214u0)

theorem row21a214n1 : Block 21 214 1 :=
  after_row 214 20 (by decide) s21a214u0

theorem row21a213n2 : Block 21 213 2 :=
  @merge 21 213 1 1 row21a213n1 row21a214n1

theorem row21a212n3 : Block 21 212 3 :=
  @merge 21 212 1 2 row21a212n1 row21a213n2

theorem s21a215u0 : After 21 215 0 20 :=
  after_end 215 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a215u0)

theorem row21a215n1 : Block 21 215 1 :=
  after_row 215 20 (by decide) s21a215u0

theorem s21a216u0 : After 21 216 0 20 :=
  after_end 216 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a216u0)

theorem row21a216n1 : Block 21 216 1 :=
  after_row 216 20 (by decide) s21a216u0

theorem s21a217u0 : After 21 217 0 20 :=
  after_end 217 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a217u0)

theorem row21a217n1 : Block 21 217 1 :=
  after_row 217 20 (by decide) s21a217u0

theorem row21a216n2 : Block 21 216 2 :=
  @merge 21 216 1 1 row21a216n1 row21a217n1

theorem row21a215n3 : Block 21 215 3 :=
  @merge 21 215 1 2 row21a215n1 row21a216n2

theorem row21a212n6 : Block 21 212 6 :=
  @merge 21 212 3 3 row21a212n3 row21a215n3

theorem s21a218u0 : After 21 218 0 20 :=
  after_end 218 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a218u0)

theorem row21a218n1 : Block 21 218 1 :=
  after_row 218 20 (by decide) s21a218u0

theorem s21a219u0 : After 21 219 0 20 :=
  after_end 219 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a219u0)

theorem row21a219n1 : Block 21 219 1 :=
  after_row 219 20 (by decide) s21a219u0

theorem s21a220u0 : After 21 220 0 20 :=
  after_end 220 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a220u0)

theorem row21a220n1 : Block 21 220 1 :=
  after_row 220 20 (by decide) s21a220u0

theorem row21a219n2 : Block 21 219 2 :=
  @merge 21 219 1 1 row21a219n1 row21a220n1

theorem row21a218n3 : Block 21 218 3 :=
  @merge 21 218 1 2 row21a218n1 row21a219n2

theorem s21a221u0 : After 21 221 0 20 :=
  after_end 221 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a221u0)

theorem row21a221n1 : Block 21 221 1 :=
  after_row 221 20 (by decide) s21a221u0

theorem s21a222u0 : After 21 222 0 20 :=
  after_end 222 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a222u0)

theorem row21a222n1 : Block 21 222 1 :=
  after_row 222 20 (by decide) s21a222u0

theorem s21a223u0 : After 21 223 0 20 :=
  after_end 223 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a223u0)

theorem row21a223n1 : Block 21 223 1 :=
  after_row 223 20 (by decide) s21a223u0

theorem row21a222n2 : Block 21 222 2 :=
  @merge 21 222 1 1 row21a222n1 row21a223n1

theorem row21a221n3 : Block 21 221 3 :=
  @merge 21 221 1 2 row21a221n1 row21a222n2

theorem row21a218n6 : Block 21 218 6 :=
  @merge 21 218 3 3 row21a218n3 row21a221n3

theorem row21a212n12 : Block 21 212 12 :=
  @merge 21 212 6 6 row21a212n6 row21a218n6

theorem row21a201n23 : Block 21 201 23 :=
  @merge 21 201 11 12 row21a201n11 row21a212n12

theorem row21a179n45 : Block 21 179 45 :=
  @merge 21 179 22 23 row21a179n22 row21a201n23

theorem row21a134n90 : Block 21 134 90 :=
  @merge 21 134 45 45 row21a134n45 row21a179n45

theorem s21a224u0 : After 21 224 0 20 :=
  after_end 224 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a224u0)

theorem row21a224n1 : Block 21 224 1 :=
  after_row 224 20 (by decide) s21a224u0

theorem s21a225u0 : After 21 225 0 20 :=
  after_end 225 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a225u0)

theorem row21a225n1 : Block 21 225 1 :=
  after_row 225 20 (by decide) s21a225u0

theorem row21a224n2 : Block 21 224 2 :=
  @merge 21 224 1 1 row21a224n1 row21a225n1

theorem s21a226u0 : After 21 226 0 20 :=
  after_end 226 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a226u0)

theorem row21a226n1 : Block 21 226 1 :=
  after_row 226 20 (by decide) s21a226u0

theorem s21a227u0 : After 21 227 0 20 :=
  after_end 227 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a227u0)

theorem row21a227n1 : Block 21 227 1 :=
  after_row 227 20 (by decide) s21a227u0

theorem row21a226n2 : Block 21 226 2 :=
  @merge 21 226 1 1 row21a226n1 row21a227n1

theorem row21a224n4 : Block 21 224 4 :=
  @merge 21 224 2 2 row21a224n2 row21a226n2

theorem s21a228u0 : After 21 228 0 20 :=
  after_end 228 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a228u0)

theorem row21a228n1 : Block 21 228 1 :=
  after_row 228 20 (by decide) s21a228u0

theorem s21a229u0 : After 21 229 0 20 :=
  after_end 229 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a229u0)

theorem row21a229n1 : Block 21 229 1 :=
  after_row 229 20 (by decide) s21a229u0

theorem row21a228n2 : Block 21 228 2 :=
  @merge 21 228 1 1 row21a228n1 row21a229n1

theorem s21a230u0 : After 21 230 0 20 :=
  after_end 230 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a230u0)

theorem row21a230n1 : Block 21 230 1 :=
  after_row 230 20 (by decide) s21a230u0

theorem s21a231u0 : After 21 231 0 20 :=
  after_end 231 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a231u0)

theorem row21a231n1 : Block 21 231 1 :=
  after_row 231 20 (by decide) s21a231u0

theorem row21a230n2 : Block 21 230 2 :=
  @merge 21 230 1 1 row21a230n1 row21a231n1

theorem row21a228n4 : Block 21 228 4 :=
  @merge 21 228 2 2 row21a228n2 row21a230n2

theorem row21a224n8 : Block 21 224 8 :=
  @merge 21 224 4 4 row21a224n4 row21a228n4

theorem s21a232u0 : After 21 232 0 20 :=
  after_end 232 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a232u0)

theorem row21a232n1 : Block 21 232 1 :=
  after_row 232 20 (by decide) s21a232u0

theorem s21a233u0 : After 21 233 0 20 :=
  after_end 233 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a233u0)

theorem row21a233n1 : Block 21 233 1 :=
  after_row 233 20 (by decide) s21a233u0

theorem row21a232n2 : Block 21 232 2 :=
  @merge 21 232 1 1 row21a232n1 row21a233n1

theorem s21a234u0 : After 21 234 0 20 :=
  after_end 234 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a234u0)

theorem row21a234n1 : Block 21 234 1 :=
  after_row 234 20 (by decide) s21a234u0

theorem s21a235u0 : After 21 235 0 20 :=
  after_end 235 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a235u0)

theorem row21a235n1 : Block 21 235 1 :=
  after_row 235 20 (by decide) s21a235u0

theorem row21a234n2 : Block 21 234 2 :=
  @merge 21 234 1 1 row21a234n1 row21a235n1

theorem row21a232n4 : Block 21 232 4 :=
  @merge 21 232 2 2 row21a232n2 row21a234n2

theorem s21a236u0 : After 21 236 0 20 :=
  after_end 236 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a236u0)

theorem row21a236n1 : Block 21 236 1 :=
  after_row 236 20 (by decide) s21a236u0

theorem s21a237u0 : After 21 237 0 20 :=
  after_end 237 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a237u0)

theorem row21a237n1 : Block 21 237 1 :=
  after_row 237 20 (by decide) s21a237u0

theorem row21a236n2 : Block 21 236 2 :=
  @merge 21 236 1 1 row21a236n1 row21a237n1

theorem s21a238u0 : After 21 238 0 20 :=
  after_end 238 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a238u0)

theorem row21a238n1 : Block 21 238 1 :=
  after_row 238 20 (by decide) s21a238u0

theorem s21a239u0 : After 21 239 0 20 :=
  after_end 239 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a239u0)

theorem row21a239n1 : Block 21 239 1 :=
  after_row 239 20 (by decide) s21a239u0

theorem s21a240u0 : After 21 240 0 20 :=
  after_end 240 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a240u0)

theorem row21a240n1 : Block 21 240 1 :=
  after_row 240 20 (by decide) s21a240u0

theorem row21a239n2 : Block 21 239 2 :=
  @merge 21 239 1 1 row21a239n1 row21a240n1

theorem row21a238n3 : Block 21 238 3 :=
  @merge 21 238 1 2 row21a238n1 row21a239n2

theorem row21a236n5 : Block 21 236 5 :=
  @merge 21 236 2 3 row21a236n2 row21a238n3

theorem row21a232n9 : Block 21 232 9 :=
  @merge 21 232 4 5 row21a232n4 row21a236n5

theorem row21a224n17 : Block 21 224 17 :=
  @merge 21 224 8 9 row21a224n8 row21a232n9

theorem s21a241u0 : After 21 241 0 20 :=
  after_end 241 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a241u0)

theorem row21a241n1 : Block 21 241 1 :=
  after_row 241 20 (by decide) s21a241u0

theorem s21a242u0 : After 21 242 0 20 :=
  after_end 242 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a242u0)

theorem row21a242n1 : Block 21 242 1 :=
  after_row 242 20 (by decide) s21a242u0

theorem row21a241n2 : Block 21 241 2 :=
  @merge 21 241 1 1 row21a241n1 row21a242n1

theorem s21a243u0 : After 21 243 0 20 :=
  after_end 243 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a243u0)

theorem row21a243n1 : Block 21 243 1 :=
  after_row 243 20 (by decide) s21a243u0

theorem s21a244u0 : After 21 244 0 20 :=
  after_end 244 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a244u0)

theorem row21a244n1 : Block 21 244 1 :=
  after_row 244 20 (by decide) s21a244u0

theorem row21a243n2 : Block 21 243 2 :=
  @merge 21 243 1 1 row21a243n1 row21a244n1

theorem row21a241n4 : Block 21 241 4 :=
  @merge 21 241 2 2 row21a241n2 row21a243n2

theorem s21a245u0 : After 21 245 0 20 :=
  after_end 245 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a245u0)

theorem row21a245n1 : Block 21 245 1 :=
  after_row 245 20 (by decide) s21a245u0

theorem s21a246u0 : After 21 246 0 20 :=
  after_end 246 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a246u0)

theorem row21a246n1 : Block 21 246 1 :=
  after_row 246 20 (by decide) s21a246u0

theorem row21a245n2 : Block 21 245 2 :=
  @merge 21 245 1 1 row21a245n1 row21a246n1

theorem s21a247u0 : After 21 247 0 20 :=
  after_end 247 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a247u0)

theorem row21a247n1 : Block 21 247 1 :=
  after_row 247 20 (by decide) s21a247u0

theorem s21a248u0 : After 21 248 0 20 :=
  after_end 248 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a248u0)

theorem row21a248n1 : Block 21 248 1 :=
  after_row 248 20 (by decide) s21a248u0

theorem s21a249u0 : After 21 249 0 20 :=
  after_end 249 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a249u0)

theorem row21a249n1 : Block 21 249 1 :=
  after_row 249 20 (by decide) s21a249u0

theorem row21a248n2 : Block 21 248 2 :=
  @merge 21 248 1 1 row21a248n1 row21a249n1

theorem row21a247n3 : Block 21 247 3 :=
  @merge 21 247 1 2 row21a247n1 row21a248n2

theorem row21a245n5 : Block 21 245 5 :=
  @merge 21 245 2 3 row21a245n2 row21a247n3

theorem row21a241n9 : Block 21 241 9 :=
  @merge 21 241 4 5 row21a241n4 row21a245n5

theorem s21a250u0 : After 21 250 0 20 :=
  after_end 250 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a250u0)

theorem row21a250n1 : Block 21 250 1 :=
  after_row 250 20 (by decide) s21a250u0

theorem s21a251u0 : After 21 251 0 20 :=
  after_end 251 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a251u0)

theorem row21a251n1 : Block 21 251 1 :=
  after_row 251 20 (by decide) s21a251u0

theorem row21a250n2 : Block 21 250 2 :=
  @merge 21 250 1 1 row21a250n1 row21a251n1

theorem s21a252u0 : After 21 252 0 20 :=
  after_end 252 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a252u0)

theorem row21a252n1 : Block 21 252 1 :=
  after_row 252 20 (by decide) s21a252u0

theorem s21a253u0 : After 21 253 0 20 :=
  after_end 253 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a253u0)

theorem row21a253n1 : Block 21 253 1 :=
  after_row 253 20 (by decide) s21a253u0

theorem row21a252n2 : Block 21 252 2 :=
  @merge 21 252 1 1 row21a252n1 row21a253n1

theorem row21a250n4 : Block 21 250 4 :=
  @merge 21 250 2 2 row21a250n2 row21a252n2

theorem s21a254u0 : After 21 254 0 20 :=
  after_end 254 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a254u0)

theorem row21a254n1 : Block 21 254 1 :=
  after_row 254 20 (by decide) s21a254u0

theorem s21a255u0 : After 21 255 0 20 :=
  after_end 255 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a255u0)

theorem row21a255n1 : Block 21 255 1 :=
  after_row 255 20 (by decide) s21a255u0

theorem row21a254n2 : Block 21 254 2 :=
  @merge 21 254 1 1 row21a254n1 row21a255n1

theorem s21a256u0 : After 21 256 0 20 :=
  after_end 256 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a256u0)

theorem row21a256n1 : Block 21 256 1 :=
  after_row 256 20 (by decide) s21a256u0

theorem s21a257u0 : After 21 257 0 20 :=
  after_end 257 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a257u0)

theorem row21a257n1 : Block 21 257 1 :=
  after_row 257 20 (by decide) s21a257u0

theorem s21a258u0 : After 21 258 0 20 :=
  after_end 258 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a258u0)

theorem row21a258n1 : Block 21 258 1 :=
  after_row 258 20 (by decide) s21a258u0

theorem row21a257n2 : Block 21 257 2 :=
  @merge 21 257 1 1 row21a257n1 row21a258n1

theorem row21a256n3 : Block 21 256 3 :=
  @merge 21 256 1 2 row21a256n1 row21a257n2

theorem row21a254n5 : Block 21 254 5 :=
  @merge 21 254 2 3 row21a254n2 row21a256n3

theorem row21a250n9 : Block 21 250 9 :=
  @merge 21 250 4 5 row21a250n4 row21a254n5

theorem row21a241n18 : Block 21 241 18 :=
  @merge 21 241 9 9 row21a241n9 row21a250n9

theorem row21a224n35 : Block 21 224 35 :=
  @merge 21 224 17 18 row21a224n17 row21a241n18

theorem s21a259u0 : After 21 259 0 20 :=
  after_end 259 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a259u0)

theorem row21a259n1 : Block 21 259 1 :=
  after_row 259 20 (by decide) s21a259u0

theorem s21a260u0 : After 21 260 0 20 :=
  after_end 260 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a260u0)

theorem row21a260n1 : Block 21 260 1 :=
  after_row 260 20 (by decide) s21a260u0

theorem row21a259n2 : Block 21 259 2 :=
  @merge 21 259 1 1 row21a259n1 row21a260n1

theorem s21a261u0 : After 21 261 0 20 :=
  after_end 261 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a261u0)

theorem row21a261n1 : Block 21 261 1 :=
  after_row 261 20 (by decide) s21a261u0

theorem s21a262u0 : After 21 262 0 20 :=
  after_end 262 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a262u0)

theorem row21a262n1 : Block 21 262 1 :=
  after_row 262 20 (by decide) s21a262u0

theorem row21a261n2 : Block 21 261 2 :=
  @merge 21 261 1 1 row21a261n1 row21a262n1

theorem row21a259n4 : Block 21 259 4 :=
  @merge 21 259 2 2 row21a259n2 row21a261n2

theorem s21a263u0 : After 21 263 0 20 :=
  after_end 263 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a263u0)

theorem row21a263n1 : Block 21 263 1 :=
  after_row 263 20 (by decide) s21a263u0

theorem s21a264u0 : After 21 264 0 20 :=
  after_end 264 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a264u0)

theorem row21a264n1 : Block 21 264 1 :=
  after_row 264 20 (by decide) s21a264u0

theorem row21a263n2 : Block 21 263 2 :=
  @merge 21 263 1 1 row21a263n1 row21a264n1

theorem s21a265u0 : After 21 265 0 20 :=
  after_end 265 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a265u0)

theorem row21a265n1 : Block 21 265 1 :=
  after_row 265 20 (by decide) s21a265u0

theorem s21a266u0 : After 21 266 0 20 :=
  after_end 266 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a266u0)

theorem row21a266n1 : Block 21 266 1 :=
  after_row 266 20 (by decide) s21a266u0

theorem s21a267u0 : After 21 267 0 20 :=
  after_end 267 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a267u0)

theorem row21a267n1 : Block 21 267 1 :=
  after_row 267 20 (by decide) s21a267u0

theorem row21a266n2 : Block 21 266 2 :=
  @merge 21 266 1 1 row21a266n1 row21a267n1

theorem row21a265n3 : Block 21 265 3 :=
  @merge 21 265 1 2 row21a265n1 row21a266n2

theorem row21a263n5 : Block 21 263 5 :=
  @merge 21 263 2 3 row21a263n2 row21a265n3

theorem row21a259n9 : Block 21 259 9 :=
  @merge 21 259 4 5 row21a259n4 row21a263n5

theorem s21a268u0 : After 21 268 0 20 :=
  after_end 268 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a268u0)

theorem row21a268n1 : Block 21 268 1 :=
  after_row 268 20 (by decide) s21a268u0

theorem s21a269u0 : After 21 269 0 20 :=
  after_end 269 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a269u0)

theorem row21a269n1 : Block 21 269 1 :=
  after_row 269 20 (by decide) s21a269u0

theorem row21a268n2 : Block 21 268 2 :=
  @merge 21 268 1 1 row21a268n1 row21a269n1

theorem s21a270u0 : After 21 270 0 20 :=
  after_end 270 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a270u0)

theorem row21a270n1 : Block 21 270 1 :=
  after_row 270 20 (by decide) s21a270u0

theorem s21a271u0 : After 21 271 0 20 :=
  after_end 271 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a271u0)

theorem row21a271n1 : Block 21 271 1 :=
  after_row 271 20 (by decide) s21a271u0

theorem row21a270n2 : Block 21 270 2 :=
  @merge 21 270 1 1 row21a270n1 row21a271n1

theorem row21a268n4 : Block 21 268 4 :=
  @merge 21 268 2 2 row21a268n2 row21a270n2

theorem s21a272u0 : After 21 272 0 20 :=
  after_end 272 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a272u0)

theorem row21a272n1 : Block 21 272 1 :=
  after_row 272 20 (by decide) s21a272u0

theorem s21a273u0 : After 21 273 0 20 :=
  after_end 273 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a273u0)

theorem row21a273n1 : Block 21 273 1 :=
  after_row 273 20 (by decide) s21a273u0

theorem row21a272n2 : Block 21 272 2 :=
  @merge 21 272 1 1 row21a272n1 row21a273n1

theorem s21a274u0 : After 21 274 0 20 :=
  after_end 274 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a274u0)

theorem row21a274n1 : Block 21 274 1 :=
  after_row 274 20 (by decide) s21a274u0

theorem s21a275u0 : After 21 275 0 20 :=
  after_end 275 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a275u0)

theorem row21a275n1 : Block 21 275 1 :=
  after_row 275 20 (by decide) s21a275u0

theorem s21a276u0 : After 21 276 0 20 :=
  after_end 276 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a276u0)

theorem row21a276n1 : Block 21 276 1 :=
  after_row 276 20 (by decide) s21a276u0

theorem row21a275n2 : Block 21 275 2 :=
  @merge 21 275 1 1 row21a275n1 row21a276n1

theorem row21a274n3 : Block 21 274 3 :=
  @merge 21 274 1 2 row21a274n1 row21a275n2

theorem row21a272n5 : Block 21 272 5 :=
  @merge 21 272 2 3 row21a272n2 row21a274n3

theorem row21a268n9 : Block 21 268 9 :=
  @merge 21 268 4 5 row21a268n4 row21a272n5

theorem row21a259n18 : Block 21 259 18 :=
  @merge 21 259 9 9 row21a259n9 row21a268n9

theorem s21a277u0 : After 21 277 0 20 :=
  after_end 277 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a277u0)

theorem row21a277n1 : Block 21 277 1 :=
  after_row 277 20 (by decide) s21a277u0

theorem s21a278u0 : After 21 278 0 20 :=
  after_end 278 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a278u0)

theorem row21a278n1 : Block 21 278 1 :=
  after_row 278 20 (by decide) s21a278u0

theorem row21a277n2 : Block 21 277 2 :=
  @merge 21 277 1 1 row21a277n1 row21a278n1

theorem s21a279u0 : After 21 279 0 20 :=
  after_end 279 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a279u0)

theorem row21a279n1 : Block 21 279 1 :=
  after_row 279 20 (by decide) s21a279u0

theorem s21a280u0 : After 21 280 0 20 :=
  after_end 280 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a280u0)

theorem row21a280n1 : Block 21 280 1 :=
  after_row 280 20 (by decide) s21a280u0

theorem row21a279n2 : Block 21 279 2 :=
  @merge 21 279 1 1 row21a279n1 row21a280n1

theorem row21a277n4 : Block 21 277 4 :=
  @merge 21 277 2 2 row21a277n2 row21a279n2

theorem s21a281u0 : After 21 281 0 20 :=
  after_end 281 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a281u0)

theorem row21a281n1 : Block 21 281 1 :=
  after_row 281 20 (by decide) s21a281u0

theorem s21a282u0 : After 21 282 0 20 :=
  after_end 282 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a282u0)

theorem row21a282n1 : Block 21 282 1 :=
  after_row 282 20 (by decide) s21a282u0

theorem row21a281n2 : Block 21 281 2 :=
  @merge 21 281 1 1 row21a281n1 row21a282n1

theorem s21a283u0 : After 21 283 0 20 :=
  after_end 283 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a283u0)

theorem row21a283n1 : Block 21 283 1 :=
  after_row 283 20 (by decide) s21a283u0

theorem s21a284u0 : After 21 284 0 20 :=
  after_end 284 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a284u0)

theorem row21a284n1 : Block 21 284 1 :=
  after_row 284 20 (by decide) s21a284u0

theorem s21a285u0 : After 21 285 0 20 :=
  after_end 285 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a285u0)

theorem row21a285n1 : Block 21 285 1 :=
  after_row 285 20 (by decide) s21a285u0

theorem row21a284n2 : Block 21 284 2 :=
  @merge 21 284 1 1 row21a284n1 row21a285n1

theorem row21a283n3 : Block 21 283 3 :=
  @merge 21 283 1 2 row21a283n1 row21a284n2

theorem row21a281n5 : Block 21 281 5 :=
  @merge 21 281 2 3 row21a281n2 row21a283n3

theorem row21a277n9 : Block 21 277 9 :=
  @merge 21 277 4 5 row21a277n4 row21a281n5

theorem s21a286u0 : After 21 286 0 20 :=
  after_end 286 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a286u0)

theorem row21a286n1 : Block 21 286 1 :=
  after_row 286 20 (by decide) s21a286u0

theorem s21a287u0 : After 21 287 0 20 :=
  after_end 287 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a287u0)

theorem row21a287n1 : Block 21 287 1 :=
  after_row 287 20 (by decide) s21a287u0

theorem row21a286n2 : Block 21 286 2 :=
  @merge 21 286 1 1 row21a286n1 row21a287n1

theorem s21a288u0 : After 21 288 0 20 :=
  after_end 288 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a288u0)

theorem row21a288n1 : Block 21 288 1 :=
  after_row 288 20 (by decide) s21a288u0

theorem s21a289u0 : After 21 289 0 20 :=
  after_end 289 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a289u0)

theorem row21a289n1 : Block 21 289 1 :=
  after_row 289 20 (by decide) s21a289u0

theorem row21a288n2 : Block 21 288 2 :=
  @merge 21 288 1 1 row21a288n1 row21a289n1

theorem row21a286n4 : Block 21 286 4 :=
  @merge 21 286 2 2 row21a286n2 row21a288n2

theorem s21a290u0 : After 21 290 0 20 :=
  after_end 290 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a290u0)

theorem row21a290n1 : Block 21 290 1 :=
  after_row 290 20 (by decide) s21a290u0

theorem s21a291u0 : After 21 291 0 20 :=
  after_end 291 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a291u0)

theorem row21a291n1 : Block 21 291 1 :=
  after_row 291 20 (by decide) s21a291u0

theorem row21a290n2 : Block 21 290 2 :=
  @merge 21 290 1 1 row21a290n1 row21a291n1

theorem s21a292u0 : After 21 292 0 20 :=
  after_end 292 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a292u0)

theorem row21a292n1 : Block 21 292 1 :=
  after_row 292 20 (by decide) s21a292u0

theorem s21a293u0 : After 21 293 0 20 :=
  after_end 293 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a293u0)

theorem row21a293n1 : Block 21 293 1 :=
  after_row 293 20 (by decide) s21a293u0

theorem s21a294u0 : After 21 294 0 20 :=
  after_end 294 0 20 (by decide) (by decide) (Light.liftFew Light.cs21a294u0)

theorem row21a294n1 : Block 21 294 1 :=
  after_row 294 20 (by decide) s21a294u0

theorem row21a293n2 : Block 21 293 2 :=
  @merge 21 293 1 1 row21a293n1 row21a294n1

theorem row21a292n3 : Block 21 292 3 :=
  @merge 21 292 1 2 row21a292n1 row21a293n2

theorem row21a290n5 : Block 21 290 5 :=
  @merge 21 290 2 3 row21a290n2 row21a292n3

theorem row21a286n9 : Block 21 286 9 :=
  @merge 21 286 4 5 row21a286n4 row21a290n5

theorem row21a277n18 : Block 21 277 18 :=
  @merge 21 277 9 9 row21a277n9 row21a286n9

theorem row21a259n36 : Block 21 259 36 :=
  @merge 21 259 18 18 row21a259n18 row21a277n18

theorem row21a224n71 : Block 21 224 71 :=
  @merge 21 224 35 36 row21a224n35 row21a259n36

theorem row21a134n161 : Block 21 134 161 :=
  @merge 21 134 90 71 row21a134n90 row21a224n71

theorem row21a44n251 : Block 21 44 251 :=
  @merge 21 44 90 161 row21a44n90 row21a134n161

theorem s22a46u0 : After 22 46 0 21 :=
  after_end 46 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a46u0)

theorem row22a46n1 : Block 22 46 1 :=
  after_row 46 21 (by decide) s22a46u0

theorem s22a47u0 : After 22 47 0 21 :=
  after_end 47 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a47u0)

theorem row22a47n1 : Block 22 47 1 :=
  after_row 47 21 (by decide) s22a47u0

theorem row22a46n2 : Block 22 46 2 :=
  @merge 22 46 1 1 row22a46n1 row22a47n1

theorem s22a48u0 : After 22 48 0 21 :=
  after_end 48 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a48u0)

theorem row22a48n1 : Block 22 48 1 :=
  after_row 48 21 (by decide) s22a48u0

theorem s22a49u0 : After 22 49 0 21 :=
  after_end 49 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a49u0)

theorem row22a49n1 : Block 22 49 1 :=
  after_row 49 21 (by decide) s22a49u0

theorem row22a48n2 : Block 22 48 2 :=
  @merge 22 48 1 1 row22a48n1 row22a49n1

theorem row22a46n4 : Block 22 46 4 :=
  @merge 22 46 2 2 row22a46n2 row22a48n2

theorem s22a50u0 : After 22 50 0 21 :=
  after_end 50 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a50u0)

theorem row22a50n1 : Block 22 50 1 :=
  after_row 50 21 (by decide) s22a50u0

theorem s22a51u0 : After 22 51 0 21 :=
  after_end 51 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a51u0)

theorem row22a51n1 : Block 22 51 1 :=
  after_row 51 21 (by decide) s22a51u0

theorem row22a50n2 : Block 22 50 2 :=
  @merge 22 50 1 1 row22a50n1 row22a51n1

theorem s22a52u0 : After 22 52 0 21 :=
  after_end 52 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a52u0)

theorem row22a52n1 : Block 22 52 1 :=
  after_row 52 21 (by decide) s22a52u0

theorem s22a53u0 : After 22 53 0 21 :=
  after_end 53 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a53u0)

theorem row22a53n1 : Block 22 53 1 :=
  after_row 53 21 (by decide) s22a53u0

theorem row22a52n2 : Block 22 52 2 :=
  @merge 22 52 1 1 row22a52n1 row22a53n1

theorem row22a50n4 : Block 22 50 4 :=
  @merge 22 50 2 2 row22a50n2 row22a52n2

theorem row22a46n8 : Block 22 46 8 :=
  @merge 22 46 4 4 row22a46n4 row22a50n4

theorem s22a54u0 : After 22 54 0 21 :=
  after_end 54 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a54u0)

theorem row22a54n1 : Block 22 54 1 :=
  after_row 54 21 (by decide) s22a54u0

theorem s22a55u0 : After 22 55 0 21 :=
  after_end 55 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a55u0)

theorem row22a55n1 : Block 22 55 1 :=
  after_row 55 21 (by decide) s22a55u0

theorem row22a54n2 : Block 22 54 2 :=
  @merge 22 54 1 1 row22a54n1 row22a55n1

theorem s22a56u0 : After 22 56 0 21 :=
  after_end 56 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a56u0)

theorem row22a56n1 : Block 22 56 1 :=
  after_row 56 21 (by decide) s22a56u0

theorem s22a57u0 : After 22 57 0 21 :=
  after_end 57 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a57u0)

theorem row22a57n1 : Block 22 57 1 :=
  after_row 57 21 (by decide) s22a57u0

theorem row22a56n2 : Block 22 56 2 :=
  @merge 22 56 1 1 row22a56n1 row22a57n1

theorem row22a54n4 : Block 22 54 4 :=
  @merge 22 54 2 2 row22a54n2 row22a56n2

theorem s22a58u0 : After 22 58 0 21 :=
  after_end 58 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a58u0)

theorem row22a58n1 : Block 22 58 1 :=
  after_row 58 21 (by decide) s22a58u0

theorem s22a59u0 : After 22 59 0 21 :=
  after_end 59 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a59u0)

theorem row22a59n1 : Block 22 59 1 :=
  after_row 59 21 (by decide) s22a59u0

theorem row22a58n2 : Block 22 58 2 :=
  @merge 22 58 1 1 row22a58n1 row22a59n1

theorem s22a60u0 : After 22 60 0 21 :=
  after_end 60 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a60u0)

theorem row22a60n1 : Block 22 60 1 :=
  after_row 60 21 (by decide) s22a60u0

theorem s22a61u0 : After 22 61 0 21 :=
  after_end 61 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a61u0)

theorem row22a61n1 : Block 22 61 1 :=
  after_row 61 21 (by decide) s22a61u0

theorem row22a60n2 : Block 22 60 2 :=
  @merge 22 60 1 1 row22a60n1 row22a61n1

theorem row22a58n4 : Block 22 58 4 :=
  @merge 22 58 2 2 row22a58n2 row22a60n2

theorem row22a54n8 : Block 22 54 8 :=
  @merge 22 54 4 4 row22a54n4 row22a58n4

theorem row22a46n16 : Block 22 46 16 :=
  @merge 22 46 8 8 row22a46n8 row22a54n8

theorem s22a62u0 : After 22 62 0 21 :=
  after_end 62 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a62u0)

theorem row22a62n1 : Block 22 62 1 :=
  after_row 62 21 (by decide) s22a62u0

theorem s22a63u0 : After 22 63 0 21 :=
  after_end 63 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a63u0)

theorem row22a63n1 : Block 22 63 1 :=
  after_row 63 21 (by decide) s22a63u0

theorem row22a62n2 : Block 22 62 2 :=
  @merge 22 62 1 1 row22a62n1 row22a63n1

theorem s22a64u0 : After 22 64 0 21 :=
  after_end 64 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a64u0)

theorem row22a64n1 : Block 22 64 1 :=
  after_row 64 21 (by decide) s22a64u0

theorem s22a65u0 : After 22 65 0 21 :=
  after_end 65 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a65u0)

theorem row22a65n1 : Block 22 65 1 :=
  after_row 65 21 (by decide) s22a65u0

theorem row22a64n2 : Block 22 64 2 :=
  @merge 22 64 1 1 row22a64n1 row22a65n1

theorem row22a62n4 : Block 22 62 4 :=
  @merge 22 62 2 2 row22a62n2 row22a64n2

theorem s22a66u0 : After 22 66 0 21 :=
  after_end 66 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a66u0)

theorem row22a66n1 : Block 22 66 1 :=
  after_row 66 21 (by decide) s22a66u0

theorem s22a67u0 : After 22 67 0 21 :=
  after_end 67 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a67u0)

theorem row22a67n1 : Block 22 67 1 :=
  after_row 67 21 (by decide) s22a67u0

theorem row22a66n2 : Block 22 66 2 :=
  @merge 22 66 1 1 row22a66n1 row22a67n1

theorem s22a68u0 : After 22 68 0 21 :=
  after_end 68 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a68u0)

theorem row22a68n1 : Block 22 68 1 :=
  after_row 68 21 (by decide) s22a68u0

theorem s22a69u0 : After 22 69 0 21 :=
  after_end 69 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a69u0)

theorem row22a69n1 : Block 22 69 1 :=
  after_row 69 21 (by decide) s22a69u0

theorem row22a68n2 : Block 22 68 2 :=
  @merge 22 68 1 1 row22a68n1 row22a69n1

theorem row22a66n4 : Block 22 66 4 :=
  @merge 22 66 2 2 row22a66n2 row22a68n2

theorem row22a62n8 : Block 22 62 8 :=
  @merge 22 62 4 4 row22a62n4 row22a66n4

theorem s22a70u0 : After 22 70 0 21 :=
  after_end 70 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a70u0)

theorem row22a70n1 : Block 22 70 1 :=
  after_row 70 21 (by decide) s22a70u0

theorem s22a71u0 : After 22 71 0 21 :=
  after_end 71 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a71u0)

theorem row22a71n1 : Block 22 71 1 :=
  after_row 71 21 (by decide) s22a71u0

theorem row22a70n2 : Block 22 70 2 :=
  @merge 22 70 1 1 row22a70n1 row22a71n1

theorem s22a72u0 : After 22 72 0 21 :=
  after_end 72 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a72u0)

theorem row22a72n1 : Block 22 72 1 :=
  after_row 72 21 (by decide) s22a72u0

theorem s22a73u0 : After 22 73 0 21 :=
  after_end 73 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a73u0)

theorem row22a73n1 : Block 22 73 1 :=
  after_row 73 21 (by decide) s22a73u0

theorem row22a72n2 : Block 22 72 2 :=
  @merge 22 72 1 1 row22a72n1 row22a73n1

theorem row22a70n4 : Block 22 70 4 :=
  @merge 22 70 2 2 row22a70n2 row22a72n2

theorem s22a74u0 : After 22 74 0 21 :=
  after_end 74 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a74u0)

theorem row22a74n1 : Block 22 74 1 :=
  after_row 74 21 (by decide) s22a74u0

theorem s22a75u0 : After 22 75 0 21 :=
  after_end 75 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a75u0)

theorem row22a75n1 : Block 22 75 1 :=
  after_row 75 21 (by decide) s22a75u0

theorem row22a74n2 : Block 22 74 2 :=
  @merge 22 74 1 1 row22a74n1 row22a75n1

theorem s22a76u0 : After 22 76 0 21 :=
  after_end 76 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a76u0)

theorem row22a76n1 : Block 22 76 1 :=
  after_row 76 21 (by decide) s22a76u0

theorem s22a77u0 : After 22 77 0 21 :=
  after_end 77 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a77u0)

theorem row22a77n1 : Block 22 77 1 :=
  after_row 77 21 (by decide) s22a77u0

theorem row22a76n2 : Block 22 76 2 :=
  @merge 22 76 1 1 row22a76n1 row22a77n1

theorem row22a74n4 : Block 22 74 4 :=
  @merge 22 74 2 2 row22a74n2 row22a76n2

theorem row22a70n8 : Block 22 70 8 :=
  @merge 22 70 4 4 row22a70n4 row22a74n4

theorem row22a62n16 : Block 22 62 16 :=
  @merge 22 62 8 8 row22a62n8 row22a70n8

theorem row22a46n32 : Block 22 46 32 :=
  @merge 22 46 16 16 row22a46n16 row22a62n16

theorem s22a78u0 : After 22 78 0 21 :=
  after_end 78 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a78u0)

theorem row22a78n1 : Block 22 78 1 :=
  after_row 78 21 (by decide) s22a78u0

theorem s22a79u0 : After 22 79 0 21 :=
  after_end 79 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a79u0)

theorem row22a79n1 : Block 22 79 1 :=
  after_row 79 21 (by decide) s22a79u0

theorem row22a78n2 : Block 22 78 2 :=
  @merge 22 78 1 1 row22a78n1 row22a79n1

theorem s22a80u0 : After 22 80 0 21 :=
  after_end 80 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a80u0)

theorem row22a80n1 : Block 22 80 1 :=
  after_row 80 21 (by decide) s22a80u0

theorem s22a81u0 : After 22 81 0 21 :=
  after_end 81 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a81u0)

theorem row22a81n1 : Block 22 81 1 :=
  after_row 81 21 (by decide) s22a81u0

theorem row22a80n2 : Block 22 80 2 :=
  @merge 22 80 1 1 row22a80n1 row22a81n1

theorem row22a78n4 : Block 22 78 4 :=
  @merge 22 78 2 2 row22a78n2 row22a80n2

theorem s22a82u0 : After 22 82 0 21 :=
  after_end 82 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a82u0)

theorem row22a82n1 : Block 22 82 1 :=
  after_row 82 21 (by decide) s22a82u0

theorem s22a83u0 : After 22 83 0 21 :=
  after_end 83 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a83u0)

theorem row22a83n1 : Block 22 83 1 :=
  after_row 83 21 (by decide) s22a83u0

theorem row22a82n2 : Block 22 82 2 :=
  @merge 22 82 1 1 row22a82n1 row22a83n1

theorem s22a84u0 : After 22 84 0 21 :=
  after_end 84 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a84u0)

theorem row22a84n1 : Block 22 84 1 :=
  after_row 84 21 (by decide) s22a84u0

theorem s22a85u0 : After 22 85 0 21 :=
  after_end 85 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a85u0)

theorem row22a85n1 : Block 22 85 1 :=
  after_row 85 21 (by decide) s22a85u0

theorem row22a84n2 : Block 22 84 2 :=
  @merge 22 84 1 1 row22a84n1 row22a85n1

theorem row22a82n4 : Block 22 82 4 :=
  @merge 22 82 2 2 row22a82n2 row22a84n2

theorem row22a78n8 : Block 22 78 8 :=
  @merge 22 78 4 4 row22a78n4 row22a82n4

theorem s22a86u0 : After 22 86 0 21 :=
  after_end 86 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a86u0)

theorem row22a86n1 : Block 22 86 1 :=
  after_row 86 21 (by decide) s22a86u0

theorem s22a87u0 : After 22 87 0 21 :=
  after_end 87 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a87u0)

theorem row22a87n1 : Block 22 87 1 :=
  after_row 87 21 (by decide) s22a87u0

theorem row22a86n2 : Block 22 86 2 :=
  @merge 22 86 1 1 row22a86n1 row22a87n1

theorem s22a88u0 : After 22 88 0 21 :=
  after_end 88 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a88u0)

theorem row22a88n1 : Block 22 88 1 :=
  after_row 88 21 (by decide) s22a88u0

theorem s22a89u0 : After 22 89 0 21 :=
  after_end 89 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a89u0)

theorem row22a89n1 : Block 22 89 1 :=
  after_row 89 21 (by decide) s22a89u0

theorem row22a88n2 : Block 22 88 2 :=
  @merge 22 88 1 1 row22a88n1 row22a89n1

theorem row22a86n4 : Block 22 86 4 :=
  @merge 22 86 2 2 row22a86n2 row22a88n2

theorem s22a90u0 : After 22 90 0 21 :=
  after_end 90 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a90u0)

theorem row22a90n1 : Block 22 90 1 :=
  after_row 90 21 (by decide) s22a90u0

theorem s22a91u0 : After 22 91 0 21 :=
  after_end 91 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a91u0)

theorem row22a91n1 : Block 22 91 1 :=
  after_row 91 21 (by decide) s22a91u0

theorem row22a90n2 : Block 22 90 2 :=
  @merge 22 90 1 1 row22a90n1 row22a91n1

theorem s22a92u0 : After 22 92 0 21 :=
  after_end 92 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a92u0)

theorem row22a92n1 : Block 22 92 1 :=
  after_row 92 21 (by decide) s22a92u0

theorem s22a93u0 : After 22 93 0 21 :=
  after_end 93 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a93u0)

theorem row22a93n1 : Block 22 93 1 :=
  after_row 93 21 (by decide) s22a93u0

theorem row22a92n2 : Block 22 92 2 :=
  @merge 22 92 1 1 row22a92n1 row22a93n1

theorem row22a90n4 : Block 22 90 4 :=
  @merge 22 90 2 2 row22a90n2 row22a92n2

theorem row22a86n8 : Block 22 86 8 :=
  @merge 22 86 4 4 row22a86n4 row22a90n4

theorem row22a78n16 : Block 22 78 16 :=
  @merge 22 78 8 8 row22a78n8 row22a86n8

theorem s22a94u0 : After 22 94 0 21 :=
  after_end 94 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a94u0)

theorem row22a94n1 : Block 22 94 1 :=
  after_row 94 21 (by decide) s22a94u0

theorem s22a95u0 : After 22 95 0 21 :=
  after_end 95 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a95u0)

theorem row22a95n1 : Block 22 95 1 :=
  after_row 95 21 (by decide) s22a95u0

theorem row22a94n2 : Block 22 94 2 :=
  @merge 22 94 1 1 row22a94n1 row22a95n1

theorem s22a96u0 : After 22 96 0 21 :=
  after_end 96 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a96u0)

theorem row22a96n1 : Block 22 96 1 :=
  after_row 96 21 (by decide) s22a96u0

theorem s22a97u0 : After 22 97 0 21 :=
  after_end 97 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a97u0)

theorem row22a97n1 : Block 22 97 1 :=
  after_row 97 21 (by decide) s22a97u0

theorem row22a96n2 : Block 22 96 2 :=
  @merge 22 96 1 1 row22a96n1 row22a97n1

theorem row22a94n4 : Block 22 94 4 :=
  @merge 22 94 2 2 row22a94n2 row22a96n2

theorem s22a98u0 : After 22 98 0 21 :=
  after_end 98 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a98u0)

theorem row22a98n1 : Block 22 98 1 :=
  after_row 98 21 (by decide) s22a98u0

theorem s22a99u0 : After 22 99 0 21 :=
  after_end 99 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a99u0)

theorem row22a99n1 : Block 22 99 1 :=
  after_row 99 21 (by decide) s22a99u0

theorem row22a98n2 : Block 22 98 2 :=
  @merge 22 98 1 1 row22a98n1 row22a99n1

theorem s22a100u0 : After 22 100 0 21 :=
  after_end 100 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a100u0)

theorem row22a100n1 : Block 22 100 1 :=
  after_row 100 21 (by decide) s22a100u0

theorem s22a101u0 : After 22 101 0 21 :=
  after_end 101 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a101u0)

theorem row22a101n1 : Block 22 101 1 :=
  after_row 101 21 (by decide) s22a101u0

theorem row22a100n2 : Block 22 100 2 :=
  @merge 22 100 1 1 row22a100n1 row22a101n1

theorem row22a98n4 : Block 22 98 4 :=
  @merge 22 98 2 2 row22a98n2 row22a100n2

theorem row22a94n8 : Block 22 94 8 :=
  @merge 22 94 4 4 row22a94n4 row22a98n4

theorem s22a102u0 : After 22 102 0 21 :=
  after_end 102 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a102u0)

theorem row22a102n1 : Block 22 102 1 :=
  after_row 102 21 (by decide) s22a102u0

theorem s22a103u0 : After 22 103 0 21 :=
  after_end 103 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a103u0)

theorem row22a103n1 : Block 22 103 1 :=
  after_row 103 21 (by decide) s22a103u0

theorem row22a102n2 : Block 22 102 2 :=
  @merge 22 102 1 1 row22a102n1 row22a103n1

theorem s22a104u0 : After 22 104 0 21 :=
  after_end 104 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a104u0)

theorem row22a104n1 : Block 22 104 1 :=
  after_row 104 21 (by decide) s22a104u0

theorem s22a105u0 : After 22 105 0 21 :=
  after_end 105 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a105u0)

theorem row22a105n1 : Block 22 105 1 :=
  after_row 105 21 (by decide) s22a105u0

theorem row22a104n2 : Block 22 104 2 :=
  @merge 22 104 1 1 row22a104n1 row22a105n1

theorem row22a102n4 : Block 22 102 4 :=
  @merge 22 102 2 2 row22a102n2 row22a104n2

theorem s22a106u0 : After 22 106 0 21 :=
  after_end 106 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a106u0)

theorem row22a106n1 : Block 22 106 1 :=
  after_row 106 21 (by decide) s22a106u0

theorem s22a107u0 : After 22 107 0 21 :=
  after_end 107 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a107u0)

theorem row22a107n1 : Block 22 107 1 :=
  after_row 107 21 (by decide) s22a107u0

theorem row22a106n2 : Block 22 106 2 :=
  @merge 22 106 1 1 row22a106n1 row22a107n1

theorem s22a108u0 : After 22 108 0 21 :=
  after_end 108 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a108u0)

theorem row22a108n1 : Block 22 108 1 :=
  after_row 108 21 (by decide) s22a108u0

theorem s22a109u0 : After 22 109 0 21 :=
  after_end 109 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a109u0)

theorem row22a109n1 : Block 22 109 1 :=
  after_row 109 21 (by decide) s22a109u0

theorem s22a110u0 : After 22 110 0 21 :=
  after_end 110 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a110u0)

theorem row22a110n1 : Block 22 110 1 :=
  after_row 110 21 (by decide) s22a110u0

theorem row22a109n2 : Block 22 109 2 :=
  @merge 22 109 1 1 row22a109n1 row22a110n1

theorem row22a108n3 : Block 22 108 3 :=
  @merge 22 108 1 2 row22a108n1 row22a109n2

theorem row22a106n5 : Block 22 106 5 :=
  @merge 22 106 2 3 row22a106n2 row22a108n3

theorem row22a102n9 : Block 22 102 9 :=
  @merge 22 102 4 5 row22a102n4 row22a106n5

theorem row22a94n17 : Block 22 94 17 :=
  @merge 22 94 8 9 row22a94n8 row22a102n9

theorem row22a78n33 : Block 22 78 33 :=
  @merge 22 78 16 17 row22a78n16 row22a94n17

theorem row22a46n65 : Block 22 46 65 :=
  @merge 22 46 32 33 row22a46n32 row22a78n33

theorem s22a111u0 : After 22 111 0 21 :=
  after_end 111 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a111u0)

theorem row22a111n1 : Block 22 111 1 :=
  after_row 111 21 (by decide) s22a111u0

theorem s22a112u0 : After 22 112 0 21 :=
  after_end 112 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a112u0)

theorem row22a112n1 : Block 22 112 1 :=
  after_row 112 21 (by decide) s22a112u0

theorem row22a111n2 : Block 22 111 2 :=
  @merge 22 111 1 1 row22a111n1 row22a112n1

theorem s22a113u0 : After 22 113 0 21 :=
  after_end 113 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a113u0)

theorem row22a113n1 : Block 22 113 1 :=
  after_row 113 21 (by decide) s22a113u0

theorem s22a114u0 : After 22 114 0 21 :=
  after_end 114 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a114u0)

theorem row22a114n1 : Block 22 114 1 :=
  after_row 114 21 (by decide) s22a114u0

theorem row22a113n2 : Block 22 113 2 :=
  @merge 22 113 1 1 row22a113n1 row22a114n1

theorem row22a111n4 : Block 22 111 4 :=
  @merge 22 111 2 2 row22a111n2 row22a113n2

theorem s22a115u0 : After 22 115 0 21 :=
  after_end 115 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a115u0)

theorem row22a115n1 : Block 22 115 1 :=
  after_row 115 21 (by decide) s22a115u0

theorem s22a116u0 : After 22 116 0 21 :=
  after_end 116 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a116u0)

theorem row22a116n1 : Block 22 116 1 :=
  after_row 116 21 (by decide) s22a116u0

theorem row22a115n2 : Block 22 115 2 :=
  @merge 22 115 1 1 row22a115n1 row22a116n1

theorem s22a117u0 : After 22 117 0 21 :=
  after_end 117 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a117u0)

theorem row22a117n1 : Block 22 117 1 :=
  after_row 117 21 (by decide) s22a117u0

theorem s22a118u0 : After 22 118 0 21 :=
  after_end 118 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a118u0)

theorem row22a118n1 : Block 22 118 1 :=
  after_row 118 21 (by decide) s22a118u0

theorem row22a117n2 : Block 22 117 2 :=
  @merge 22 117 1 1 row22a117n1 row22a118n1

theorem row22a115n4 : Block 22 115 4 :=
  @merge 22 115 2 2 row22a115n2 row22a117n2

theorem row22a111n8 : Block 22 111 8 :=
  @merge 22 111 4 4 row22a111n4 row22a115n4

theorem s22a119u0 : After 22 119 0 21 :=
  after_end 119 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a119u0)

theorem row22a119n1 : Block 22 119 1 :=
  after_row 119 21 (by decide) s22a119u0

theorem s22a120u0 : After 22 120 0 21 :=
  after_end 120 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a120u0)

theorem row22a120n1 : Block 22 120 1 :=
  after_row 120 21 (by decide) s22a120u0

theorem row22a119n2 : Block 22 119 2 :=
  @merge 22 119 1 1 row22a119n1 row22a120n1

theorem s22a121u0 : After 22 121 0 21 :=
  after_end 121 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a121u0)

theorem row22a121n1 : Block 22 121 1 :=
  after_row 121 21 (by decide) s22a121u0

theorem s22a122u0 : After 22 122 0 21 :=
  after_end 122 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a122u0)

theorem row22a122n1 : Block 22 122 1 :=
  after_row 122 21 (by decide) s22a122u0

theorem row22a121n2 : Block 22 121 2 :=
  @merge 22 121 1 1 row22a121n1 row22a122n1

theorem row22a119n4 : Block 22 119 4 :=
  @merge 22 119 2 2 row22a119n2 row22a121n2

theorem s22a123u0 : After 22 123 0 21 :=
  after_end 123 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a123u0)

theorem row22a123n1 : Block 22 123 1 :=
  after_row 123 21 (by decide) s22a123u0

theorem s22a124u0 : After 22 124 0 21 :=
  after_end 124 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a124u0)

theorem row22a124n1 : Block 22 124 1 :=
  after_row 124 21 (by decide) s22a124u0

theorem row22a123n2 : Block 22 123 2 :=
  @merge 22 123 1 1 row22a123n1 row22a124n1

theorem s22a125u0 : After 22 125 0 21 :=
  after_end 125 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a125u0)

theorem row22a125n1 : Block 22 125 1 :=
  after_row 125 21 (by decide) s22a125u0

theorem s22a126u0 : After 22 126 0 21 :=
  after_end 126 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a126u0)

theorem row22a126n1 : Block 22 126 1 :=
  after_row 126 21 (by decide) s22a126u0

theorem row22a125n2 : Block 22 125 2 :=
  @merge 22 125 1 1 row22a125n1 row22a126n1

theorem row22a123n4 : Block 22 123 4 :=
  @merge 22 123 2 2 row22a123n2 row22a125n2

theorem row22a119n8 : Block 22 119 8 :=
  @merge 22 119 4 4 row22a119n4 row22a123n4

theorem row22a111n16 : Block 22 111 16 :=
  @merge 22 111 8 8 row22a111n8 row22a119n8

theorem s22a127u0 : After 22 127 0 21 :=
  after_end 127 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a127u0)

theorem row22a127n1 : Block 22 127 1 :=
  after_row 127 21 (by decide) s22a127u0

theorem s22a128u0 : After 22 128 0 21 :=
  after_end 128 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a128u0)

theorem row22a128n1 : Block 22 128 1 :=
  after_row 128 21 (by decide) s22a128u0

theorem row22a127n2 : Block 22 127 2 :=
  @merge 22 127 1 1 row22a127n1 row22a128n1

theorem s22a129u0 : After 22 129 0 21 :=
  after_end 129 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a129u0)

theorem row22a129n1 : Block 22 129 1 :=
  after_row 129 21 (by decide) s22a129u0

theorem s22a130u0 : After 22 130 0 21 :=
  after_end 130 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a130u0)

theorem row22a130n1 : Block 22 130 1 :=
  after_row 130 21 (by decide) s22a130u0

theorem row22a129n2 : Block 22 129 2 :=
  @merge 22 129 1 1 row22a129n1 row22a130n1

theorem row22a127n4 : Block 22 127 4 :=
  @merge 22 127 2 2 row22a127n2 row22a129n2

theorem s22a131u0 : After 22 131 0 21 :=
  after_end 131 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a131u0)

theorem row22a131n1 : Block 22 131 1 :=
  after_row 131 21 (by decide) s22a131u0

theorem s22a132u0 : After 22 132 0 21 :=
  after_end 132 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a132u0)

theorem row22a132n1 : Block 22 132 1 :=
  after_row 132 21 (by decide) s22a132u0

theorem row22a131n2 : Block 22 131 2 :=
  @merge 22 131 1 1 row22a131n1 row22a132n1

theorem s22a133u0 : After 22 133 0 21 :=
  after_end 133 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a133u0)

theorem row22a133n1 : Block 22 133 1 :=
  after_row 133 21 (by decide) s22a133u0

theorem s22a134u0 : After 22 134 0 21 :=
  after_end 134 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a134u0)

theorem row22a134n1 : Block 22 134 1 :=
  after_row 134 21 (by decide) s22a134u0

theorem row22a133n2 : Block 22 133 2 :=
  @merge 22 133 1 1 row22a133n1 row22a134n1

theorem row22a131n4 : Block 22 131 4 :=
  @merge 22 131 2 2 row22a131n2 row22a133n2

theorem row22a127n8 : Block 22 127 8 :=
  @merge 22 127 4 4 row22a127n4 row22a131n4

theorem s22a135u0 : After 22 135 0 21 :=
  after_end 135 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a135u0)

theorem row22a135n1 : Block 22 135 1 :=
  after_row 135 21 (by decide) s22a135u0

theorem s22a136u0 : After 22 136 0 21 :=
  after_end 136 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a136u0)

theorem row22a136n1 : Block 22 136 1 :=
  after_row 136 21 (by decide) s22a136u0

theorem row22a135n2 : Block 22 135 2 :=
  @merge 22 135 1 1 row22a135n1 row22a136n1

theorem s22a137u0 : After 22 137 0 21 :=
  after_end 137 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a137u0)

theorem row22a137n1 : Block 22 137 1 :=
  after_row 137 21 (by decide) s22a137u0

theorem s22a138u0 : After 22 138 0 21 :=
  after_end 138 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a138u0)

theorem row22a138n1 : Block 22 138 1 :=
  after_row 138 21 (by decide) s22a138u0

theorem row22a137n2 : Block 22 137 2 :=
  @merge 22 137 1 1 row22a137n1 row22a138n1

theorem row22a135n4 : Block 22 135 4 :=
  @merge 22 135 2 2 row22a135n2 row22a137n2

theorem s22a139u0 : After 22 139 0 21 :=
  after_end 139 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a139u0)

theorem row22a139n1 : Block 22 139 1 :=
  after_row 139 21 (by decide) s22a139u0

theorem s22a140u0 : After 22 140 0 21 :=
  after_end 140 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a140u0)

theorem row22a140n1 : Block 22 140 1 :=
  after_row 140 21 (by decide) s22a140u0

theorem row22a139n2 : Block 22 139 2 :=
  @merge 22 139 1 1 row22a139n1 row22a140n1

theorem s22a141u0 : After 22 141 0 21 :=
  after_end 141 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a141u0)

theorem row22a141n1 : Block 22 141 1 :=
  after_row 141 21 (by decide) s22a141u0

theorem s22a142u0 : After 22 142 0 21 :=
  after_end 142 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a142u0)

theorem row22a142n1 : Block 22 142 1 :=
  after_row 142 21 (by decide) s22a142u0

theorem row22a141n2 : Block 22 141 2 :=
  @merge 22 141 1 1 row22a141n1 row22a142n1

theorem row22a139n4 : Block 22 139 4 :=
  @merge 22 139 2 2 row22a139n2 row22a141n2

theorem row22a135n8 : Block 22 135 8 :=
  @merge 22 135 4 4 row22a135n4 row22a139n4

theorem row22a127n16 : Block 22 127 16 :=
  @merge 22 127 8 8 row22a127n8 row22a135n8

theorem row22a111n32 : Block 22 111 32 :=
  @merge 22 111 16 16 row22a111n16 row22a127n16

theorem s22a143u0 : After 22 143 0 21 :=
  after_end 143 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a143u0)

theorem row22a143n1 : Block 22 143 1 :=
  after_row 143 21 (by decide) s22a143u0

theorem s22a144u0 : After 22 144 0 21 :=
  after_end 144 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a144u0)

theorem row22a144n1 : Block 22 144 1 :=
  after_row 144 21 (by decide) s22a144u0

theorem row22a143n2 : Block 22 143 2 :=
  @merge 22 143 1 1 row22a143n1 row22a144n1

theorem s22a145u0 : After 22 145 0 21 :=
  after_end 145 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a145u0)

theorem row22a145n1 : Block 22 145 1 :=
  after_row 145 21 (by decide) s22a145u0

theorem s22a146u0 : After 22 146 0 21 :=
  after_end 146 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a146u0)

theorem row22a146n1 : Block 22 146 1 :=
  after_row 146 21 (by decide) s22a146u0

theorem row22a145n2 : Block 22 145 2 :=
  @merge 22 145 1 1 row22a145n1 row22a146n1

theorem row22a143n4 : Block 22 143 4 :=
  @merge 22 143 2 2 row22a143n2 row22a145n2

theorem s22a147u0 : After 22 147 0 21 :=
  after_end 147 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a147u0)

theorem row22a147n1 : Block 22 147 1 :=
  after_row 147 21 (by decide) s22a147u0

theorem s22a148u0 : After 22 148 0 21 :=
  after_end 148 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a148u0)

theorem row22a148n1 : Block 22 148 1 :=
  after_row 148 21 (by decide) s22a148u0

theorem row22a147n2 : Block 22 147 2 :=
  @merge 22 147 1 1 row22a147n1 row22a148n1

theorem s22a149u0 : After 22 149 0 21 :=
  after_end 149 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a149u0)

theorem row22a149n1 : Block 22 149 1 :=
  after_row 149 21 (by decide) s22a149u0

theorem s22a150u0 : After 22 150 0 21 :=
  after_end 150 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a150u0)

theorem row22a150n1 : Block 22 150 1 :=
  after_row 150 21 (by decide) s22a150u0

theorem row22a149n2 : Block 22 149 2 :=
  @merge 22 149 1 1 row22a149n1 row22a150n1

theorem row22a147n4 : Block 22 147 4 :=
  @merge 22 147 2 2 row22a147n2 row22a149n2

theorem row22a143n8 : Block 22 143 8 :=
  @merge 22 143 4 4 row22a143n4 row22a147n4

theorem s22a151u0 : After 22 151 0 21 :=
  after_end 151 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a151u0)

theorem row22a151n1 : Block 22 151 1 :=
  after_row 151 21 (by decide) s22a151u0

theorem s22a152u0 : After 22 152 0 21 :=
  after_end 152 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a152u0)

theorem row22a152n1 : Block 22 152 1 :=
  after_row 152 21 (by decide) s22a152u0

theorem row22a151n2 : Block 22 151 2 :=
  @merge 22 151 1 1 row22a151n1 row22a152n1

theorem s22a153u0 : After 22 153 0 21 :=
  after_end 153 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a153u0)

theorem row22a153n1 : Block 22 153 1 :=
  after_row 153 21 (by decide) s22a153u0

theorem s22a154u0 : After 22 154 0 21 :=
  after_end 154 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a154u0)

theorem row22a154n1 : Block 22 154 1 :=
  after_row 154 21 (by decide) s22a154u0

theorem row22a153n2 : Block 22 153 2 :=
  @merge 22 153 1 1 row22a153n1 row22a154n1

theorem row22a151n4 : Block 22 151 4 :=
  @merge 22 151 2 2 row22a151n2 row22a153n2

theorem s22a155u0 : After 22 155 0 21 :=
  after_end 155 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a155u0)

theorem row22a155n1 : Block 22 155 1 :=
  after_row 155 21 (by decide) s22a155u0

theorem s22a156u0 : After 22 156 0 21 :=
  after_end 156 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a156u0)

theorem row22a156n1 : Block 22 156 1 :=
  after_row 156 21 (by decide) s22a156u0

theorem row22a155n2 : Block 22 155 2 :=
  @merge 22 155 1 1 row22a155n1 row22a156n1

theorem s22a157u0 : After 22 157 0 21 :=
  after_end 157 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a157u0)

theorem row22a157n1 : Block 22 157 1 :=
  after_row 157 21 (by decide) s22a157u0

theorem s22a158u0 : After 22 158 0 21 :=
  after_end 158 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a158u0)

theorem row22a158n1 : Block 22 158 1 :=
  after_row 158 21 (by decide) s22a158u0

theorem row22a157n2 : Block 22 157 2 :=
  @merge 22 157 1 1 row22a157n1 row22a158n1

theorem row22a155n4 : Block 22 155 4 :=
  @merge 22 155 2 2 row22a155n2 row22a157n2

theorem row22a151n8 : Block 22 151 8 :=
  @merge 22 151 4 4 row22a151n4 row22a155n4

theorem row22a143n16 : Block 22 143 16 :=
  @merge 22 143 8 8 row22a143n8 row22a151n8

theorem s22a159u0 : After 22 159 0 21 :=
  after_end 159 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a159u0)

theorem row22a159n1 : Block 22 159 1 :=
  after_row 159 21 (by decide) s22a159u0

theorem s22a160u0 : After 22 160 0 21 :=
  after_end 160 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a160u0)

theorem row22a160n1 : Block 22 160 1 :=
  after_row 160 21 (by decide) s22a160u0

theorem row22a159n2 : Block 22 159 2 :=
  @merge 22 159 1 1 row22a159n1 row22a160n1

theorem s22a161u0 : After 22 161 0 21 :=
  after_end 161 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a161u0)

theorem row22a161n1 : Block 22 161 1 :=
  after_row 161 21 (by decide) s22a161u0

theorem s22a162u0 : After 22 162 0 21 :=
  after_end 162 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a162u0)

theorem row22a162n1 : Block 22 162 1 :=
  after_row 162 21 (by decide) s22a162u0

theorem row22a161n2 : Block 22 161 2 :=
  @merge 22 161 1 1 row22a161n1 row22a162n1

theorem row22a159n4 : Block 22 159 4 :=
  @merge 22 159 2 2 row22a159n2 row22a161n2

theorem s22a163u0 : After 22 163 0 21 :=
  after_end 163 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a163u0)

theorem row22a163n1 : Block 22 163 1 :=
  after_row 163 21 (by decide) s22a163u0

theorem s22a164u0 : After 22 164 0 21 :=
  after_end 164 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a164u0)

theorem row22a164n1 : Block 22 164 1 :=
  after_row 164 21 (by decide) s22a164u0

theorem row22a163n2 : Block 22 163 2 :=
  @merge 22 163 1 1 row22a163n1 row22a164n1

theorem s22a165u0 : After 22 165 0 21 :=
  after_end 165 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a165u0)

theorem row22a165n1 : Block 22 165 1 :=
  after_row 165 21 (by decide) s22a165u0

theorem s22a166u0 : After 22 166 0 21 :=
  after_end 166 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a166u0)

theorem row22a166n1 : Block 22 166 1 :=
  after_row 166 21 (by decide) s22a166u0

theorem row22a165n2 : Block 22 165 2 :=
  @merge 22 165 1 1 row22a165n1 row22a166n1

theorem row22a163n4 : Block 22 163 4 :=
  @merge 22 163 2 2 row22a163n2 row22a165n2

theorem row22a159n8 : Block 22 159 8 :=
  @merge 22 159 4 4 row22a159n4 row22a163n4

theorem s22a167u0 : After 22 167 0 21 :=
  after_end 167 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a167u0)

theorem row22a167n1 : Block 22 167 1 :=
  after_row 167 21 (by decide) s22a167u0

theorem s22a168u0 : After 22 168 0 21 :=
  after_end 168 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a168u0)

theorem row22a168n1 : Block 22 168 1 :=
  after_row 168 21 (by decide) s22a168u0

theorem row22a167n2 : Block 22 167 2 :=
  @merge 22 167 1 1 row22a167n1 row22a168n1

theorem s22a169u0 : After 22 169 0 21 :=
  after_end 169 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a169u0)

theorem row22a169n1 : Block 22 169 1 :=
  after_row 169 21 (by decide) s22a169u0

theorem s22a170u0 : After 22 170 0 21 :=
  after_end 170 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a170u0)

theorem row22a170n1 : Block 22 170 1 :=
  after_row 170 21 (by decide) s22a170u0

theorem row22a169n2 : Block 22 169 2 :=
  @merge 22 169 1 1 row22a169n1 row22a170n1

theorem row22a167n4 : Block 22 167 4 :=
  @merge 22 167 2 2 row22a167n2 row22a169n2

theorem s22a171u0 : After 22 171 0 21 :=
  after_end 171 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a171u0)

theorem row22a171n1 : Block 22 171 1 :=
  after_row 171 21 (by decide) s22a171u0

theorem s22a172u0 : After 22 172 0 21 :=
  after_end 172 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a172u0)

theorem row22a172n1 : Block 22 172 1 :=
  after_row 172 21 (by decide) s22a172u0

theorem row22a171n2 : Block 22 171 2 :=
  @merge 22 171 1 1 row22a171n1 row22a172n1

theorem s22a173u0 : After 22 173 0 21 :=
  after_end 173 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a173u0)

theorem row22a173n1 : Block 22 173 1 :=
  after_row 173 21 (by decide) s22a173u0

theorem s22a174u0 : After 22 174 0 21 :=
  after_end 174 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a174u0)

theorem row22a174n1 : Block 22 174 1 :=
  after_row 174 21 (by decide) s22a174u0

theorem s22a175u0 : After 22 175 0 21 :=
  after_end 175 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a175u0)

theorem row22a175n1 : Block 22 175 1 :=
  after_row 175 21 (by decide) s22a175u0

theorem row22a174n2 : Block 22 174 2 :=
  @merge 22 174 1 1 row22a174n1 row22a175n1

theorem row22a173n3 : Block 22 173 3 :=
  @merge 22 173 1 2 row22a173n1 row22a174n2

theorem row22a171n5 : Block 22 171 5 :=
  @merge 22 171 2 3 row22a171n2 row22a173n3

theorem row22a167n9 : Block 22 167 9 :=
  @merge 22 167 4 5 row22a167n4 row22a171n5

theorem row22a159n17 : Block 22 159 17 :=
  @merge 22 159 8 9 row22a159n8 row22a167n9

theorem row22a143n33 : Block 22 143 33 :=
  @merge 22 143 16 17 row22a143n16 row22a159n17

theorem row22a111n65 : Block 22 111 65 :=
  @merge 22 111 32 33 row22a111n32 row22a143n33

theorem s22a176u0 : After 22 176 0 21 :=
  after_end 176 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a176u0)

theorem row22a176n1 : Block 22 176 1 :=
  after_row 176 21 (by decide) s22a176u0

theorem s22a177u0 : After 22 177 0 21 :=
  after_end 177 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a177u0)

theorem row22a177n1 : Block 22 177 1 :=
  after_row 177 21 (by decide) s22a177u0

theorem row22a176n2 : Block 22 176 2 :=
  @merge 22 176 1 1 row22a176n1 row22a177n1

theorem s22a178u0 : After 22 178 0 21 :=
  after_end 178 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a178u0)

theorem row22a178n1 : Block 22 178 1 :=
  after_row 178 21 (by decide) s22a178u0

theorem s22a179u0 : After 22 179 0 21 :=
  after_end 179 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a179u0)

theorem row22a179n1 : Block 22 179 1 :=
  after_row 179 21 (by decide) s22a179u0

theorem row22a178n2 : Block 22 178 2 :=
  @merge 22 178 1 1 row22a178n1 row22a179n1

theorem row22a176n4 : Block 22 176 4 :=
  @merge 22 176 2 2 row22a176n2 row22a178n2

theorem s22a180u0 : After 22 180 0 21 :=
  after_end 180 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a180u0)

theorem row22a180n1 : Block 22 180 1 :=
  after_row 180 21 (by decide) s22a180u0

theorem s22a181u0 : After 22 181 0 21 :=
  after_end 181 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a181u0)

theorem row22a181n1 : Block 22 181 1 :=
  after_row 181 21 (by decide) s22a181u0

theorem row22a180n2 : Block 22 180 2 :=
  @merge 22 180 1 1 row22a180n1 row22a181n1

theorem s22a182u0 : After 22 182 0 21 :=
  after_end 182 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a182u0)

theorem row22a182n1 : Block 22 182 1 :=
  after_row 182 21 (by decide) s22a182u0

theorem s22a183u0 : After 22 183 0 21 :=
  after_end 183 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a183u0)

theorem row22a183n1 : Block 22 183 1 :=
  after_row 183 21 (by decide) s22a183u0

theorem row22a182n2 : Block 22 182 2 :=
  @merge 22 182 1 1 row22a182n1 row22a183n1

theorem row22a180n4 : Block 22 180 4 :=
  @merge 22 180 2 2 row22a180n2 row22a182n2

theorem row22a176n8 : Block 22 176 8 :=
  @merge 22 176 4 4 row22a176n4 row22a180n4

theorem s22a184u0 : After 22 184 0 21 :=
  after_end 184 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a184u0)

theorem row22a184n1 : Block 22 184 1 :=
  after_row 184 21 (by decide) s22a184u0

theorem s22a185u0 : After 22 185 0 21 :=
  after_end 185 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a185u0)

theorem row22a185n1 : Block 22 185 1 :=
  after_row 185 21 (by decide) s22a185u0

theorem row22a184n2 : Block 22 184 2 :=
  @merge 22 184 1 1 row22a184n1 row22a185n1

theorem s22a186u0 : After 22 186 0 21 :=
  after_end 186 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a186u0)

theorem row22a186n1 : Block 22 186 1 :=
  after_row 186 21 (by decide) s22a186u0

theorem s22a187u0 : After 22 187 0 21 :=
  after_end 187 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a187u0)

theorem row22a187n1 : Block 22 187 1 :=
  after_row 187 21 (by decide) s22a187u0

theorem row22a186n2 : Block 22 186 2 :=
  @merge 22 186 1 1 row22a186n1 row22a187n1

theorem row22a184n4 : Block 22 184 4 :=
  @merge 22 184 2 2 row22a184n2 row22a186n2

theorem s22a188u0 : After 22 188 0 21 :=
  after_end 188 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a188u0)

theorem row22a188n1 : Block 22 188 1 :=
  after_row 188 21 (by decide) s22a188u0

theorem s22a189u0 : After 22 189 0 21 :=
  after_end 189 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a189u0)

theorem row22a189n1 : Block 22 189 1 :=
  after_row 189 21 (by decide) s22a189u0

theorem row22a188n2 : Block 22 188 2 :=
  @merge 22 188 1 1 row22a188n1 row22a189n1

theorem s22a190u0 : After 22 190 0 21 :=
  after_end 190 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a190u0)

theorem row22a190n1 : Block 22 190 1 :=
  after_row 190 21 (by decide) s22a190u0

theorem s22a191u0 : After 22 191 0 21 :=
  after_end 191 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a191u0)

theorem row22a191n1 : Block 22 191 1 :=
  after_row 191 21 (by decide) s22a191u0

theorem row22a190n2 : Block 22 190 2 :=
  @merge 22 190 1 1 row22a190n1 row22a191n1

theorem row22a188n4 : Block 22 188 4 :=
  @merge 22 188 2 2 row22a188n2 row22a190n2

theorem row22a184n8 : Block 22 184 8 :=
  @merge 22 184 4 4 row22a184n4 row22a188n4

theorem row22a176n16 : Block 22 176 16 :=
  @merge 22 176 8 8 row22a176n8 row22a184n8

theorem s22a192u0 : After 22 192 0 21 :=
  after_end 192 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a192u0)

theorem row22a192n1 : Block 22 192 1 :=
  after_row 192 21 (by decide) s22a192u0

theorem s22a193u0 : After 22 193 0 21 :=
  after_end 193 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a193u0)

theorem row22a193n1 : Block 22 193 1 :=
  after_row 193 21 (by decide) s22a193u0

theorem row22a192n2 : Block 22 192 2 :=
  @merge 22 192 1 1 row22a192n1 row22a193n1

theorem s22a194u0 : After 22 194 0 21 :=
  after_end 194 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a194u0)

theorem row22a194n1 : Block 22 194 1 :=
  after_row 194 21 (by decide) s22a194u0

theorem s22a195u0 : After 22 195 0 21 :=
  after_end 195 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a195u0)

theorem row22a195n1 : Block 22 195 1 :=
  after_row 195 21 (by decide) s22a195u0

theorem row22a194n2 : Block 22 194 2 :=
  @merge 22 194 1 1 row22a194n1 row22a195n1

theorem row22a192n4 : Block 22 192 4 :=
  @merge 22 192 2 2 row22a192n2 row22a194n2

theorem s22a196u0 : After 22 196 0 21 :=
  after_end 196 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a196u0)

theorem row22a196n1 : Block 22 196 1 :=
  after_row 196 21 (by decide) s22a196u0

theorem s22a197u0 : After 22 197 0 21 :=
  after_end 197 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a197u0)

theorem row22a197n1 : Block 22 197 1 :=
  after_row 197 21 (by decide) s22a197u0

theorem row22a196n2 : Block 22 196 2 :=
  @merge 22 196 1 1 row22a196n1 row22a197n1

theorem s22a198u0 : After 22 198 0 21 :=
  after_end 198 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a198u0)

theorem row22a198n1 : Block 22 198 1 :=
  after_row 198 21 (by decide) s22a198u0

theorem s22a199u0 : After 22 199 0 21 :=
  after_end 199 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a199u0)

theorem row22a199n1 : Block 22 199 1 :=
  after_row 199 21 (by decide) s22a199u0

theorem row22a198n2 : Block 22 198 2 :=
  @merge 22 198 1 1 row22a198n1 row22a199n1

theorem row22a196n4 : Block 22 196 4 :=
  @merge 22 196 2 2 row22a196n2 row22a198n2

theorem row22a192n8 : Block 22 192 8 :=
  @merge 22 192 4 4 row22a192n4 row22a196n4

theorem s22a200u0 : After 22 200 0 21 :=
  after_end 200 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a200u0)

theorem row22a200n1 : Block 22 200 1 :=
  after_row 200 21 (by decide) s22a200u0

theorem s22a201u0 : After 22 201 0 21 :=
  after_end 201 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a201u0)

theorem row22a201n1 : Block 22 201 1 :=
  after_row 201 21 (by decide) s22a201u0

theorem row22a200n2 : Block 22 200 2 :=
  @merge 22 200 1 1 row22a200n1 row22a201n1

theorem s22a202u0 : After 22 202 0 21 :=
  after_end 202 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a202u0)

theorem row22a202n1 : Block 22 202 1 :=
  after_row 202 21 (by decide) s22a202u0

theorem s22a203u0 : After 22 203 0 21 :=
  after_end 203 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a203u0)

theorem row22a203n1 : Block 22 203 1 :=
  after_row 203 21 (by decide) s22a203u0

theorem row22a202n2 : Block 22 202 2 :=
  @merge 22 202 1 1 row22a202n1 row22a203n1

theorem row22a200n4 : Block 22 200 4 :=
  @merge 22 200 2 2 row22a200n2 row22a202n2

theorem s22a204u0 : After 22 204 0 21 :=
  after_end 204 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a204u0)

theorem row22a204n1 : Block 22 204 1 :=
  after_row 204 21 (by decide) s22a204u0

theorem s22a205u0 : After 22 205 0 21 :=
  after_end 205 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a205u0)

theorem row22a205n1 : Block 22 205 1 :=
  after_row 205 21 (by decide) s22a205u0

theorem row22a204n2 : Block 22 204 2 :=
  @merge 22 204 1 1 row22a204n1 row22a205n1

theorem s22a206u0 : After 22 206 0 21 :=
  after_end 206 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a206u0)

theorem row22a206n1 : Block 22 206 1 :=
  after_row 206 21 (by decide) s22a206u0

theorem s22a207u0 : After 22 207 0 21 :=
  after_end 207 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a207u0)

theorem row22a207n1 : Block 22 207 1 :=
  after_row 207 21 (by decide) s22a207u0

theorem row22a206n2 : Block 22 206 2 :=
  @merge 22 206 1 1 row22a206n1 row22a207n1

theorem row22a204n4 : Block 22 204 4 :=
  @merge 22 204 2 2 row22a204n2 row22a206n2

theorem row22a200n8 : Block 22 200 8 :=
  @merge 22 200 4 4 row22a200n4 row22a204n4

theorem row22a192n16 : Block 22 192 16 :=
  @merge 22 192 8 8 row22a192n8 row22a200n8

theorem row22a176n32 : Block 22 176 32 :=
  @merge 22 176 16 16 row22a176n16 row22a192n16

theorem s22a208u0 : After 22 208 0 21 :=
  after_end 208 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a208u0)

theorem row22a208n1 : Block 22 208 1 :=
  after_row 208 21 (by decide) s22a208u0

theorem s22a209u0 : After 22 209 0 21 :=
  after_end 209 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a209u0)

theorem row22a209n1 : Block 22 209 1 :=
  after_row 209 21 (by decide) s22a209u0

theorem row22a208n2 : Block 22 208 2 :=
  @merge 22 208 1 1 row22a208n1 row22a209n1

theorem s22a210u0 : After 22 210 0 21 :=
  after_end 210 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a210u0)

theorem row22a210n1 : Block 22 210 1 :=
  after_row 210 21 (by decide) s22a210u0

theorem s22a211u0 : After 22 211 0 21 :=
  after_end 211 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a211u0)

theorem row22a211n1 : Block 22 211 1 :=
  after_row 211 21 (by decide) s22a211u0

theorem row22a210n2 : Block 22 210 2 :=
  @merge 22 210 1 1 row22a210n1 row22a211n1

theorem row22a208n4 : Block 22 208 4 :=
  @merge 22 208 2 2 row22a208n2 row22a210n2

theorem s22a212u0 : After 22 212 0 21 :=
  after_end 212 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a212u0)

theorem row22a212n1 : Block 22 212 1 :=
  after_row 212 21 (by decide) s22a212u0

theorem s22a213u0 : After 22 213 0 21 :=
  after_end 213 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a213u0)

theorem row22a213n1 : Block 22 213 1 :=
  after_row 213 21 (by decide) s22a213u0

theorem row22a212n2 : Block 22 212 2 :=
  @merge 22 212 1 1 row22a212n1 row22a213n1

theorem s22a214u0 : After 22 214 0 21 :=
  after_end 214 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a214u0)

theorem row22a214n1 : Block 22 214 1 :=
  after_row 214 21 (by decide) s22a214u0

theorem s22a215u0 : After 22 215 0 21 :=
  after_end 215 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a215u0)

theorem row22a215n1 : Block 22 215 1 :=
  after_row 215 21 (by decide) s22a215u0

theorem row22a214n2 : Block 22 214 2 :=
  @merge 22 214 1 1 row22a214n1 row22a215n1

theorem row22a212n4 : Block 22 212 4 :=
  @merge 22 212 2 2 row22a212n2 row22a214n2

theorem row22a208n8 : Block 22 208 8 :=
  @merge 22 208 4 4 row22a208n4 row22a212n4

theorem s22a216u0 : After 22 216 0 21 :=
  after_end 216 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a216u0)

theorem row22a216n1 : Block 22 216 1 :=
  after_row 216 21 (by decide) s22a216u0

theorem s22a217u0 : After 22 217 0 21 :=
  after_end 217 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a217u0)

theorem row22a217n1 : Block 22 217 1 :=
  after_row 217 21 (by decide) s22a217u0

theorem row22a216n2 : Block 22 216 2 :=
  @merge 22 216 1 1 row22a216n1 row22a217n1

theorem s22a218u0 : After 22 218 0 21 :=
  after_end 218 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a218u0)

theorem row22a218n1 : Block 22 218 1 :=
  after_row 218 21 (by decide) s22a218u0

theorem s22a219u0 : After 22 219 0 21 :=
  after_end 219 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a219u0)

theorem row22a219n1 : Block 22 219 1 :=
  after_row 219 21 (by decide) s22a219u0

theorem row22a218n2 : Block 22 218 2 :=
  @merge 22 218 1 1 row22a218n1 row22a219n1

theorem row22a216n4 : Block 22 216 4 :=
  @merge 22 216 2 2 row22a216n2 row22a218n2

theorem s22a220u0 : After 22 220 0 21 :=
  after_end 220 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a220u0)

theorem row22a220n1 : Block 22 220 1 :=
  after_row 220 21 (by decide) s22a220u0

theorem s22a221u0 : After 22 221 0 21 :=
  after_end 221 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a221u0)

theorem row22a221n1 : Block 22 221 1 :=
  after_row 221 21 (by decide) s22a221u0

theorem row22a220n2 : Block 22 220 2 :=
  @merge 22 220 1 1 row22a220n1 row22a221n1

theorem s22a222u0 : After 22 222 0 21 :=
  after_end 222 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a222u0)

theorem row22a222n1 : Block 22 222 1 :=
  after_row 222 21 (by decide) s22a222u0

theorem s22a223u0 : After 22 223 0 21 :=
  after_end 223 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a223u0)

theorem row22a223n1 : Block 22 223 1 :=
  after_row 223 21 (by decide) s22a223u0

theorem row22a222n2 : Block 22 222 2 :=
  @merge 22 222 1 1 row22a222n1 row22a223n1

theorem row22a220n4 : Block 22 220 4 :=
  @merge 22 220 2 2 row22a220n2 row22a222n2

theorem row22a216n8 : Block 22 216 8 :=
  @merge 22 216 4 4 row22a216n4 row22a220n4

theorem row22a208n16 : Block 22 208 16 :=
  @merge 22 208 8 8 row22a208n8 row22a216n8

theorem s22a224u0 : After 22 224 0 21 :=
  after_end 224 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a224u0)

theorem row22a224n1 : Block 22 224 1 :=
  after_row 224 21 (by decide) s22a224u0

theorem s22a225u0 : After 22 225 0 21 :=
  after_end 225 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a225u0)

theorem row22a225n1 : Block 22 225 1 :=
  after_row 225 21 (by decide) s22a225u0

theorem row22a224n2 : Block 22 224 2 :=
  @merge 22 224 1 1 row22a224n1 row22a225n1

theorem s22a226u0 : After 22 226 0 21 :=
  after_end 226 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a226u0)

theorem row22a226n1 : Block 22 226 1 :=
  after_row 226 21 (by decide) s22a226u0

theorem s22a227u0 : After 22 227 0 21 :=
  after_end 227 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a227u0)

theorem row22a227n1 : Block 22 227 1 :=
  after_row 227 21 (by decide) s22a227u0

theorem row22a226n2 : Block 22 226 2 :=
  @merge 22 226 1 1 row22a226n1 row22a227n1

theorem row22a224n4 : Block 22 224 4 :=
  @merge 22 224 2 2 row22a224n2 row22a226n2

theorem s22a228u0 : After 22 228 0 21 :=
  after_end 228 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a228u0)

theorem row22a228n1 : Block 22 228 1 :=
  after_row 228 21 (by decide) s22a228u0

theorem s22a229u0 : After 22 229 0 21 :=
  after_end 229 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a229u0)

theorem row22a229n1 : Block 22 229 1 :=
  after_row 229 21 (by decide) s22a229u0

theorem row22a228n2 : Block 22 228 2 :=
  @merge 22 228 1 1 row22a228n1 row22a229n1

theorem s22a230u0 : After 22 230 0 21 :=
  after_end 230 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a230u0)

theorem row22a230n1 : Block 22 230 1 :=
  after_row 230 21 (by decide) s22a230u0

theorem s22a231u0 : After 22 231 0 21 :=
  after_end 231 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a231u0)

theorem row22a231n1 : Block 22 231 1 :=
  after_row 231 21 (by decide) s22a231u0

theorem row22a230n2 : Block 22 230 2 :=
  @merge 22 230 1 1 row22a230n1 row22a231n1

theorem row22a228n4 : Block 22 228 4 :=
  @merge 22 228 2 2 row22a228n2 row22a230n2

theorem row22a224n8 : Block 22 224 8 :=
  @merge 22 224 4 4 row22a224n4 row22a228n4

theorem s22a232u0 : After 22 232 0 21 :=
  after_end 232 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a232u0)

theorem row22a232n1 : Block 22 232 1 :=
  after_row 232 21 (by decide) s22a232u0

theorem s22a233u0 : After 22 233 0 21 :=
  after_end 233 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a233u0)

theorem row22a233n1 : Block 22 233 1 :=
  after_row 233 21 (by decide) s22a233u0

theorem row22a232n2 : Block 22 232 2 :=
  @merge 22 232 1 1 row22a232n1 row22a233n1

theorem s22a234u0 : After 22 234 0 21 :=
  after_end 234 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a234u0)

theorem row22a234n1 : Block 22 234 1 :=
  after_row 234 21 (by decide) s22a234u0

theorem s22a235u0 : After 22 235 0 21 :=
  after_end 235 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a235u0)

theorem row22a235n1 : Block 22 235 1 :=
  after_row 235 21 (by decide) s22a235u0

theorem row22a234n2 : Block 22 234 2 :=
  @merge 22 234 1 1 row22a234n1 row22a235n1

theorem row22a232n4 : Block 22 232 4 :=
  @merge 22 232 2 2 row22a232n2 row22a234n2

theorem s22a236u0 : After 22 236 0 21 :=
  after_end 236 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a236u0)

theorem row22a236n1 : Block 22 236 1 :=
  after_row 236 21 (by decide) s22a236u0

theorem s22a237u0 : After 22 237 0 21 :=
  after_end 237 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a237u0)

theorem row22a237n1 : Block 22 237 1 :=
  after_row 237 21 (by decide) s22a237u0

theorem row22a236n2 : Block 22 236 2 :=
  @merge 22 236 1 1 row22a236n1 row22a237n1

theorem s22a238u0 : After 22 238 0 21 :=
  after_end 238 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a238u0)

theorem row22a238n1 : Block 22 238 1 :=
  after_row 238 21 (by decide) s22a238u0

theorem s22a239u0 : After 22 239 0 21 :=
  after_end 239 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a239u0)

theorem row22a239n1 : Block 22 239 1 :=
  after_row 239 21 (by decide) s22a239u0

theorem s22a240u0 : After 22 240 0 21 :=
  after_end 240 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a240u0)

theorem row22a240n1 : Block 22 240 1 :=
  after_row 240 21 (by decide) s22a240u0

theorem row22a239n2 : Block 22 239 2 :=
  @merge 22 239 1 1 row22a239n1 row22a240n1

theorem row22a238n3 : Block 22 238 3 :=
  @merge 22 238 1 2 row22a238n1 row22a239n2

theorem row22a236n5 : Block 22 236 5 :=
  @merge 22 236 2 3 row22a236n2 row22a238n3

theorem row22a232n9 : Block 22 232 9 :=
  @merge 22 232 4 5 row22a232n4 row22a236n5

theorem row22a224n17 : Block 22 224 17 :=
  @merge 22 224 8 9 row22a224n8 row22a232n9

theorem row22a208n33 : Block 22 208 33 :=
  @merge 22 208 16 17 row22a208n16 row22a224n17

theorem row22a176n65 : Block 22 176 65 :=
  @merge 22 176 32 33 row22a176n32 row22a208n33

theorem s22a241u0 : After 22 241 0 21 :=
  after_end 241 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a241u0)

theorem row22a241n1 : Block 22 241 1 :=
  after_row 241 21 (by decide) s22a241u0

theorem s22a242u0 : After 22 242 0 21 :=
  after_end 242 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a242u0)

theorem row22a242n1 : Block 22 242 1 :=
  after_row 242 21 (by decide) s22a242u0

theorem row22a241n2 : Block 22 241 2 :=
  @merge 22 241 1 1 row22a241n1 row22a242n1

theorem s22a243u0 : After 22 243 0 21 :=
  after_end 243 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a243u0)

theorem row22a243n1 : Block 22 243 1 :=
  after_row 243 21 (by decide) s22a243u0

theorem s22a244u0 : After 22 244 0 21 :=
  after_end 244 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a244u0)

theorem row22a244n1 : Block 22 244 1 :=
  after_row 244 21 (by decide) s22a244u0

theorem row22a243n2 : Block 22 243 2 :=
  @merge 22 243 1 1 row22a243n1 row22a244n1

theorem row22a241n4 : Block 22 241 4 :=
  @merge 22 241 2 2 row22a241n2 row22a243n2

theorem s22a245u0 : After 22 245 0 21 :=
  after_end 245 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a245u0)

theorem row22a245n1 : Block 22 245 1 :=
  after_row 245 21 (by decide) s22a245u0

theorem s22a246u0 : After 22 246 0 21 :=
  after_end 246 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a246u0)

theorem row22a246n1 : Block 22 246 1 :=
  after_row 246 21 (by decide) s22a246u0

theorem row22a245n2 : Block 22 245 2 :=
  @merge 22 245 1 1 row22a245n1 row22a246n1

theorem s22a247u0 : After 22 247 0 21 :=
  after_end 247 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a247u0)

theorem row22a247n1 : Block 22 247 1 :=
  after_row 247 21 (by decide) s22a247u0

theorem s22a248u0 : After 22 248 0 21 :=
  after_end 248 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a248u0)

theorem row22a248n1 : Block 22 248 1 :=
  after_row 248 21 (by decide) s22a248u0

theorem row22a247n2 : Block 22 247 2 :=
  @merge 22 247 1 1 row22a247n1 row22a248n1

theorem row22a245n4 : Block 22 245 4 :=
  @merge 22 245 2 2 row22a245n2 row22a247n2

theorem row22a241n8 : Block 22 241 8 :=
  @merge 22 241 4 4 row22a241n4 row22a245n4

theorem s22a249u0 : After 22 249 0 21 :=
  after_end 249 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a249u0)

theorem row22a249n1 : Block 22 249 1 :=
  after_row 249 21 (by decide) s22a249u0

theorem s22a250u0 : After 22 250 0 21 :=
  after_end 250 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a250u0)

theorem row22a250n1 : Block 22 250 1 :=
  after_row 250 21 (by decide) s22a250u0

theorem row22a249n2 : Block 22 249 2 :=
  @merge 22 249 1 1 row22a249n1 row22a250n1

theorem s22a251u0 : After 22 251 0 21 :=
  after_end 251 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a251u0)

theorem row22a251n1 : Block 22 251 1 :=
  after_row 251 21 (by decide) s22a251u0

theorem s22a252u0 : After 22 252 0 21 :=
  after_end 252 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a252u0)

theorem row22a252n1 : Block 22 252 1 :=
  after_row 252 21 (by decide) s22a252u0

theorem row22a251n2 : Block 22 251 2 :=
  @merge 22 251 1 1 row22a251n1 row22a252n1

theorem row22a249n4 : Block 22 249 4 :=
  @merge 22 249 2 2 row22a249n2 row22a251n2

theorem s22a253u0 : After 22 253 0 21 :=
  after_end 253 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a253u0)

theorem row22a253n1 : Block 22 253 1 :=
  after_row 253 21 (by decide) s22a253u0

theorem s22a254u0 : After 22 254 0 21 :=
  after_end 254 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a254u0)

theorem row22a254n1 : Block 22 254 1 :=
  after_row 254 21 (by decide) s22a254u0

theorem row22a253n2 : Block 22 253 2 :=
  @merge 22 253 1 1 row22a253n1 row22a254n1

theorem s22a255u0 : After 22 255 0 21 :=
  after_end 255 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a255u0)

theorem row22a255n1 : Block 22 255 1 :=
  after_row 255 21 (by decide) s22a255u0

theorem s22a256u0 : After 22 256 0 21 :=
  after_end 256 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a256u0)

theorem row22a256n1 : Block 22 256 1 :=
  after_row 256 21 (by decide) s22a256u0

theorem row22a255n2 : Block 22 255 2 :=
  @merge 22 255 1 1 row22a255n1 row22a256n1

theorem row22a253n4 : Block 22 253 4 :=
  @merge 22 253 2 2 row22a253n2 row22a255n2

theorem row22a249n8 : Block 22 249 8 :=
  @merge 22 249 4 4 row22a249n4 row22a253n4

theorem row22a241n16 : Block 22 241 16 :=
  @merge 22 241 8 8 row22a241n8 row22a249n8

theorem s22a257u0 : After 22 257 0 21 :=
  after_end 257 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a257u0)

theorem row22a257n1 : Block 22 257 1 :=
  after_row 257 21 (by decide) s22a257u0

theorem s22a258u0 : After 22 258 0 21 :=
  after_end 258 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a258u0)

theorem row22a258n1 : Block 22 258 1 :=
  after_row 258 21 (by decide) s22a258u0

theorem row22a257n2 : Block 22 257 2 :=
  @merge 22 257 1 1 row22a257n1 row22a258n1

theorem s22a259u0 : After 22 259 0 21 :=
  after_end 259 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a259u0)

theorem row22a259n1 : Block 22 259 1 :=
  after_row 259 21 (by decide) s22a259u0

theorem s22a260u0 : After 22 260 0 21 :=
  after_end 260 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a260u0)

theorem row22a260n1 : Block 22 260 1 :=
  after_row 260 21 (by decide) s22a260u0

theorem row22a259n2 : Block 22 259 2 :=
  @merge 22 259 1 1 row22a259n1 row22a260n1

theorem row22a257n4 : Block 22 257 4 :=
  @merge 22 257 2 2 row22a257n2 row22a259n2

theorem s22a261u0 : After 22 261 0 21 :=
  after_end 261 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a261u0)

theorem row22a261n1 : Block 22 261 1 :=
  after_row 261 21 (by decide) s22a261u0

theorem s22a262u0 : After 22 262 0 21 :=
  after_end 262 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a262u0)

theorem row22a262n1 : Block 22 262 1 :=
  after_row 262 21 (by decide) s22a262u0

theorem row22a261n2 : Block 22 261 2 :=
  @merge 22 261 1 1 row22a261n1 row22a262n1

theorem s22a263u0 : After 22 263 0 21 :=
  after_end 263 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a263u0)

theorem row22a263n1 : Block 22 263 1 :=
  after_row 263 21 (by decide) s22a263u0

theorem s22a264u0 : After 22 264 0 21 :=
  after_end 264 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a264u0)

theorem row22a264n1 : Block 22 264 1 :=
  after_row 264 21 (by decide) s22a264u0

theorem row22a263n2 : Block 22 263 2 :=
  @merge 22 263 1 1 row22a263n1 row22a264n1

theorem row22a261n4 : Block 22 261 4 :=
  @merge 22 261 2 2 row22a261n2 row22a263n2

theorem row22a257n8 : Block 22 257 8 :=
  @merge 22 257 4 4 row22a257n4 row22a261n4

theorem s22a265u0 : After 22 265 0 21 :=
  after_end 265 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a265u0)

theorem row22a265n1 : Block 22 265 1 :=
  after_row 265 21 (by decide) s22a265u0

theorem s22a266u0 : After 22 266 0 21 :=
  after_end 266 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a266u0)

theorem row22a266n1 : Block 22 266 1 :=
  after_row 266 21 (by decide) s22a266u0

theorem row22a265n2 : Block 22 265 2 :=
  @merge 22 265 1 1 row22a265n1 row22a266n1

theorem s22a267u0 : After 22 267 0 21 :=
  after_end 267 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a267u0)

theorem row22a267n1 : Block 22 267 1 :=
  after_row 267 21 (by decide) s22a267u0

theorem s22a268u0 : After 22 268 0 21 :=
  after_end 268 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a268u0)

theorem row22a268n1 : Block 22 268 1 :=
  after_row 268 21 (by decide) s22a268u0

theorem row22a267n2 : Block 22 267 2 :=
  @merge 22 267 1 1 row22a267n1 row22a268n1

theorem row22a265n4 : Block 22 265 4 :=
  @merge 22 265 2 2 row22a265n2 row22a267n2

theorem s22a269u0 : After 22 269 0 21 :=
  after_end 269 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a269u0)

theorem row22a269n1 : Block 22 269 1 :=
  after_row 269 21 (by decide) s22a269u0

theorem s22a270u0 : After 22 270 0 21 :=
  after_end 270 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a270u0)

theorem row22a270n1 : Block 22 270 1 :=
  after_row 270 21 (by decide) s22a270u0

theorem row22a269n2 : Block 22 269 2 :=
  @merge 22 269 1 1 row22a269n1 row22a270n1

theorem s22a271u0 : After 22 271 0 21 :=
  after_end 271 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a271u0)

theorem row22a271n1 : Block 22 271 1 :=
  after_row 271 21 (by decide) s22a271u0

theorem s22a272u0 : After 22 272 0 21 :=
  after_end 272 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a272u0)

theorem row22a272n1 : Block 22 272 1 :=
  after_row 272 21 (by decide) s22a272u0

theorem row22a271n2 : Block 22 271 2 :=
  @merge 22 271 1 1 row22a271n1 row22a272n1

theorem row22a269n4 : Block 22 269 4 :=
  @merge 22 269 2 2 row22a269n2 row22a271n2

theorem row22a265n8 : Block 22 265 8 :=
  @merge 22 265 4 4 row22a265n4 row22a269n4

theorem row22a257n16 : Block 22 257 16 :=
  @merge 22 257 8 8 row22a257n8 row22a265n8

theorem row22a241n32 : Block 22 241 32 :=
  @merge 22 241 16 16 row22a241n16 row22a257n16

theorem s22a273u0 : After 22 273 0 21 :=
  after_end 273 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a273u0)

theorem row22a273n1 : Block 22 273 1 :=
  after_row 273 21 (by decide) s22a273u0

theorem s22a274u0 : After 22 274 0 21 :=
  after_end 274 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a274u0)

theorem row22a274n1 : Block 22 274 1 :=
  after_row 274 21 (by decide) s22a274u0

theorem row22a273n2 : Block 22 273 2 :=
  @merge 22 273 1 1 row22a273n1 row22a274n1

theorem s22a275u0 : After 22 275 0 21 :=
  after_end 275 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a275u0)

theorem row22a275n1 : Block 22 275 1 :=
  after_row 275 21 (by decide) s22a275u0

theorem s22a276u0 : After 22 276 0 21 :=
  after_end 276 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a276u0)

theorem row22a276n1 : Block 22 276 1 :=
  after_row 276 21 (by decide) s22a276u0

theorem row22a275n2 : Block 22 275 2 :=
  @merge 22 275 1 1 row22a275n1 row22a276n1

theorem row22a273n4 : Block 22 273 4 :=
  @merge 22 273 2 2 row22a273n2 row22a275n2

theorem s22a277u0 : After 22 277 0 21 :=
  after_end 277 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a277u0)

theorem row22a277n1 : Block 22 277 1 :=
  after_row 277 21 (by decide) s22a277u0

theorem s22a278u0 : After 22 278 0 21 :=
  after_end 278 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a278u0)

theorem row22a278n1 : Block 22 278 1 :=
  after_row 278 21 (by decide) s22a278u0

theorem row22a277n2 : Block 22 277 2 :=
  @merge 22 277 1 1 row22a277n1 row22a278n1

theorem s22a279u0 : After 22 279 0 21 :=
  after_end 279 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a279u0)

theorem row22a279n1 : Block 22 279 1 :=
  after_row 279 21 (by decide) s22a279u0

theorem s22a280u0 : After 22 280 0 21 :=
  after_end 280 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a280u0)

theorem row22a280n1 : Block 22 280 1 :=
  after_row 280 21 (by decide) s22a280u0

theorem row22a279n2 : Block 22 279 2 :=
  @merge 22 279 1 1 row22a279n1 row22a280n1

theorem row22a277n4 : Block 22 277 4 :=
  @merge 22 277 2 2 row22a277n2 row22a279n2

theorem row22a273n8 : Block 22 273 8 :=
  @merge 22 273 4 4 row22a273n4 row22a277n4

theorem s22a281u0 : After 22 281 0 21 :=
  after_end 281 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a281u0)

theorem row22a281n1 : Block 22 281 1 :=
  after_row 281 21 (by decide) s22a281u0

theorem s22a282u0 : After 22 282 0 21 :=
  after_end 282 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a282u0)

theorem row22a282n1 : Block 22 282 1 :=
  after_row 282 21 (by decide) s22a282u0

theorem row22a281n2 : Block 22 281 2 :=
  @merge 22 281 1 1 row22a281n1 row22a282n1

theorem s22a283u0 : After 22 283 0 21 :=
  after_end 283 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a283u0)

theorem row22a283n1 : Block 22 283 1 :=
  after_row 283 21 (by decide) s22a283u0

theorem s22a284u0 : After 22 284 0 21 :=
  after_end 284 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a284u0)

theorem row22a284n1 : Block 22 284 1 :=
  after_row 284 21 (by decide) s22a284u0

theorem row22a283n2 : Block 22 283 2 :=
  @merge 22 283 1 1 row22a283n1 row22a284n1

theorem row22a281n4 : Block 22 281 4 :=
  @merge 22 281 2 2 row22a281n2 row22a283n2

theorem s22a285u0 : After 22 285 0 21 :=
  after_end 285 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a285u0)

theorem row22a285n1 : Block 22 285 1 :=
  after_row 285 21 (by decide) s22a285u0

theorem s22a286u0 : After 22 286 0 21 :=
  after_end 286 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a286u0)

theorem row22a286n1 : Block 22 286 1 :=
  after_row 286 21 (by decide) s22a286u0

theorem row22a285n2 : Block 22 285 2 :=
  @merge 22 285 1 1 row22a285n1 row22a286n1

theorem s22a287u0 : After 22 287 0 21 :=
  after_end 287 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a287u0)

theorem row22a287n1 : Block 22 287 1 :=
  after_row 287 21 (by decide) s22a287u0

theorem s22a288u0 : After 22 288 0 21 :=
  after_end 288 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a288u0)

theorem row22a288n1 : Block 22 288 1 :=
  after_row 288 21 (by decide) s22a288u0

theorem row22a287n2 : Block 22 287 2 :=
  @merge 22 287 1 1 row22a287n1 row22a288n1

theorem row22a285n4 : Block 22 285 4 :=
  @merge 22 285 2 2 row22a285n2 row22a287n2

theorem row22a281n8 : Block 22 281 8 :=
  @merge 22 281 4 4 row22a281n4 row22a285n4

theorem row22a273n16 : Block 22 273 16 :=
  @merge 22 273 8 8 row22a273n8 row22a281n8

theorem s22a289u0 : After 22 289 0 21 :=
  after_end 289 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a289u0)

theorem row22a289n1 : Block 22 289 1 :=
  after_row 289 21 (by decide) s22a289u0

theorem s22a290u0 : After 22 290 0 21 :=
  after_end 290 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a290u0)

theorem row22a290n1 : Block 22 290 1 :=
  after_row 290 21 (by decide) s22a290u0

theorem row22a289n2 : Block 22 289 2 :=
  @merge 22 289 1 1 row22a289n1 row22a290n1

theorem s22a291u0 : After 22 291 0 21 :=
  after_end 291 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a291u0)

theorem row22a291n1 : Block 22 291 1 :=
  after_row 291 21 (by decide) s22a291u0

theorem s22a292u0 : After 22 292 0 21 :=
  after_end 292 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a292u0)

theorem row22a292n1 : Block 22 292 1 :=
  after_row 292 21 (by decide) s22a292u0

theorem row22a291n2 : Block 22 291 2 :=
  @merge 22 291 1 1 row22a291n1 row22a292n1

theorem row22a289n4 : Block 22 289 4 :=
  @merge 22 289 2 2 row22a289n2 row22a291n2

theorem s22a293u0 : After 22 293 0 21 :=
  after_end 293 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a293u0)

theorem row22a293n1 : Block 22 293 1 :=
  after_row 293 21 (by decide) s22a293u0

theorem s22a294u0 : After 22 294 0 21 :=
  after_end 294 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a294u0)

theorem row22a294n1 : Block 22 294 1 :=
  after_row 294 21 (by decide) s22a294u0

theorem row22a293n2 : Block 22 293 2 :=
  @merge 22 293 1 1 row22a293n1 row22a294n1

theorem s22a295u0 : After 22 295 0 21 :=
  after_end 295 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a295u0)

theorem row22a295n1 : Block 22 295 1 :=
  after_row 295 21 (by decide) s22a295u0

theorem s22a296u0 : After 22 296 0 21 :=
  after_end 296 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a296u0)

theorem row22a296n1 : Block 22 296 1 :=
  after_row 296 21 (by decide) s22a296u0

theorem row22a295n2 : Block 22 295 2 :=
  @merge 22 295 1 1 row22a295n1 row22a296n1

theorem row22a293n4 : Block 22 293 4 :=
  @merge 22 293 2 2 row22a293n2 row22a295n2

theorem row22a289n8 : Block 22 289 8 :=
  @merge 22 289 4 4 row22a289n4 row22a293n4

theorem s22a297u0 : After 22 297 0 21 :=
  after_end 297 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a297u0)

theorem row22a297n1 : Block 22 297 1 :=
  after_row 297 21 (by decide) s22a297u0

theorem s22a298u0 : After 22 298 0 21 :=
  after_end 298 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a298u0)

theorem row22a298n1 : Block 22 298 1 :=
  after_row 298 21 (by decide) s22a298u0

theorem row22a297n2 : Block 22 297 2 :=
  @merge 22 297 1 1 row22a297n1 row22a298n1

theorem s22a299u0 : After 22 299 0 21 :=
  after_end 299 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a299u0)

theorem row22a299n1 : Block 22 299 1 :=
  after_row 299 21 (by decide) s22a299u0

theorem s22a300u0 : After 22 300 0 21 :=
  after_end 300 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a300u0)

theorem row22a300n1 : Block 22 300 1 :=
  after_row 300 21 (by decide) s22a300u0

theorem row22a299n2 : Block 22 299 2 :=
  @merge 22 299 1 1 row22a299n1 row22a300n1

theorem row22a297n4 : Block 22 297 4 :=
  @merge 22 297 2 2 row22a297n2 row22a299n2

theorem s22a301u0 : After 22 301 0 21 :=
  after_end 301 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a301u0)

theorem row22a301n1 : Block 22 301 1 :=
  after_row 301 21 (by decide) s22a301u0

theorem s22a302u0 : After 22 302 0 21 :=
  after_end 302 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a302u0)

theorem row22a302n1 : Block 22 302 1 :=
  after_row 302 21 (by decide) s22a302u0

theorem row22a301n2 : Block 22 301 2 :=
  @merge 22 301 1 1 row22a301n1 row22a302n1

theorem s22a303u0 : After 22 303 0 21 :=
  after_end 303 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a303u0)

theorem row22a303n1 : Block 22 303 1 :=
  after_row 303 21 (by decide) s22a303u0

theorem s22a304u0 : After 22 304 0 21 :=
  after_end 304 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a304u0)

theorem row22a304n1 : Block 22 304 1 :=
  after_row 304 21 (by decide) s22a304u0

theorem s22a305u0 : After 22 305 0 21 :=
  after_end 305 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a305u0)

theorem row22a305n1 : Block 22 305 1 :=
  after_row 305 21 (by decide) s22a305u0

theorem row22a304n2 : Block 22 304 2 :=
  @merge 22 304 1 1 row22a304n1 row22a305n1

theorem row22a303n3 : Block 22 303 3 :=
  @merge 22 303 1 2 row22a303n1 row22a304n2

theorem row22a301n5 : Block 22 301 5 :=
  @merge 22 301 2 3 row22a301n2 row22a303n3

theorem row22a297n9 : Block 22 297 9 :=
  @merge 22 297 4 5 row22a297n4 row22a301n5

theorem row22a289n17 : Block 22 289 17 :=
  @merge 22 289 8 9 row22a289n8 row22a297n9

theorem row22a273n33 : Block 22 273 33 :=
  @merge 22 273 16 17 row22a273n16 row22a289n17

theorem row22a241n65 : Block 22 241 65 :=
  @merge 22 241 32 33 row22a241n32 row22a273n33

theorem s22a306u0 : After 22 306 0 21 :=
  after_end 306 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a306u0)

theorem row22a306n1 : Block 22 306 1 :=
  after_row 306 21 (by decide) s22a306u0

theorem s22a307u0 : After 22 307 0 21 :=
  after_end 307 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a307u0)

theorem row22a307n1 : Block 22 307 1 :=
  after_row 307 21 (by decide) s22a307u0

theorem s22a308u0 : After 22 308 0 21 :=
  after_end 308 0 21 (by decide) (by decide) (Light.liftFew Light.cs22a308u0)

theorem row22a308n1 : Block 22 308 1 :=
  after_row 308 21 (by decide) s22a308u0

theorem row22a307n2 : Block 22 307 2 :=
  @merge 22 307 1 1 row22a307n1 row22a308n1

theorem row22a306n3 : Block 22 306 3 :=
  @merge 22 306 1 2 row22a306n1 row22a307n2

theorem row22a46n130 : Block 22 46 130 :=
  @merge 22 46 65 65 row22a46n65 row22a111n65

theorem row22a241n68 : Block 22 241 68 :=
  @merge 22 241 65 3 row22a241n65 row22a306n3

theorem row22a176n133 : Block 22 176 133 :=
  @merge 22 176 65 68 row22a176n65 row22a241n68

theorem row22a46n263 : Block 22 46 263 :=
  @merge 22 46 130 133 row22a46n130 row22a176n133

theorem s23a48u0 : After 23 48 0 22 :=
  after_end 48 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a48u0)

theorem row23a48n1 : Block 23 48 1 :=
  after_row 48 22 (by decide) s23a48u0

theorem s23a49u0 : After 23 49 0 22 :=
  after_end 49 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a49u0)

theorem row23a49n1 : Block 23 49 1 :=
  after_row 49 22 (by decide) s23a49u0

theorem row23a48n2 : Block 23 48 2 :=
  @merge 23 48 1 1 row23a48n1 row23a49n1

theorem s23a50u0 : After 23 50 0 22 :=
  after_end 50 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a50u0)

theorem row23a50n1 : Block 23 50 1 :=
  after_row 50 22 (by decide) s23a50u0

theorem s23a51u0 : After 23 51 0 22 :=
  after_end 51 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a51u0)

theorem row23a51n1 : Block 23 51 1 :=
  after_row 51 22 (by decide) s23a51u0

theorem row23a50n2 : Block 23 50 2 :=
  @merge 23 50 1 1 row23a50n1 row23a51n1

theorem row23a48n4 : Block 23 48 4 :=
  @merge 23 48 2 2 row23a48n2 row23a50n2

theorem s23a52u0 : After 23 52 0 22 :=
  after_end 52 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a52u0)

theorem row23a52n1 : Block 23 52 1 :=
  after_row 52 22 (by decide) s23a52u0

theorem s23a53u0 : After 23 53 0 22 :=
  after_end 53 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a53u0)

theorem row23a53n1 : Block 23 53 1 :=
  after_row 53 22 (by decide) s23a53u0

theorem row23a52n2 : Block 23 52 2 :=
  @merge 23 52 1 1 row23a52n1 row23a53n1

theorem s23a54u0 : After 23 54 0 22 :=
  after_end 54 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a54u0)

theorem row23a54n1 : Block 23 54 1 :=
  after_row 54 22 (by decide) s23a54u0

theorem s23a55u0 : After 23 55 0 22 :=
  after_end 55 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a55u0)

theorem row23a55n1 : Block 23 55 1 :=
  after_row 55 22 (by decide) s23a55u0

theorem row23a54n2 : Block 23 54 2 :=
  @merge 23 54 1 1 row23a54n1 row23a55n1

theorem row23a52n4 : Block 23 52 4 :=
  @merge 23 52 2 2 row23a52n2 row23a54n2

theorem row23a48n8 : Block 23 48 8 :=
  @merge 23 48 4 4 row23a48n4 row23a52n4

theorem s23a56u0 : After 23 56 0 22 :=
  after_end 56 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a56u0)

theorem row23a56n1 : Block 23 56 1 :=
  after_row 56 22 (by decide) s23a56u0

theorem s23a57u0 : After 23 57 0 22 :=
  after_end 57 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a57u0)

theorem row23a57n1 : Block 23 57 1 :=
  after_row 57 22 (by decide) s23a57u0

theorem row23a56n2 : Block 23 56 2 :=
  @merge 23 56 1 1 row23a56n1 row23a57n1

theorem s23a58u0 : After 23 58 0 22 :=
  after_end 58 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a58u0)

theorem row23a58n1 : Block 23 58 1 :=
  after_row 58 22 (by decide) s23a58u0

theorem s23a59u0 : After 23 59 0 22 :=
  after_end 59 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a59u0)

theorem row23a59n1 : Block 23 59 1 :=
  after_row 59 22 (by decide) s23a59u0

theorem row23a58n2 : Block 23 58 2 :=
  @merge 23 58 1 1 row23a58n1 row23a59n1

theorem row23a56n4 : Block 23 56 4 :=
  @merge 23 56 2 2 row23a56n2 row23a58n2

theorem s23a60u0 : After 23 60 0 22 :=
  after_end 60 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a60u0)

theorem row23a60n1 : Block 23 60 1 :=
  after_row 60 22 (by decide) s23a60u0

theorem s23a61u0 : After 23 61 0 22 :=
  after_end 61 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a61u0)

theorem row23a61n1 : Block 23 61 1 :=
  after_row 61 22 (by decide) s23a61u0

theorem row23a60n2 : Block 23 60 2 :=
  @merge 23 60 1 1 row23a60n1 row23a61n1

theorem s23a62u0 : After 23 62 0 22 :=
  after_end 62 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a62u0)

theorem row23a62n1 : Block 23 62 1 :=
  after_row 62 22 (by decide) s23a62u0

theorem s23a63u0 : After 23 63 0 22 :=
  after_end 63 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a63u0)

theorem row23a63n1 : Block 23 63 1 :=
  after_row 63 22 (by decide) s23a63u0

theorem row23a62n2 : Block 23 62 2 :=
  @merge 23 62 1 1 row23a62n1 row23a63n1

theorem row23a60n4 : Block 23 60 4 :=
  @merge 23 60 2 2 row23a60n2 row23a62n2

theorem row23a56n8 : Block 23 56 8 :=
  @merge 23 56 4 4 row23a56n4 row23a60n4

theorem row23a48n16 : Block 23 48 16 :=
  @merge 23 48 8 8 row23a48n8 row23a56n8

theorem s23a64u0 : After 23 64 0 22 :=
  after_end 64 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a64u0)

theorem row23a64n1 : Block 23 64 1 :=
  after_row 64 22 (by decide) s23a64u0

theorem s23a65u0 : After 23 65 0 22 :=
  after_end 65 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a65u0)

theorem row23a65n1 : Block 23 65 1 :=
  after_row 65 22 (by decide) s23a65u0

theorem row23a64n2 : Block 23 64 2 :=
  @merge 23 64 1 1 row23a64n1 row23a65n1

theorem s23a66u0 : After 23 66 0 22 :=
  after_end 66 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a66u0)

theorem row23a66n1 : Block 23 66 1 :=
  after_row 66 22 (by decide) s23a66u0

theorem s23a67u0 : After 23 67 0 22 :=
  after_end 67 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a67u0)

theorem row23a67n1 : Block 23 67 1 :=
  after_row 67 22 (by decide) s23a67u0

theorem row23a66n2 : Block 23 66 2 :=
  @merge 23 66 1 1 row23a66n1 row23a67n1

theorem row23a64n4 : Block 23 64 4 :=
  @merge 23 64 2 2 row23a64n2 row23a66n2

theorem s23a68u0 : After 23 68 0 22 :=
  after_end 68 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a68u0)

theorem row23a68n1 : Block 23 68 1 :=
  after_row 68 22 (by decide) s23a68u0

theorem s23a69u0 : After 23 69 0 22 :=
  after_end 69 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a69u0)

theorem row23a69n1 : Block 23 69 1 :=
  after_row 69 22 (by decide) s23a69u0

theorem row23a68n2 : Block 23 68 2 :=
  @merge 23 68 1 1 row23a68n1 row23a69n1

theorem s23a70u0 : After 23 70 0 22 :=
  after_end 70 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a70u0)

theorem row23a70n1 : Block 23 70 1 :=
  after_row 70 22 (by decide) s23a70u0

theorem s23a71u0 : After 23 71 0 22 :=
  after_end 71 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a71u0)

theorem row23a71n1 : Block 23 71 1 :=
  after_row 71 22 (by decide) s23a71u0

theorem row23a70n2 : Block 23 70 2 :=
  @merge 23 70 1 1 row23a70n1 row23a71n1

theorem row23a68n4 : Block 23 68 4 :=
  @merge 23 68 2 2 row23a68n2 row23a70n2

theorem row23a64n8 : Block 23 64 8 :=
  @merge 23 64 4 4 row23a64n4 row23a68n4

theorem s23a72u0 : After 23 72 0 22 :=
  after_end 72 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a72u0)

theorem row23a72n1 : Block 23 72 1 :=
  after_row 72 22 (by decide) s23a72u0

theorem s23a73u0 : After 23 73 0 22 :=
  after_end 73 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a73u0)

theorem row23a73n1 : Block 23 73 1 :=
  after_row 73 22 (by decide) s23a73u0

theorem row23a72n2 : Block 23 72 2 :=
  @merge 23 72 1 1 row23a72n1 row23a73n1

theorem s23a74u0 : After 23 74 0 22 :=
  after_end 74 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a74u0)

theorem row23a74n1 : Block 23 74 1 :=
  after_row 74 22 (by decide) s23a74u0

theorem s23a75u0 : After 23 75 0 22 :=
  after_end 75 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a75u0)

theorem row23a75n1 : Block 23 75 1 :=
  after_row 75 22 (by decide) s23a75u0

theorem row23a74n2 : Block 23 74 2 :=
  @merge 23 74 1 1 row23a74n1 row23a75n1

theorem row23a72n4 : Block 23 72 4 :=
  @merge 23 72 2 2 row23a72n2 row23a74n2

theorem s23a76u0 : After 23 76 0 22 :=
  after_end 76 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a76u0)

theorem row23a76n1 : Block 23 76 1 :=
  after_row 76 22 (by decide) s23a76u0

theorem s23a77u0 : After 23 77 0 22 :=
  after_end 77 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a77u0)

theorem row23a77n1 : Block 23 77 1 :=
  after_row 77 22 (by decide) s23a77u0

theorem row23a76n2 : Block 23 76 2 :=
  @merge 23 76 1 1 row23a76n1 row23a77n1

theorem s23a78u0 : After 23 78 0 22 :=
  after_end 78 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a78u0)

theorem row23a78n1 : Block 23 78 1 :=
  after_row 78 22 (by decide) s23a78u0

theorem s23a79u0 : After 23 79 0 22 :=
  after_end 79 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a79u0)

theorem row23a79n1 : Block 23 79 1 :=
  after_row 79 22 (by decide) s23a79u0

theorem row23a78n2 : Block 23 78 2 :=
  @merge 23 78 1 1 row23a78n1 row23a79n1

theorem row23a76n4 : Block 23 76 4 :=
  @merge 23 76 2 2 row23a76n2 row23a78n2

theorem row23a72n8 : Block 23 72 8 :=
  @merge 23 72 4 4 row23a72n4 row23a76n4

theorem row23a64n16 : Block 23 64 16 :=
  @merge 23 64 8 8 row23a64n8 row23a72n8

theorem row23a48n32 : Block 23 48 32 :=
  @merge 23 48 16 16 row23a48n16 row23a64n16

theorem s23a80u0 : After 23 80 0 22 :=
  after_end 80 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a80u0)

theorem row23a80n1 : Block 23 80 1 :=
  after_row 80 22 (by decide) s23a80u0

theorem s23a81u0 : After 23 81 0 22 :=
  after_end 81 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a81u0)

theorem row23a81n1 : Block 23 81 1 :=
  after_row 81 22 (by decide) s23a81u0

theorem row23a80n2 : Block 23 80 2 :=
  @merge 23 80 1 1 row23a80n1 row23a81n1

theorem s23a82u0 : After 23 82 0 22 :=
  after_end 82 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a82u0)

theorem row23a82n1 : Block 23 82 1 :=
  after_row 82 22 (by decide) s23a82u0

theorem s23a83u0 : After 23 83 0 22 :=
  after_end 83 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a83u0)

theorem row23a83n1 : Block 23 83 1 :=
  after_row 83 22 (by decide) s23a83u0

theorem row23a82n2 : Block 23 82 2 :=
  @merge 23 82 1 1 row23a82n1 row23a83n1

theorem row23a80n4 : Block 23 80 4 :=
  @merge 23 80 2 2 row23a80n2 row23a82n2

theorem s23a84u0 : After 23 84 0 22 :=
  after_end 84 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a84u0)

theorem row23a84n1 : Block 23 84 1 :=
  after_row 84 22 (by decide) s23a84u0

theorem s23a85u0 : After 23 85 0 22 :=
  after_end 85 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a85u0)

theorem row23a85n1 : Block 23 85 1 :=
  after_row 85 22 (by decide) s23a85u0

theorem row23a84n2 : Block 23 84 2 :=
  @merge 23 84 1 1 row23a84n1 row23a85n1

theorem s23a86u0 : After 23 86 0 22 :=
  after_end 86 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a86u0)

theorem row23a86n1 : Block 23 86 1 :=
  after_row 86 22 (by decide) s23a86u0

theorem s23a87u0 : After 23 87 0 22 :=
  after_end 87 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a87u0)

theorem row23a87n1 : Block 23 87 1 :=
  after_row 87 22 (by decide) s23a87u0

theorem row23a86n2 : Block 23 86 2 :=
  @merge 23 86 1 1 row23a86n1 row23a87n1

theorem row23a84n4 : Block 23 84 4 :=
  @merge 23 84 2 2 row23a84n2 row23a86n2

theorem row23a80n8 : Block 23 80 8 :=
  @merge 23 80 4 4 row23a80n4 row23a84n4

theorem s23a88u0 : After 23 88 0 22 :=
  after_end 88 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a88u0)

theorem row23a88n1 : Block 23 88 1 :=
  after_row 88 22 (by decide) s23a88u0

theorem s23a89u0 : After 23 89 0 22 :=
  after_end 89 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a89u0)

theorem row23a89n1 : Block 23 89 1 :=
  after_row 89 22 (by decide) s23a89u0

theorem row23a88n2 : Block 23 88 2 :=
  @merge 23 88 1 1 row23a88n1 row23a89n1

theorem s23a90u0 : After 23 90 0 22 :=
  after_end 90 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a90u0)

theorem row23a90n1 : Block 23 90 1 :=
  after_row 90 22 (by decide) s23a90u0

theorem s23a91u0 : After 23 91 0 22 :=
  after_end 91 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a91u0)

theorem row23a91n1 : Block 23 91 1 :=
  after_row 91 22 (by decide) s23a91u0

theorem row23a90n2 : Block 23 90 2 :=
  @merge 23 90 1 1 row23a90n1 row23a91n1

theorem row23a88n4 : Block 23 88 4 :=
  @merge 23 88 2 2 row23a88n2 row23a90n2

theorem s23a92u0 : After 23 92 0 22 :=
  after_end 92 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a92u0)

theorem row23a92n1 : Block 23 92 1 :=
  after_row 92 22 (by decide) s23a92u0

theorem s23a93u0 : After 23 93 0 22 :=
  after_end 93 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a93u0)

theorem row23a93n1 : Block 23 93 1 :=
  after_row 93 22 (by decide) s23a93u0

theorem row23a92n2 : Block 23 92 2 :=
  @merge 23 92 1 1 row23a92n1 row23a93n1

theorem s23a94u0 : After 23 94 0 22 :=
  after_end 94 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a94u0)

theorem row23a94n1 : Block 23 94 1 :=
  after_row 94 22 (by decide) s23a94u0

theorem s23a95u0 : After 23 95 0 22 :=
  after_end 95 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a95u0)

theorem row23a95n1 : Block 23 95 1 :=
  after_row 95 22 (by decide) s23a95u0

theorem row23a94n2 : Block 23 94 2 :=
  @merge 23 94 1 1 row23a94n1 row23a95n1

theorem row23a92n4 : Block 23 92 4 :=
  @merge 23 92 2 2 row23a92n2 row23a94n2

theorem row23a88n8 : Block 23 88 8 :=
  @merge 23 88 4 4 row23a88n4 row23a92n4

theorem row23a80n16 : Block 23 80 16 :=
  @merge 23 80 8 8 row23a80n8 row23a88n8

theorem s23a96u0 : After 23 96 0 22 :=
  after_end 96 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a96u0)

theorem row23a96n1 : Block 23 96 1 :=
  after_row 96 22 (by decide) s23a96u0

theorem s23a97u0 : After 23 97 0 22 :=
  after_end 97 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a97u0)

theorem row23a97n1 : Block 23 97 1 :=
  after_row 97 22 (by decide) s23a97u0

theorem row23a96n2 : Block 23 96 2 :=
  @merge 23 96 1 1 row23a96n1 row23a97n1

theorem s23a98u0 : After 23 98 0 22 :=
  after_end 98 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a98u0)

theorem row23a98n1 : Block 23 98 1 :=
  after_row 98 22 (by decide) s23a98u0

theorem s23a99u0 : After 23 99 0 22 :=
  after_end 99 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a99u0)

theorem row23a99n1 : Block 23 99 1 :=
  after_row 99 22 (by decide) s23a99u0

theorem row23a98n2 : Block 23 98 2 :=
  @merge 23 98 1 1 row23a98n1 row23a99n1

theorem row23a96n4 : Block 23 96 4 :=
  @merge 23 96 2 2 row23a96n2 row23a98n2

theorem s23a100u0 : After 23 100 0 22 :=
  after_end 100 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a100u0)

theorem row23a100n1 : Block 23 100 1 :=
  after_row 100 22 (by decide) s23a100u0

theorem s23a101u0 : After 23 101 0 22 :=
  after_end 101 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a101u0)

theorem row23a101n1 : Block 23 101 1 :=
  after_row 101 22 (by decide) s23a101u0

theorem row23a100n2 : Block 23 100 2 :=
  @merge 23 100 1 1 row23a100n1 row23a101n1

theorem s23a102u0 : After 23 102 0 22 :=
  after_end 102 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a102u0)

theorem row23a102n1 : Block 23 102 1 :=
  after_row 102 22 (by decide) s23a102u0

theorem s23a103u0 : After 23 103 0 22 :=
  after_end 103 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a103u0)

theorem row23a103n1 : Block 23 103 1 :=
  after_row 103 22 (by decide) s23a103u0

theorem row23a102n2 : Block 23 102 2 :=
  @merge 23 102 1 1 row23a102n1 row23a103n1

theorem row23a100n4 : Block 23 100 4 :=
  @merge 23 100 2 2 row23a100n2 row23a102n2

theorem row23a96n8 : Block 23 96 8 :=
  @merge 23 96 4 4 row23a96n4 row23a100n4

theorem s23a104u0 : After 23 104 0 22 :=
  after_end 104 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a104u0)

theorem row23a104n1 : Block 23 104 1 :=
  after_row 104 22 (by decide) s23a104u0

theorem s23a105u0 : After 23 105 0 22 :=
  after_end 105 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a105u0)

theorem row23a105n1 : Block 23 105 1 :=
  after_row 105 22 (by decide) s23a105u0

theorem row23a104n2 : Block 23 104 2 :=
  @merge 23 104 1 1 row23a104n1 row23a105n1

theorem s23a106u0 : After 23 106 0 22 :=
  after_end 106 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a106u0)

theorem row23a106n1 : Block 23 106 1 :=
  after_row 106 22 (by decide) s23a106u0

theorem s23a107u0 : After 23 107 0 22 :=
  after_end 107 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a107u0)

theorem row23a107n1 : Block 23 107 1 :=
  after_row 107 22 (by decide) s23a107u0

theorem row23a106n2 : Block 23 106 2 :=
  @merge 23 106 1 1 row23a106n1 row23a107n1

theorem row23a104n4 : Block 23 104 4 :=
  @merge 23 104 2 2 row23a104n2 row23a106n2

theorem s23a108u0 : After 23 108 0 22 :=
  after_end 108 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a108u0)

theorem row23a108n1 : Block 23 108 1 :=
  after_row 108 22 (by decide) s23a108u0

theorem s23a109u0 : After 23 109 0 22 :=
  after_end 109 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a109u0)

theorem row23a109n1 : Block 23 109 1 :=
  after_row 109 22 (by decide) s23a109u0

theorem row23a108n2 : Block 23 108 2 :=
  @merge 23 108 1 1 row23a108n1 row23a109n1

theorem s23a110u0 : After 23 110 0 22 :=
  after_end 110 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a110u0)

theorem row23a110n1 : Block 23 110 1 :=
  after_row 110 22 (by decide) s23a110u0

theorem s23a111u0 : After 23 111 0 22 :=
  after_end 111 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a111u0)

theorem row23a111n1 : Block 23 111 1 :=
  after_row 111 22 (by decide) s23a111u0

theorem s23a112u0 : After 23 112 0 22 :=
  after_end 112 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a112u0)

theorem row23a112n1 : Block 23 112 1 :=
  after_row 112 22 (by decide) s23a112u0

theorem row23a111n2 : Block 23 111 2 :=
  @merge 23 111 1 1 row23a111n1 row23a112n1

theorem row23a110n3 : Block 23 110 3 :=
  @merge 23 110 1 2 row23a110n1 row23a111n2

theorem row23a108n5 : Block 23 108 5 :=
  @merge 23 108 2 3 row23a108n2 row23a110n3

theorem row23a104n9 : Block 23 104 9 :=
  @merge 23 104 4 5 row23a104n4 row23a108n5

theorem row23a96n17 : Block 23 96 17 :=
  @merge 23 96 8 9 row23a96n8 row23a104n9

theorem row23a80n33 : Block 23 80 33 :=
  @merge 23 80 16 17 row23a80n16 row23a96n17

theorem row23a48n65 : Block 23 48 65 :=
  @merge 23 48 32 33 row23a48n32 row23a80n33

theorem s23a113u0 : After 23 113 0 22 :=
  after_end 113 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a113u0)

theorem row23a113n1 : Block 23 113 1 :=
  after_row 113 22 (by decide) s23a113u0

theorem s23a114u0 : After 23 114 0 22 :=
  after_end 114 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a114u0)

theorem row23a114n1 : Block 23 114 1 :=
  after_row 114 22 (by decide) s23a114u0

theorem row23a113n2 : Block 23 113 2 :=
  @merge 23 113 1 1 row23a113n1 row23a114n1

theorem s23a115u0 : After 23 115 0 22 :=
  after_end 115 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a115u0)

theorem row23a115n1 : Block 23 115 1 :=
  after_row 115 22 (by decide) s23a115u0

theorem s23a116u0 : After 23 116 0 22 :=
  after_end 116 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a116u0)

theorem row23a116n1 : Block 23 116 1 :=
  after_row 116 22 (by decide) s23a116u0

theorem row23a115n2 : Block 23 115 2 :=
  @merge 23 115 1 1 row23a115n1 row23a116n1

theorem row23a113n4 : Block 23 113 4 :=
  @merge 23 113 2 2 row23a113n2 row23a115n2

theorem s23a117u0 : After 23 117 0 22 :=
  after_end 117 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a117u0)

theorem row23a117n1 : Block 23 117 1 :=
  after_row 117 22 (by decide) s23a117u0

theorem s23a118u0 : After 23 118 0 22 :=
  after_end 118 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a118u0)

theorem row23a118n1 : Block 23 118 1 :=
  after_row 118 22 (by decide) s23a118u0

theorem row23a117n2 : Block 23 117 2 :=
  @merge 23 117 1 1 row23a117n1 row23a118n1

theorem s23a119u0 : After 23 119 0 22 :=
  after_end 119 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a119u0)

theorem row23a119n1 : Block 23 119 1 :=
  after_row 119 22 (by decide) s23a119u0

theorem s23a120u0 : After 23 120 0 22 :=
  after_end 120 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a120u0)

theorem row23a120n1 : Block 23 120 1 :=
  after_row 120 22 (by decide) s23a120u0

theorem row23a119n2 : Block 23 119 2 :=
  @merge 23 119 1 1 row23a119n1 row23a120n1

theorem row23a117n4 : Block 23 117 4 :=
  @merge 23 117 2 2 row23a117n2 row23a119n2

theorem row23a113n8 : Block 23 113 8 :=
  @merge 23 113 4 4 row23a113n4 row23a117n4

theorem s23a121u0 : After 23 121 0 22 :=
  after_end 121 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a121u0)

theorem row23a121n1 : Block 23 121 1 :=
  after_row 121 22 (by decide) s23a121u0

theorem s23a122u0 : After 23 122 0 22 :=
  after_end 122 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a122u0)

theorem row23a122n1 : Block 23 122 1 :=
  after_row 122 22 (by decide) s23a122u0

theorem row23a121n2 : Block 23 121 2 :=
  @merge 23 121 1 1 row23a121n1 row23a122n1

theorem s23a123u0 : After 23 123 0 22 :=
  after_end 123 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a123u0)

theorem row23a123n1 : Block 23 123 1 :=
  after_row 123 22 (by decide) s23a123u0

theorem s23a124u0 : After 23 124 0 22 :=
  after_end 124 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a124u0)

theorem row23a124n1 : Block 23 124 1 :=
  after_row 124 22 (by decide) s23a124u0

theorem row23a123n2 : Block 23 123 2 :=
  @merge 23 123 1 1 row23a123n1 row23a124n1

theorem row23a121n4 : Block 23 121 4 :=
  @merge 23 121 2 2 row23a121n2 row23a123n2

theorem s23a125u0 : After 23 125 0 22 :=
  after_end 125 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a125u0)

theorem row23a125n1 : Block 23 125 1 :=
  after_row 125 22 (by decide) s23a125u0

theorem s23a126u0 : After 23 126 0 22 :=
  after_end 126 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a126u0)

theorem row23a126n1 : Block 23 126 1 :=
  after_row 126 22 (by decide) s23a126u0

theorem row23a125n2 : Block 23 125 2 :=
  @merge 23 125 1 1 row23a125n1 row23a126n1

theorem s23a127u0 : After 23 127 0 22 :=
  after_end 127 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a127u0)

theorem row23a127n1 : Block 23 127 1 :=
  after_row 127 22 (by decide) s23a127u0

theorem s23a128u0 : After 23 128 0 22 :=
  after_end 128 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a128u0)

theorem row23a128n1 : Block 23 128 1 :=
  after_row 128 22 (by decide) s23a128u0

theorem row23a127n2 : Block 23 127 2 :=
  @merge 23 127 1 1 row23a127n1 row23a128n1

theorem row23a125n4 : Block 23 125 4 :=
  @merge 23 125 2 2 row23a125n2 row23a127n2

theorem row23a121n8 : Block 23 121 8 :=
  @merge 23 121 4 4 row23a121n4 row23a125n4

theorem row23a113n16 : Block 23 113 16 :=
  @merge 23 113 8 8 row23a113n8 row23a121n8

theorem s23a129u0 : After 23 129 0 22 :=
  after_end 129 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a129u0)

theorem row23a129n1 : Block 23 129 1 :=
  after_row 129 22 (by decide) s23a129u0

theorem s23a130u0 : After 23 130 0 22 :=
  after_end 130 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a130u0)

theorem row23a130n1 : Block 23 130 1 :=
  after_row 130 22 (by decide) s23a130u0

theorem row23a129n2 : Block 23 129 2 :=
  @merge 23 129 1 1 row23a129n1 row23a130n1

theorem s23a131u0 : After 23 131 0 22 :=
  after_end 131 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a131u0)

theorem row23a131n1 : Block 23 131 1 :=
  after_row 131 22 (by decide) s23a131u0

theorem s23a132u0 : After 23 132 0 22 :=
  after_end 132 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a132u0)

theorem row23a132n1 : Block 23 132 1 :=
  after_row 132 22 (by decide) s23a132u0

theorem row23a131n2 : Block 23 131 2 :=
  @merge 23 131 1 1 row23a131n1 row23a132n1

theorem row23a129n4 : Block 23 129 4 :=
  @merge 23 129 2 2 row23a129n2 row23a131n2

theorem s23a133u0 : After 23 133 0 22 :=
  after_end 133 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a133u0)

theorem row23a133n1 : Block 23 133 1 :=
  after_row 133 22 (by decide) s23a133u0

theorem s23a134u0 : After 23 134 0 22 :=
  after_end 134 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a134u0)

theorem row23a134n1 : Block 23 134 1 :=
  after_row 134 22 (by decide) s23a134u0

theorem row23a133n2 : Block 23 133 2 :=
  @merge 23 133 1 1 row23a133n1 row23a134n1

theorem s23a135u0 : After 23 135 0 22 :=
  after_end 135 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a135u0)

theorem row23a135n1 : Block 23 135 1 :=
  after_row 135 22 (by decide) s23a135u0

theorem s23a136u0 : After 23 136 0 22 :=
  after_end 136 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a136u0)

theorem row23a136n1 : Block 23 136 1 :=
  after_row 136 22 (by decide) s23a136u0

theorem row23a135n2 : Block 23 135 2 :=
  @merge 23 135 1 1 row23a135n1 row23a136n1

theorem row23a133n4 : Block 23 133 4 :=
  @merge 23 133 2 2 row23a133n2 row23a135n2

theorem row23a129n8 : Block 23 129 8 :=
  @merge 23 129 4 4 row23a129n4 row23a133n4

theorem s23a137u0 : After 23 137 0 22 :=
  after_end 137 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a137u0)

theorem row23a137n1 : Block 23 137 1 :=
  after_row 137 22 (by decide) s23a137u0

theorem s23a138u0 : After 23 138 0 22 :=
  after_end 138 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a138u0)

theorem row23a138n1 : Block 23 138 1 :=
  after_row 138 22 (by decide) s23a138u0

theorem row23a137n2 : Block 23 137 2 :=
  @merge 23 137 1 1 row23a137n1 row23a138n1

theorem s23a139u0 : After 23 139 0 22 :=
  after_end 139 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a139u0)

theorem row23a139n1 : Block 23 139 1 :=
  after_row 139 22 (by decide) s23a139u0

theorem s23a140u0 : After 23 140 0 22 :=
  after_end 140 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a140u0)

theorem row23a140n1 : Block 23 140 1 :=
  after_row 140 22 (by decide) s23a140u0

theorem row23a139n2 : Block 23 139 2 :=
  @merge 23 139 1 1 row23a139n1 row23a140n1

theorem row23a137n4 : Block 23 137 4 :=
  @merge 23 137 2 2 row23a137n2 row23a139n2

theorem s23a141u0 : After 23 141 0 22 :=
  after_end 141 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a141u0)

theorem row23a141n1 : Block 23 141 1 :=
  after_row 141 22 (by decide) s23a141u0

theorem s23a142u0 : After 23 142 0 22 :=
  after_end 142 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a142u0)

theorem row23a142n1 : Block 23 142 1 :=
  after_row 142 22 (by decide) s23a142u0

theorem row23a141n2 : Block 23 141 2 :=
  @merge 23 141 1 1 row23a141n1 row23a142n1

theorem s23a143u0 : After 23 143 0 22 :=
  after_end 143 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a143u0)

theorem row23a143n1 : Block 23 143 1 :=
  after_row 143 22 (by decide) s23a143u0

theorem s23a144u0 : After 23 144 0 22 :=
  after_end 144 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a144u0)

theorem row23a144n1 : Block 23 144 1 :=
  after_row 144 22 (by decide) s23a144u0

theorem row23a143n2 : Block 23 143 2 :=
  @merge 23 143 1 1 row23a143n1 row23a144n1

theorem row23a141n4 : Block 23 141 4 :=
  @merge 23 141 2 2 row23a141n2 row23a143n2

theorem row23a137n8 : Block 23 137 8 :=
  @merge 23 137 4 4 row23a137n4 row23a141n4

theorem row23a129n16 : Block 23 129 16 :=
  @merge 23 129 8 8 row23a129n8 row23a137n8

theorem row23a113n32 : Block 23 113 32 :=
  @merge 23 113 16 16 row23a113n16 row23a129n16

theorem s23a145u0 : After 23 145 0 22 :=
  after_end 145 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a145u0)

theorem row23a145n1 : Block 23 145 1 :=
  after_row 145 22 (by decide) s23a145u0

theorem s23a146u0 : After 23 146 0 22 :=
  after_end 146 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a146u0)

theorem row23a146n1 : Block 23 146 1 :=
  after_row 146 22 (by decide) s23a146u0

theorem row23a145n2 : Block 23 145 2 :=
  @merge 23 145 1 1 row23a145n1 row23a146n1

theorem s23a147u0 : After 23 147 0 22 :=
  after_end 147 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a147u0)

theorem row23a147n1 : Block 23 147 1 :=
  after_row 147 22 (by decide) s23a147u0

theorem s23a148u0 : After 23 148 0 22 :=
  after_end 148 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a148u0)

theorem row23a148n1 : Block 23 148 1 :=
  after_row 148 22 (by decide) s23a148u0

theorem row23a147n2 : Block 23 147 2 :=
  @merge 23 147 1 1 row23a147n1 row23a148n1

theorem row23a145n4 : Block 23 145 4 :=
  @merge 23 145 2 2 row23a145n2 row23a147n2

theorem s23a149u0 : After 23 149 0 22 :=
  after_end 149 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a149u0)

theorem row23a149n1 : Block 23 149 1 :=
  after_row 149 22 (by decide) s23a149u0

theorem s23a150u0 : After 23 150 0 22 :=
  after_end 150 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a150u0)

theorem row23a150n1 : Block 23 150 1 :=
  after_row 150 22 (by decide) s23a150u0

theorem row23a149n2 : Block 23 149 2 :=
  @merge 23 149 1 1 row23a149n1 row23a150n1

theorem s23a151u0 : After 23 151 0 22 :=
  after_end 151 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a151u0)

theorem row23a151n1 : Block 23 151 1 :=
  after_row 151 22 (by decide) s23a151u0

theorem s23a152u0 : After 23 152 0 22 :=
  after_end 152 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a152u0)

theorem row23a152n1 : Block 23 152 1 :=
  after_row 152 22 (by decide) s23a152u0

theorem row23a151n2 : Block 23 151 2 :=
  @merge 23 151 1 1 row23a151n1 row23a152n1

theorem row23a149n4 : Block 23 149 4 :=
  @merge 23 149 2 2 row23a149n2 row23a151n2

theorem row23a145n8 : Block 23 145 8 :=
  @merge 23 145 4 4 row23a145n4 row23a149n4

theorem s23a153u0 : After 23 153 0 22 :=
  after_end 153 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a153u0)

theorem row23a153n1 : Block 23 153 1 :=
  after_row 153 22 (by decide) s23a153u0

theorem s23a154u0 : After 23 154 0 22 :=
  after_end 154 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a154u0)

theorem row23a154n1 : Block 23 154 1 :=
  after_row 154 22 (by decide) s23a154u0

theorem row23a153n2 : Block 23 153 2 :=
  @merge 23 153 1 1 row23a153n1 row23a154n1

theorem s23a155u0 : After 23 155 0 22 :=
  after_end 155 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a155u0)

theorem row23a155n1 : Block 23 155 1 :=
  after_row 155 22 (by decide) s23a155u0

theorem s23a156u0 : After 23 156 0 22 :=
  after_end 156 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a156u0)

theorem row23a156n1 : Block 23 156 1 :=
  after_row 156 22 (by decide) s23a156u0

theorem row23a155n2 : Block 23 155 2 :=
  @merge 23 155 1 1 row23a155n1 row23a156n1

theorem row23a153n4 : Block 23 153 4 :=
  @merge 23 153 2 2 row23a153n2 row23a155n2

theorem s23a157u0 : After 23 157 0 22 :=
  after_end 157 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a157u0)

theorem row23a157n1 : Block 23 157 1 :=
  after_row 157 22 (by decide) s23a157u0

theorem s23a158u0 : After 23 158 0 22 :=
  after_end 158 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a158u0)

theorem row23a158n1 : Block 23 158 1 :=
  after_row 158 22 (by decide) s23a158u0

theorem row23a157n2 : Block 23 157 2 :=
  @merge 23 157 1 1 row23a157n1 row23a158n1

theorem s23a159u0 : After 23 159 0 22 :=
  after_end 159 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a159u0)

theorem row23a159n1 : Block 23 159 1 :=
  after_row 159 22 (by decide) s23a159u0

theorem s23a160u0 : After 23 160 0 22 :=
  after_end 160 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a160u0)

theorem row23a160n1 : Block 23 160 1 :=
  after_row 160 22 (by decide) s23a160u0

theorem row23a159n2 : Block 23 159 2 :=
  @merge 23 159 1 1 row23a159n1 row23a160n1

theorem row23a157n4 : Block 23 157 4 :=
  @merge 23 157 2 2 row23a157n2 row23a159n2

theorem row23a153n8 : Block 23 153 8 :=
  @merge 23 153 4 4 row23a153n4 row23a157n4

theorem row23a145n16 : Block 23 145 16 :=
  @merge 23 145 8 8 row23a145n8 row23a153n8

theorem s23a161u0 : After 23 161 0 22 :=
  after_end 161 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a161u0)

theorem row23a161n1 : Block 23 161 1 :=
  after_row 161 22 (by decide) s23a161u0

theorem s23a162u0 : After 23 162 0 22 :=
  after_end 162 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a162u0)

theorem row23a162n1 : Block 23 162 1 :=
  after_row 162 22 (by decide) s23a162u0

theorem row23a161n2 : Block 23 161 2 :=
  @merge 23 161 1 1 row23a161n1 row23a162n1

theorem s23a163u0 : After 23 163 0 22 :=
  after_end 163 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a163u0)

theorem row23a163n1 : Block 23 163 1 :=
  after_row 163 22 (by decide) s23a163u0

theorem s23a164u0 : After 23 164 0 22 :=
  after_end 164 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a164u0)

theorem row23a164n1 : Block 23 164 1 :=
  after_row 164 22 (by decide) s23a164u0

theorem row23a163n2 : Block 23 163 2 :=
  @merge 23 163 1 1 row23a163n1 row23a164n1

theorem row23a161n4 : Block 23 161 4 :=
  @merge 23 161 2 2 row23a161n2 row23a163n2

theorem s23a165u0 : After 23 165 0 22 :=
  after_end 165 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a165u0)

theorem row23a165n1 : Block 23 165 1 :=
  after_row 165 22 (by decide) s23a165u0

theorem s23a166u0 : After 23 166 0 22 :=
  after_end 166 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a166u0)

theorem row23a166n1 : Block 23 166 1 :=
  after_row 166 22 (by decide) s23a166u0

theorem row23a165n2 : Block 23 165 2 :=
  @merge 23 165 1 1 row23a165n1 row23a166n1

theorem s23a167u0 : After 23 167 0 22 :=
  after_end 167 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a167u0)

theorem row23a167n1 : Block 23 167 1 :=
  after_row 167 22 (by decide) s23a167u0

theorem s23a168u0 : After 23 168 0 22 :=
  after_end 168 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a168u0)

theorem row23a168n1 : Block 23 168 1 :=
  after_row 168 22 (by decide) s23a168u0

theorem row23a167n2 : Block 23 167 2 :=
  @merge 23 167 1 1 row23a167n1 row23a168n1

theorem row23a165n4 : Block 23 165 4 :=
  @merge 23 165 2 2 row23a165n2 row23a167n2

theorem row23a161n8 : Block 23 161 8 :=
  @merge 23 161 4 4 row23a161n4 row23a165n4

theorem s23a169u0 : After 23 169 0 22 :=
  after_end 169 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a169u0)

theorem row23a169n1 : Block 23 169 1 :=
  after_row 169 22 (by decide) s23a169u0

theorem s23a170u0 : After 23 170 0 22 :=
  after_end 170 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a170u0)

theorem row23a170n1 : Block 23 170 1 :=
  after_row 170 22 (by decide) s23a170u0

theorem row23a169n2 : Block 23 169 2 :=
  @merge 23 169 1 1 row23a169n1 row23a170n1

theorem s23a171u0 : After 23 171 0 22 :=
  after_end 171 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a171u0)

theorem row23a171n1 : Block 23 171 1 :=
  after_row 171 22 (by decide) s23a171u0

theorem s23a172u0 : After 23 172 0 22 :=
  after_end 172 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a172u0)

theorem row23a172n1 : Block 23 172 1 :=
  after_row 172 22 (by decide) s23a172u0

theorem row23a171n2 : Block 23 171 2 :=
  @merge 23 171 1 1 row23a171n1 row23a172n1

theorem row23a169n4 : Block 23 169 4 :=
  @merge 23 169 2 2 row23a169n2 row23a171n2

theorem s23a173u0 : After 23 173 0 22 :=
  after_end 173 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a173u0)

theorem row23a173n1 : Block 23 173 1 :=
  after_row 173 22 (by decide) s23a173u0

theorem s23a174u0 : After 23 174 0 22 :=
  after_end 174 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a174u0)

theorem row23a174n1 : Block 23 174 1 :=
  after_row 174 22 (by decide) s23a174u0

theorem row23a173n2 : Block 23 173 2 :=
  @merge 23 173 1 1 row23a173n1 row23a174n1

theorem s23a175u0 : After 23 175 0 22 :=
  after_end 175 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a175u0)

theorem row23a175n1 : Block 23 175 1 :=
  after_row 175 22 (by decide) s23a175u0

theorem s23a176u0 : After 23 176 0 22 :=
  after_end 176 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a176u0)

theorem row23a176n1 : Block 23 176 1 :=
  after_row 176 22 (by decide) s23a176u0

theorem s23a177u0 : After 23 177 0 22 :=
  after_end 177 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a177u0)

theorem row23a177n1 : Block 23 177 1 :=
  after_row 177 22 (by decide) s23a177u0

theorem row23a176n2 : Block 23 176 2 :=
  @merge 23 176 1 1 row23a176n1 row23a177n1

theorem row23a175n3 : Block 23 175 3 :=
  @merge 23 175 1 2 row23a175n1 row23a176n2

theorem row23a173n5 : Block 23 173 5 :=
  @merge 23 173 2 3 row23a173n2 row23a175n3

theorem row23a169n9 : Block 23 169 9 :=
  @merge 23 169 4 5 row23a169n4 row23a173n5

theorem row23a161n17 : Block 23 161 17 :=
  @merge 23 161 8 9 row23a161n8 row23a169n9

theorem row23a145n33 : Block 23 145 33 :=
  @merge 23 145 16 17 row23a145n16 row23a161n17

theorem row23a113n65 : Block 23 113 65 :=
  @merge 23 113 32 33 row23a113n32 row23a145n33

theorem s23a178u0 : After 23 178 0 22 :=
  after_end 178 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a178u0)

theorem row23a178n1 : Block 23 178 1 :=
  after_row 178 22 (by decide) s23a178u0

theorem s23a179u0 : After 23 179 0 22 :=
  after_end 179 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a179u0)

theorem row23a179n1 : Block 23 179 1 :=
  after_row 179 22 (by decide) s23a179u0

theorem row23a178n2 : Block 23 178 2 :=
  @merge 23 178 1 1 row23a178n1 row23a179n1

theorem s23a180u0 : After 23 180 0 22 :=
  after_end 180 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a180u0)

theorem row23a180n1 : Block 23 180 1 :=
  after_row 180 22 (by decide) s23a180u0

theorem s23a181u0 : After 23 181 0 22 :=
  after_end 181 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a181u0)

theorem row23a181n1 : Block 23 181 1 :=
  after_row 181 22 (by decide) s23a181u0

theorem row23a180n2 : Block 23 180 2 :=
  @merge 23 180 1 1 row23a180n1 row23a181n1

theorem row23a178n4 : Block 23 178 4 :=
  @merge 23 178 2 2 row23a178n2 row23a180n2

theorem s23a182u0 : After 23 182 0 22 :=
  after_end 182 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a182u0)

theorem row23a182n1 : Block 23 182 1 :=
  after_row 182 22 (by decide) s23a182u0

theorem s23a183u0 : After 23 183 0 22 :=
  after_end 183 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a183u0)

theorem row23a183n1 : Block 23 183 1 :=
  after_row 183 22 (by decide) s23a183u0

theorem row23a182n2 : Block 23 182 2 :=
  @merge 23 182 1 1 row23a182n1 row23a183n1

theorem s23a184u0 : After 23 184 0 22 :=
  after_end 184 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a184u0)

theorem row23a184n1 : Block 23 184 1 :=
  after_row 184 22 (by decide) s23a184u0

theorem s23a185u0 : After 23 185 0 22 :=
  after_end 185 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a185u0)

theorem row23a185n1 : Block 23 185 1 :=
  after_row 185 22 (by decide) s23a185u0

theorem row23a184n2 : Block 23 184 2 :=
  @merge 23 184 1 1 row23a184n1 row23a185n1

theorem row23a182n4 : Block 23 182 4 :=
  @merge 23 182 2 2 row23a182n2 row23a184n2

theorem row23a178n8 : Block 23 178 8 :=
  @merge 23 178 4 4 row23a178n4 row23a182n4

theorem s23a186u0 : After 23 186 0 22 :=
  after_end 186 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a186u0)

theorem row23a186n1 : Block 23 186 1 :=
  after_row 186 22 (by decide) s23a186u0

theorem s23a187u0 : After 23 187 0 22 :=
  after_end 187 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a187u0)

theorem row23a187n1 : Block 23 187 1 :=
  after_row 187 22 (by decide) s23a187u0

theorem row23a186n2 : Block 23 186 2 :=
  @merge 23 186 1 1 row23a186n1 row23a187n1

theorem s23a188u0 : After 23 188 0 22 :=
  after_end 188 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a188u0)

theorem row23a188n1 : Block 23 188 1 :=
  after_row 188 22 (by decide) s23a188u0

theorem s23a189u0 : After 23 189 0 22 :=
  after_end 189 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a189u0)

theorem row23a189n1 : Block 23 189 1 :=
  after_row 189 22 (by decide) s23a189u0

theorem row23a188n2 : Block 23 188 2 :=
  @merge 23 188 1 1 row23a188n1 row23a189n1

theorem row23a186n4 : Block 23 186 4 :=
  @merge 23 186 2 2 row23a186n2 row23a188n2

theorem s23a190u0 : After 23 190 0 22 :=
  after_end 190 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a190u0)

theorem row23a190n1 : Block 23 190 1 :=
  after_row 190 22 (by decide) s23a190u0

theorem s23a191u0 : After 23 191 0 22 :=
  after_end 191 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a191u0)

theorem row23a191n1 : Block 23 191 1 :=
  after_row 191 22 (by decide) s23a191u0

theorem row23a190n2 : Block 23 190 2 :=
  @merge 23 190 1 1 row23a190n1 row23a191n1

theorem s23a192u0 : After 23 192 0 22 :=
  after_end 192 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a192u0)

theorem row23a192n1 : Block 23 192 1 :=
  after_row 192 22 (by decide) s23a192u0

theorem s23a193u0 : After 23 193 0 22 :=
  after_end 193 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a193u0)

theorem row23a193n1 : Block 23 193 1 :=
  after_row 193 22 (by decide) s23a193u0

theorem row23a192n2 : Block 23 192 2 :=
  @merge 23 192 1 1 row23a192n1 row23a193n1

theorem row23a190n4 : Block 23 190 4 :=
  @merge 23 190 2 2 row23a190n2 row23a192n2

theorem row23a186n8 : Block 23 186 8 :=
  @merge 23 186 4 4 row23a186n4 row23a190n4

theorem row23a178n16 : Block 23 178 16 :=
  @merge 23 178 8 8 row23a178n8 row23a186n8

theorem s23a194u0 : After 23 194 0 22 :=
  after_end 194 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a194u0)

theorem row23a194n1 : Block 23 194 1 :=
  after_row 194 22 (by decide) s23a194u0

theorem s23a195u0 : After 23 195 0 22 :=
  after_end 195 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a195u0)

theorem row23a195n1 : Block 23 195 1 :=
  after_row 195 22 (by decide) s23a195u0

theorem row23a194n2 : Block 23 194 2 :=
  @merge 23 194 1 1 row23a194n1 row23a195n1

theorem s23a196u0 : After 23 196 0 22 :=
  after_end 196 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a196u0)

theorem row23a196n1 : Block 23 196 1 :=
  after_row 196 22 (by decide) s23a196u0

theorem s23a197u0 : After 23 197 0 22 :=
  after_end 197 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a197u0)

theorem row23a197n1 : Block 23 197 1 :=
  after_row 197 22 (by decide) s23a197u0

theorem row23a196n2 : Block 23 196 2 :=
  @merge 23 196 1 1 row23a196n1 row23a197n1

theorem row23a194n4 : Block 23 194 4 :=
  @merge 23 194 2 2 row23a194n2 row23a196n2

theorem s23a198u0 : After 23 198 0 22 :=
  after_end 198 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a198u0)

theorem row23a198n1 : Block 23 198 1 :=
  after_row 198 22 (by decide) s23a198u0

theorem s23a199u0 : After 23 199 0 22 :=
  after_end 199 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a199u0)

theorem row23a199n1 : Block 23 199 1 :=
  after_row 199 22 (by decide) s23a199u0

theorem row23a198n2 : Block 23 198 2 :=
  @merge 23 198 1 1 row23a198n1 row23a199n1

theorem s23a200u0 : After 23 200 0 22 :=
  after_end 200 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a200u0)

theorem row23a200n1 : Block 23 200 1 :=
  after_row 200 22 (by decide) s23a200u0

theorem s23a201u0 : After 23 201 0 22 :=
  after_end 201 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a201u0)

theorem row23a201n1 : Block 23 201 1 :=
  after_row 201 22 (by decide) s23a201u0

theorem row23a200n2 : Block 23 200 2 :=
  @merge 23 200 1 1 row23a200n1 row23a201n1

theorem row23a198n4 : Block 23 198 4 :=
  @merge 23 198 2 2 row23a198n2 row23a200n2

theorem row23a194n8 : Block 23 194 8 :=
  @merge 23 194 4 4 row23a194n4 row23a198n4

theorem s23a202u0 : After 23 202 0 22 :=
  after_end 202 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a202u0)

theorem row23a202n1 : Block 23 202 1 :=
  after_row 202 22 (by decide) s23a202u0

theorem s23a203u0 : After 23 203 0 22 :=
  after_end 203 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a203u0)

theorem row23a203n1 : Block 23 203 1 :=
  after_row 203 22 (by decide) s23a203u0

theorem row23a202n2 : Block 23 202 2 :=
  @merge 23 202 1 1 row23a202n1 row23a203n1

theorem s23a204u0 : After 23 204 0 22 :=
  after_end 204 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a204u0)

theorem row23a204n1 : Block 23 204 1 :=
  after_row 204 22 (by decide) s23a204u0

theorem s23a205u0 : After 23 205 0 22 :=
  after_end 205 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a205u0)

theorem row23a205n1 : Block 23 205 1 :=
  after_row 205 22 (by decide) s23a205u0

theorem row23a204n2 : Block 23 204 2 :=
  @merge 23 204 1 1 row23a204n1 row23a205n1

theorem row23a202n4 : Block 23 202 4 :=
  @merge 23 202 2 2 row23a202n2 row23a204n2

theorem s23a206u0 : After 23 206 0 22 :=
  after_end 206 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a206u0)

theorem row23a206n1 : Block 23 206 1 :=
  after_row 206 22 (by decide) s23a206u0

theorem s23a207u0 : After 23 207 0 22 :=
  after_end 207 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a207u0)

theorem row23a207n1 : Block 23 207 1 :=
  after_row 207 22 (by decide) s23a207u0

theorem row23a206n2 : Block 23 206 2 :=
  @merge 23 206 1 1 row23a206n1 row23a207n1

theorem s23a208u0 : After 23 208 0 22 :=
  after_end 208 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a208u0)

theorem row23a208n1 : Block 23 208 1 :=
  after_row 208 22 (by decide) s23a208u0

theorem s23a209u0 : After 23 209 0 22 :=
  after_end 209 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a209u0)

theorem row23a209n1 : Block 23 209 1 :=
  after_row 209 22 (by decide) s23a209u0

theorem row23a208n2 : Block 23 208 2 :=
  @merge 23 208 1 1 row23a208n1 row23a209n1

theorem row23a206n4 : Block 23 206 4 :=
  @merge 23 206 2 2 row23a206n2 row23a208n2

theorem row23a202n8 : Block 23 202 8 :=
  @merge 23 202 4 4 row23a202n4 row23a206n4

theorem row23a194n16 : Block 23 194 16 :=
  @merge 23 194 8 8 row23a194n8 row23a202n8

theorem row23a178n32 : Block 23 178 32 :=
  @merge 23 178 16 16 row23a178n16 row23a194n16

theorem s23a210u0 : After 23 210 0 22 :=
  after_end 210 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a210u0)

theorem row23a210n1 : Block 23 210 1 :=
  after_row 210 22 (by decide) s23a210u0

theorem s23a211u0 : After 23 211 0 22 :=
  after_end 211 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a211u0)

theorem row23a211n1 : Block 23 211 1 :=
  after_row 211 22 (by decide) s23a211u0

theorem row23a210n2 : Block 23 210 2 :=
  @merge 23 210 1 1 row23a210n1 row23a211n1

theorem s23a212u0 : After 23 212 0 22 :=
  after_end 212 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a212u0)

theorem row23a212n1 : Block 23 212 1 :=
  after_row 212 22 (by decide) s23a212u0

theorem s23a213u0 : After 23 213 0 22 :=
  after_end 213 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a213u0)

theorem row23a213n1 : Block 23 213 1 :=
  after_row 213 22 (by decide) s23a213u0

theorem row23a212n2 : Block 23 212 2 :=
  @merge 23 212 1 1 row23a212n1 row23a213n1

theorem row23a210n4 : Block 23 210 4 :=
  @merge 23 210 2 2 row23a210n2 row23a212n2

theorem s23a214u0 : After 23 214 0 22 :=
  after_end 214 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a214u0)

theorem row23a214n1 : Block 23 214 1 :=
  after_row 214 22 (by decide) s23a214u0

theorem s23a215u0 : After 23 215 0 22 :=
  after_end 215 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a215u0)

theorem row23a215n1 : Block 23 215 1 :=
  after_row 215 22 (by decide) s23a215u0

theorem row23a214n2 : Block 23 214 2 :=
  @merge 23 214 1 1 row23a214n1 row23a215n1

theorem s23a216u0 : After 23 216 0 22 :=
  after_end 216 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a216u0)

theorem row23a216n1 : Block 23 216 1 :=
  after_row 216 22 (by decide) s23a216u0

theorem s23a217u0 : After 23 217 0 22 :=
  after_end 217 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a217u0)

theorem row23a217n1 : Block 23 217 1 :=
  after_row 217 22 (by decide) s23a217u0

theorem row23a216n2 : Block 23 216 2 :=
  @merge 23 216 1 1 row23a216n1 row23a217n1

theorem row23a214n4 : Block 23 214 4 :=
  @merge 23 214 2 2 row23a214n2 row23a216n2

theorem row23a210n8 : Block 23 210 8 :=
  @merge 23 210 4 4 row23a210n4 row23a214n4

theorem s23a218u0 : After 23 218 0 22 :=
  after_end 218 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a218u0)

theorem row23a218n1 : Block 23 218 1 :=
  after_row 218 22 (by decide) s23a218u0

theorem s23a219u0 : After 23 219 0 22 :=
  after_end 219 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a219u0)

theorem row23a219n1 : Block 23 219 1 :=
  after_row 219 22 (by decide) s23a219u0

theorem row23a218n2 : Block 23 218 2 :=
  @merge 23 218 1 1 row23a218n1 row23a219n1

theorem s23a220u0 : After 23 220 0 22 :=
  after_end 220 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a220u0)

theorem row23a220n1 : Block 23 220 1 :=
  after_row 220 22 (by decide) s23a220u0

theorem s23a221u0 : After 23 221 0 22 :=
  after_end 221 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a221u0)

theorem row23a221n1 : Block 23 221 1 :=
  after_row 221 22 (by decide) s23a221u0

theorem row23a220n2 : Block 23 220 2 :=
  @merge 23 220 1 1 row23a220n1 row23a221n1

theorem row23a218n4 : Block 23 218 4 :=
  @merge 23 218 2 2 row23a218n2 row23a220n2

theorem s23a222u0 : After 23 222 0 22 :=
  after_end 222 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a222u0)

theorem row23a222n1 : Block 23 222 1 :=
  after_row 222 22 (by decide) s23a222u0

theorem s23a223u0 : After 23 223 0 22 :=
  after_end 223 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a223u0)

theorem row23a223n1 : Block 23 223 1 :=
  after_row 223 22 (by decide) s23a223u0

theorem row23a222n2 : Block 23 222 2 :=
  @merge 23 222 1 1 row23a222n1 row23a223n1

theorem s23a224u0 : After 23 224 0 22 :=
  after_end 224 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a224u0)

theorem row23a224n1 : Block 23 224 1 :=
  after_row 224 22 (by decide) s23a224u0

theorem s23a225u0 : After 23 225 0 22 :=
  after_end 225 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a225u0)

theorem row23a225n1 : Block 23 225 1 :=
  after_row 225 22 (by decide) s23a225u0

theorem row23a224n2 : Block 23 224 2 :=
  @merge 23 224 1 1 row23a224n1 row23a225n1

theorem row23a222n4 : Block 23 222 4 :=
  @merge 23 222 2 2 row23a222n2 row23a224n2

theorem row23a218n8 : Block 23 218 8 :=
  @merge 23 218 4 4 row23a218n4 row23a222n4

theorem row23a210n16 : Block 23 210 16 :=
  @merge 23 210 8 8 row23a210n8 row23a218n8

theorem s23a226u0 : After 23 226 0 22 :=
  after_end 226 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a226u0)

theorem row23a226n1 : Block 23 226 1 :=
  after_row 226 22 (by decide) s23a226u0

theorem s23a227u0 : After 23 227 0 22 :=
  after_end 227 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a227u0)

theorem row23a227n1 : Block 23 227 1 :=
  after_row 227 22 (by decide) s23a227u0

theorem row23a226n2 : Block 23 226 2 :=
  @merge 23 226 1 1 row23a226n1 row23a227n1

theorem s23a228u0 : After 23 228 0 22 :=
  after_end 228 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a228u0)

theorem row23a228n1 : Block 23 228 1 :=
  after_row 228 22 (by decide) s23a228u0

theorem s23a229u0 : After 23 229 0 22 :=
  after_end 229 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a229u0)

theorem row23a229n1 : Block 23 229 1 :=
  after_row 229 22 (by decide) s23a229u0

theorem row23a228n2 : Block 23 228 2 :=
  @merge 23 228 1 1 row23a228n1 row23a229n1

theorem row23a226n4 : Block 23 226 4 :=
  @merge 23 226 2 2 row23a226n2 row23a228n2

theorem s23a230u0 : After 23 230 0 22 :=
  after_end 230 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a230u0)

theorem row23a230n1 : Block 23 230 1 :=
  after_row 230 22 (by decide) s23a230u0

theorem s23a231u0 : After 23 231 0 22 :=
  after_end 231 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a231u0)

theorem row23a231n1 : Block 23 231 1 :=
  after_row 231 22 (by decide) s23a231u0

theorem row23a230n2 : Block 23 230 2 :=
  @merge 23 230 1 1 row23a230n1 row23a231n1

theorem s23a232u0 : After 23 232 0 22 :=
  after_end 232 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a232u0)

theorem row23a232n1 : Block 23 232 1 :=
  after_row 232 22 (by decide) s23a232u0

theorem s23a233u0 : After 23 233 0 22 :=
  after_end 233 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a233u0)

theorem row23a233n1 : Block 23 233 1 :=
  after_row 233 22 (by decide) s23a233u0

theorem row23a232n2 : Block 23 232 2 :=
  @merge 23 232 1 1 row23a232n1 row23a233n1

theorem row23a230n4 : Block 23 230 4 :=
  @merge 23 230 2 2 row23a230n2 row23a232n2

theorem row23a226n8 : Block 23 226 8 :=
  @merge 23 226 4 4 row23a226n4 row23a230n4

theorem s23a234u0 : After 23 234 0 22 :=
  after_end 234 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a234u0)

theorem row23a234n1 : Block 23 234 1 :=
  after_row 234 22 (by decide) s23a234u0

theorem s23a235u0 : After 23 235 0 22 :=
  after_end 235 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a235u0)

theorem row23a235n1 : Block 23 235 1 :=
  after_row 235 22 (by decide) s23a235u0

theorem row23a234n2 : Block 23 234 2 :=
  @merge 23 234 1 1 row23a234n1 row23a235n1

theorem s23a236u0 : After 23 236 0 22 :=
  after_end 236 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a236u0)

theorem row23a236n1 : Block 23 236 1 :=
  after_row 236 22 (by decide) s23a236u0

theorem s23a237u0 : After 23 237 0 22 :=
  after_end 237 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a237u0)

theorem row23a237n1 : Block 23 237 1 :=
  after_row 237 22 (by decide) s23a237u0

theorem row23a236n2 : Block 23 236 2 :=
  @merge 23 236 1 1 row23a236n1 row23a237n1

theorem row23a234n4 : Block 23 234 4 :=
  @merge 23 234 2 2 row23a234n2 row23a236n2

theorem s23a238u0 : After 23 238 0 22 :=
  after_end 238 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a238u0)

theorem row23a238n1 : Block 23 238 1 :=
  after_row 238 22 (by decide) s23a238u0

theorem s23a239u0 : After 23 239 0 22 :=
  after_end 239 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a239u0)

theorem row23a239n1 : Block 23 239 1 :=
  after_row 239 22 (by decide) s23a239u0

theorem row23a238n2 : Block 23 238 2 :=
  @merge 23 238 1 1 row23a238n1 row23a239n1

theorem s23a240u0 : After 23 240 0 22 :=
  after_end 240 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a240u0)

theorem row23a240n1 : Block 23 240 1 :=
  after_row 240 22 (by decide) s23a240u0

theorem s23a241u0 : After 23 241 0 22 :=
  after_end 241 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a241u0)

theorem row23a241n1 : Block 23 241 1 :=
  after_row 241 22 (by decide) s23a241u0

theorem s23a242u0 : After 23 242 0 22 :=
  after_end 242 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a242u0)

theorem row23a242n1 : Block 23 242 1 :=
  after_row 242 22 (by decide) s23a242u0

theorem row23a241n2 : Block 23 241 2 :=
  @merge 23 241 1 1 row23a241n1 row23a242n1

theorem row23a240n3 : Block 23 240 3 :=
  @merge 23 240 1 2 row23a240n1 row23a241n2

theorem row23a238n5 : Block 23 238 5 :=
  @merge 23 238 2 3 row23a238n2 row23a240n3

theorem row23a234n9 : Block 23 234 9 :=
  @merge 23 234 4 5 row23a234n4 row23a238n5

theorem row23a226n17 : Block 23 226 17 :=
  @merge 23 226 8 9 row23a226n8 row23a234n9

theorem row23a210n33 : Block 23 210 33 :=
  @merge 23 210 16 17 row23a210n16 row23a226n17

theorem row23a178n65 : Block 23 178 65 :=
  @merge 23 178 32 33 row23a178n32 row23a210n33

theorem s23a243u0 : After 23 243 0 22 :=
  after_end 243 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a243u0)

theorem row23a243n1 : Block 23 243 1 :=
  after_row 243 22 (by decide) s23a243u0

theorem s23a244u0 : After 23 244 0 22 :=
  after_end 244 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a244u0)

theorem row23a244n1 : Block 23 244 1 :=
  after_row 244 22 (by decide) s23a244u0

theorem row23a243n2 : Block 23 243 2 :=
  @merge 23 243 1 1 row23a243n1 row23a244n1

theorem s23a245u0 : After 23 245 0 22 :=
  after_end 245 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a245u0)

theorem row23a245n1 : Block 23 245 1 :=
  after_row 245 22 (by decide) s23a245u0

theorem s23a246u0 : After 23 246 0 22 :=
  after_end 246 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a246u0)

theorem row23a246n1 : Block 23 246 1 :=
  after_row 246 22 (by decide) s23a246u0

theorem row23a245n2 : Block 23 245 2 :=
  @merge 23 245 1 1 row23a245n1 row23a246n1

theorem row23a243n4 : Block 23 243 4 :=
  @merge 23 243 2 2 row23a243n2 row23a245n2

theorem s23a247u0 : After 23 247 0 22 :=
  after_end 247 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a247u0)

theorem row23a247n1 : Block 23 247 1 :=
  after_row 247 22 (by decide) s23a247u0

theorem s23a248u0 : After 23 248 0 22 :=
  after_end 248 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a248u0)

theorem row23a248n1 : Block 23 248 1 :=
  after_row 248 22 (by decide) s23a248u0

theorem row23a247n2 : Block 23 247 2 :=
  @merge 23 247 1 1 row23a247n1 row23a248n1

theorem s23a249u0 : After 23 249 0 22 :=
  after_end 249 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a249u0)

theorem row23a249n1 : Block 23 249 1 :=
  after_row 249 22 (by decide) s23a249u0

theorem s23a250u0 : After 23 250 0 22 :=
  after_end 250 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a250u0)

theorem row23a250n1 : Block 23 250 1 :=
  after_row 250 22 (by decide) s23a250u0

theorem row23a249n2 : Block 23 249 2 :=
  @merge 23 249 1 1 row23a249n1 row23a250n1

theorem row23a247n4 : Block 23 247 4 :=
  @merge 23 247 2 2 row23a247n2 row23a249n2

theorem row23a243n8 : Block 23 243 8 :=
  @merge 23 243 4 4 row23a243n4 row23a247n4

theorem s23a251u0 : After 23 251 0 22 :=
  after_end 251 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a251u0)

theorem row23a251n1 : Block 23 251 1 :=
  after_row 251 22 (by decide) s23a251u0

theorem s23a252u0 : After 23 252 0 22 :=
  after_end 252 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a252u0)

theorem row23a252n1 : Block 23 252 1 :=
  after_row 252 22 (by decide) s23a252u0

theorem row23a251n2 : Block 23 251 2 :=
  @merge 23 251 1 1 row23a251n1 row23a252n1

theorem s23a253u0 : After 23 253 0 22 :=
  after_end 253 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a253u0)

theorem row23a253n1 : Block 23 253 1 :=
  after_row 253 22 (by decide) s23a253u0

theorem s23a254u0 : After 23 254 0 22 :=
  after_end 254 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a254u0)

theorem row23a254n1 : Block 23 254 1 :=
  after_row 254 22 (by decide) s23a254u0

theorem row23a253n2 : Block 23 253 2 :=
  @merge 23 253 1 1 row23a253n1 row23a254n1

theorem row23a251n4 : Block 23 251 4 :=
  @merge 23 251 2 2 row23a251n2 row23a253n2

theorem s23a255u0 : After 23 255 0 22 :=
  after_end 255 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a255u0)

theorem row23a255n1 : Block 23 255 1 :=
  after_row 255 22 (by decide) s23a255u0

theorem s23a256u0 : After 23 256 0 22 :=
  after_end 256 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a256u0)

theorem row23a256n1 : Block 23 256 1 :=
  after_row 256 22 (by decide) s23a256u0

theorem row23a255n2 : Block 23 255 2 :=
  @merge 23 255 1 1 row23a255n1 row23a256n1

theorem s23a257u0 : After 23 257 0 22 :=
  after_end 257 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a257u0)

theorem row23a257n1 : Block 23 257 1 :=
  after_row 257 22 (by decide) s23a257u0

theorem s23a258u0 : After 23 258 0 22 :=
  after_end 258 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a258u0)

theorem row23a258n1 : Block 23 258 1 :=
  after_row 258 22 (by decide) s23a258u0

theorem row23a257n2 : Block 23 257 2 :=
  @merge 23 257 1 1 row23a257n1 row23a258n1

theorem row23a255n4 : Block 23 255 4 :=
  @merge 23 255 2 2 row23a255n2 row23a257n2

theorem row23a251n8 : Block 23 251 8 :=
  @merge 23 251 4 4 row23a251n4 row23a255n4

theorem row23a243n16 : Block 23 243 16 :=
  @merge 23 243 8 8 row23a243n8 row23a251n8

theorem s23a259u0 : After 23 259 0 22 :=
  after_end 259 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a259u0)

theorem row23a259n1 : Block 23 259 1 :=
  after_row 259 22 (by decide) s23a259u0

theorem s23a260u0 : After 23 260 0 22 :=
  after_end 260 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a260u0)

theorem row23a260n1 : Block 23 260 1 :=
  after_row 260 22 (by decide) s23a260u0

theorem row23a259n2 : Block 23 259 2 :=
  @merge 23 259 1 1 row23a259n1 row23a260n1

theorem s23a261u0 : After 23 261 0 22 :=
  after_end 261 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a261u0)

theorem row23a261n1 : Block 23 261 1 :=
  after_row 261 22 (by decide) s23a261u0

theorem s23a262u0 : After 23 262 0 22 :=
  after_end 262 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a262u0)

theorem row23a262n1 : Block 23 262 1 :=
  after_row 262 22 (by decide) s23a262u0

theorem row23a261n2 : Block 23 261 2 :=
  @merge 23 261 1 1 row23a261n1 row23a262n1

theorem row23a259n4 : Block 23 259 4 :=
  @merge 23 259 2 2 row23a259n2 row23a261n2

theorem s23a263u0 : After 23 263 0 22 :=
  after_end 263 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a263u0)

theorem row23a263n1 : Block 23 263 1 :=
  after_row 263 22 (by decide) s23a263u0

theorem s23a264u0 : After 23 264 0 22 :=
  after_end 264 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a264u0)

theorem row23a264n1 : Block 23 264 1 :=
  after_row 264 22 (by decide) s23a264u0

theorem row23a263n2 : Block 23 263 2 :=
  @merge 23 263 1 1 row23a263n1 row23a264n1

theorem s23a265u0 : After 23 265 0 22 :=
  after_end 265 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a265u0)

theorem row23a265n1 : Block 23 265 1 :=
  after_row 265 22 (by decide) s23a265u0

theorem s23a266u0 : After 23 266 0 22 :=
  after_end 266 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a266u0)

theorem row23a266n1 : Block 23 266 1 :=
  after_row 266 22 (by decide) s23a266u0

theorem row23a265n2 : Block 23 265 2 :=
  @merge 23 265 1 1 row23a265n1 row23a266n1

theorem row23a263n4 : Block 23 263 4 :=
  @merge 23 263 2 2 row23a263n2 row23a265n2

theorem row23a259n8 : Block 23 259 8 :=
  @merge 23 259 4 4 row23a259n4 row23a263n4

theorem s23a267u0 : After 23 267 0 22 :=
  after_end 267 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a267u0)

theorem row23a267n1 : Block 23 267 1 :=
  after_row 267 22 (by decide) s23a267u0

theorem s23a268u0 : After 23 268 0 22 :=
  after_end 268 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a268u0)

theorem row23a268n1 : Block 23 268 1 :=
  after_row 268 22 (by decide) s23a268u0

theorem row23a267n2 : Block 23 267 2 :=
  @merge 23 267 1 1 row23a267n1 row23a268n1

theorem s23a269u0 : After 23 269 0 22 :=
  after_end 269 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a269u0)

theorem row23a269n1 : Block 23 269 1 :=
  after_row 269 22 (by decide) s23a269u0

theorem s23a270u0 : After 23 270 0 22 :=
  after_end 270 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a270u0)

theorem row23a270n1 : Block 23 270 1 :=
  after_row 270 22 (by decide) s23a270u0

theorem row23a269n2 : Block 23 269 2 :=
  @merge 23 269 1 1 row23a269n1 row23a270n1

theorem row23a267n4 : Block 23 267 4 :=
  @merge 23 267 2 2 row23a267n2 row23a269n2

theorem s23a271u0 : After 23 271 0 22 :=
  after_end 271 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a271u0)

theorem row23a271n1 : Block 23 271 1 :=
  after_row 271 22 (by decide) s23a271u0

theorem s23a272u0 : After 23 272 0 22 :=
  after_end 272 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a272u0)

theorem row23a272n1 : Block 23 272 1 :=
  after_row 272 22 (by decide) s23a272u0

theorem row23a271n2 : Block 23 271 2 :=
  @merge 23 271 1 1 row23a271n1 row23a272n1

theorem s23a273u0 : After 23 273 0 22 :=
  after_end 273 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a273u0)

theorem row23a273n1 : Block 23 273 1 :=
  after_row 273 22 (by decide) s23a273u0

theorem s23a274u0 : After 23 274 0 22 :=
  after_end 274 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a274u0)

theorem row23a274n1 : Block 23 274 1 :=
  after_row 274 22 (by decide) s23a274u0

theorem row23a273n2 : Block 23 273 2 :=
  @merge 23 273 1 1 row23a273n1 row23a274n1

theorem row23a271n4 : Block 23 271 4 :=
  @merge 23 271 2 2 row23a271n2 row23a273n2

theorem row23a267n8 : Block 23 267 8 :=
  @merge 23 267 4 4 row23a267n4 row23a271n4

theorem row23a259n16 : Block 23 259 16 :=
  @merge 23 259 8 8 row23a259n8 row23a267n8

theorem row23a243n32 : Block 23 243 32 :=
  @merge 23 243 16 16 row23a243n16 row23a259n16

theorem s23a275u0 : After 23 275 0 22 :=
  after_end 275 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a275u0)

theorem row23a275n1 : Block 23 275 1 :=
  after_row 275 22 (by decide) s23a275u0

theorem s23a276u0 : After 23 276 0 22 :=
  after_end 276 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a276u0)

theorem row23a276n1 : Block 23 276 1 :=
  after_row 276 22 (by decide) s23a276u0

theorem row23a275n2 : Block 23 275 2 :=
  @merge 23 275 1 1 row23a275n1 row23a276n1

theorem s23a277u0 : After 23 277 0 22 :=
  after_end 277 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a277u0)

theorem row23a277n1 : Block 23 277 1 :=
  after_row 277 22 (by decide) s23a277u0

theorem s23a278u0 : After 23 278 0 22 :=
  after_end 278 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a278u0)

theorem row23a278n1 : Block 23 278 1 :=
  after_row 278 22 (by decide) s23a278u0

theorem row23a277n2 : Block 23 277 2 :=
  @merge 23 277 1 1 row23a277n1 row23a278n1

theorem row23a275n4 : Block 23 275 4 :=
  @merge 23 275 2 2 row23a275n2 row23a277n2

theorem s23a279u0 : After 23 279 0 22 :=
  after_end 279 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a279u0)

theorem row23a279n1 : Block 23 279 1 :=
  after_row 279 22 (by decide) s23a279u0

theorem s23a280u0 : After 23 280 0 22 :=
  after_end 280 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a280u0)

theorem row23a280n1 : Block 23 280 1 :=
  after_row 280 22 (by decide) s23a280u0

theorem row23a279n2 : Block 23 279 2 :=
  @merge 23 279 1 1 row23a279n1 row23a280n1

theorem s23a281u0 : After 23 281 0 22 :=
  after_end 281 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a281u0)

theorem row23a281n1 : Block 23 281 1 :=
  after_row 281 22 (by decide) s23a281u0

theorem s23a282u0 : After 23 282 0 22 :=
  after_end 282 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a282u0)

theorem row23a282n1 : Block 23 282 1 :=
  after_row 282 22 (by decide) s23a282u0

theorem row23a281n2 : Block 23 281 2 :=
  @merge 23 281 1 1 row23a281n1 row23a282n1

theorem row23a279n4 : Block 23 279 4 :=
  @merge 23 279 2 2 row23a279n2 row23a281n2

theorem row23a275n8 : Block 23 275 8 :=
  @merge 23 275 4 4 row23a275n4 row23a279n4

theorem s23a283u0 : After 23 283 0 22 :=
  after_end 283 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a283u0)

theorem row23a283n1 : Block 23 283 1 :=
  after_row 283 22 (by decide) s23a283u0

theorem s23a284u0 : After 23 284 0 22 :=
  after_end 284 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a284u0)

theorem row23a284n1 : Block 23 284 1 :=
  after_row 284 22 (by decide) s23a284u0

theorem row23a283n2 : Block 23 283 2 :=
  @merge 23 283 1 1 row23a283n1 row23a284n1

theorem s23a285u0 : After 23 285 0 22 :=
  after_end 285 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a285u0)

theorem row23a285n1 : Block 23 285 1 :=
  after_row 285 22 (by decide) s23a285u0

theorem s23a286u0 : After 23 286 0 22 :=
  after_end 286 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a286u0)

theorem row23a286n1 : Block 23 286 1 :=
  after_row 286 22 (by decide) s23a286u0

theorem row23a285n2 : Block 23 285 2 :=
  @merge 23 285 1 1 row23a285n1 row23a286n1

theorem row23a283n4 : Block 23 283 4 :=
  @merge 23 283 2 2 row23a283n2 row23a285n2

theorem s23a287u0 : After 23 287 0 22 :=
  after_end 287 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a287u0)

theorem row23a287n1 : Block 23 287 1 :=
  after_row 287 22 (by decide) s23a287u0

theorem s23a288u0 : After 23 288 0 22 :=
  after_end 288 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a288u0)

theorem row23a288n1 : Block 23 288 1 :=
  after_row 288 22 (by decide) s23a288u0

theorem row23a287n2 : Block 23 287 2 :=
  @merge 23 287 1 1 row23a287n1 row23a288n1

theorem s23a289u0 : After 23 289 0 22 :=
  after_end 289 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a289u0)

theorem row23a289n1 : Block 23 289 1 :=
  after_row 289 22 (by decide) s23a289u0

theorem s23a290u0 : After 23 290 0 22 :=
  after_end 290 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a290u0)

theorem row23a290n1 : Block 23 290 1 :=
  after_row 290 22 (by decide) s23a290u0

theorem row23a289n2 : Block 23 289 2 :=
  @merge 23 289 1 1 row23a289n1 row23a290n1

theorem row23a287n4 : Block 23 287 4 :=
  @merge 23 287 2 2 row23a287n2 row23a289n2

theorem row23a283n8 : Block 23 283 8 :=
  @merge 23 283 4 4 row23a283n4 row23a287n4

theorem row23a275n16 : Block 23 275 16 :=
  @merge 23 275 8 8 row23a275n8 row23a283n8

theorem s23a291u0 : After 23 291 0 22 :=
  after_end 291 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a291u0)

theorem row23a291n1 : Block 23 291 1 :=
  after_row 291 22 (by decide) s23a291u0

theorem s23a292u0 : After 23 292 0 22 :=
  after_end 292 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a292u0)

theorem row23a292n1 : Block 23 292 1 :=
  after_row 292 22 (by decide) s23a292u0

theorem row23a291n2 : Block 23 291 2 :=
  @merge 23 291 1 1 row23a291n1 row23a292n1

theorem s23a293u0 : After 23 293 0 22 :=
  after_end 293 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a293u0)

theorem row23a293n1 : Block 23 293 1 :=
  after_row 293 22 (by decide) s23a293u0

theorem s23a294u0 : After 23 294 0 22 :=
  after_end 294 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a294u0)

theorem row23a294n1 : Block 23 294 1 :=
  after_row 294 22 (by decide) s23a294u0

theorem row23a293n2 : Block 23 293 2 :=
  @merge 23 293 1 1 row23a293n1 row23a294n1

theorem row23a291n4 : Block 23 291 4 :=
  @merge 23 291 2 2 row23a291n2 row23a293n2

theorem s23a295u0 : After 23 295 0 22 :=
  after_end 295 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a295u0)

theorem row23a295n1 : Block 23 295 1 :=
  after_row 295 22 (by decide) s23a295u0

theorem s23a296u0 : After 23 296 0 22 :=
  after_end 296 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a296u0)

theorem row23a296n1 : Block 23 296 1 :=
  after_row 296 22 (by decide) s23a296u0

theorem row23a295n2 : Block 23 295 2 :=
  @merge 23 295 1 1 row23a295n1 row23a296n1

theorem s23a297u0 : After 23 297 0 22 :=
  after_end 297 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a297u0)

theorem row23a297n1 : Block 23 297 1 :=
  after_row 297 22 (by decide) s23a297u0

theorem s23a298u0 : After 23 298 0 22 :=
  after_end 298 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a298u0)

theorem row23a298n1 : Block 23 298 1 :=
  after_row 298 22 (by decide) s23a298u0

theorem row23a297n2 : Block 23 297 2 :=
  @merge 23 297 1 1 row23a297n1 row23a298n1

theorem row23a295n4 : Block 23 295 4 :=
  @merge 23 295 2 2 row23a295n2 row23a297n2

theorem row23a291n8 : Block 23 291 8 :=
  @merge 23 291 4 4 row23a291n4 row23a295n4

theorem s23a299u0 : After 23 299 0 22 :=
  after_end 299 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a299u0)

theorem row23a299n1 : Block 23 299 1 :=
  after_row 299 22 (by decide) s23a299u0

theorem s23a300u0 : After 23 300 0 22 :=
  after_end 300 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a300u0)

theorem row23a300n1 : Block 23 300 1 :=
  after_row 300 22 (by decide) s23a300u0

theorem row23a299n2 : Block 23 299 2 :=
  @merge 23 299 1 1 row23a299n1 row23a300n1

theorem s23a301u0 : After 23 301 0 22 :=
  after_end 301 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a301u0)

theorem row23a301n1 : Block 23 301 1 :=
  after_row 301 22 (by decide) s23a301u0

theorem s23a302u0 : After 23 302 0 22 :=
  after_end 302 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a302u0)

theorem row23a302n1 : Block 23 302 1 :=
  after_row 302 22 (by decide) s23a302u0

theorem row23a301n2 : Block 23 301 2 :=
  @merge 23 301 1 1 row23a301n1 row23a302n1

theorem row23a299n4 : Block 23 299 4 :=
  @merge 23 299 2 2 row23a299n2 row23a301n2

theorem s23a303u0 : After 23 303 0 22 :=
  after_end 303 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a303u0)

theorem row23a303n1 : Block 23 303 1 :=
  after_row 303 22 (by decide) s23a303u0

theorem s23a304u0 : After 23 304 0 22 :=
  after_end 304 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a304u0)

theorem row23a304n1 : Block 23 304 1 :=
  after_row 304 22 (by decide) s23a304u0

theorem row23a303n2 : Block 23 303 2 :=
  @merge 23 303 1 1 row23a303n1 row23a304n1

theorem s23a305u0 : After 23 305 0 22 :=
  after_end 305 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a305u0)

theorem row23a305n1 : Block 23 305 1 :=
  after_row 305 22 (by decide) s23a305u0

theorem s23a306u0 : After 23 306 0 22 :=
  after_end 306 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a306u0)

theorem row23a306n1 : Block 23 306 1 :=
  after_row 306 22 (by decide) s23a306u0

theorem s23a307u0 : After 23 307 0 22 :=
  after_end 307 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a307u0)

theorem row23a307n1 : Block 23 307 1 :=
  after_row 307 22 (by decide) s23a307u0

theorem row23a306n2 : Block 23 306 2 :=
  @merge 23 306 1 1 row23a306n1 row23a307n1

theorem row23a305n3 : Block 23 305 3 :=
  @merge 23 305 1 2 row23a305n1 row23a306n2

theorem row23a303n5 : Block 23 303 5 :=
  @merge 23 303 2 3 row23a303n2 row23a305n3

theorem row23a299n9 : Block 23 299 9 :=
  @merge 23 299 4 5 row23a299n4 row23a303n5

theorem row23a291n17 : Block 23 291 17 :=
  @merge 23 291 8 9 row23a291n8 row23a299n9

theorem row23a275n33 : Block 23 275 33 :=
  @merge 23 275 16 17 row23a275n16 row23a291n17

theorem row23a243n65 : Block 23 243 65 :=
  @merge 23 243 32 33 row23a243n32 row23a275n33

theorem s23a308u0 : After 23 308 0 22 :=
  after_end 308 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a308u0)

theorem row23a308n1 : Block 23 308 1 :=
  after_row 308 22 (by decide) s23a308u0

theorem s23a309u0 : After 23 309 0 22 :=
  after_end 309 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a309u0)

theorem row23a309n1 : Block 23 309 1 :=
  after_row 309 22 (by decide) s23a309u0

theorem s23a310u0 : After 23 310 0 22 :=
  after_end 310 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a310u0)

theorem row23a310n1 : Block 23 310 1 :=
  after_row 310 22 (by decide) s23a310u0

theorem row23a309n2 : Block 23 309 2 :=
  @merge 23 309 1 1 row23a309n1 row23a310n1

theorem row23a308n3 : Block 23 308 3 :=
  @merge 23 308 1 2 row23a308n1 row23a309n2

theorem s23a311u0 : After 23 311 0 22 :=
  after_end 311 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a311u0)

theorem row23a311n1 : Block 23 311 1 :=
  after_row 311 22 (by decide) s23a311u0

theorem s23a312u0 : After 23 312 0 22 :=
  after_end 312 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a312u0)

theorem row23a312n1 : Block 23 312 1 :=
  after_row 312 22 (by decide) s23a312u0

theorem row23a311n2 : Block 23 311 2 :=
  @merge 23 311 1 1 row23a311n1 row23a312n1

theorem s23a313u0 : After 23 313 0 22 :=
  after_end 313 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a313u0)

theorem row23a313n1 : Block 23 313 1 :=
  after_row 313 22 (by decide) s23a313u0

theorem s23a314u0 : After 23 314 0 22 :=
  after_end 314 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a314u0)

theorem row23a314n1 : Block 23 314 1 :=
  after_row 314 22 (by decide) s23a314u0

theorem row23a313n2 : Block 23 313 2 :=
  @merge 23 313 1 1 row23a313n1 row23a314n1

theorem row23a311n4 : Block 23 311 4 :=
  @merge 23 311 2 2 row23a311n2 row23a313n2

theorem row23a308n7 : Block 23 308 7 :=
  @merge 23 308 3 4 row23a308n3 row23a311n4

theorem s23a315u0 : After 23 315 0 22 :=
  after_end 315 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a315u0)

theorem row23a315n1 : Block 23 315 1 :=
  after_row 315 22 (by decide) s23a315u0

theorem s23a316u0 : After 23 316 0 22 :=
  after_end 316 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a316u0)

theorem row23a316n1 : Block 23 316 1 :=
  after_row 316 22 (by decide) s23a316u0

theorem row23a315n2 : Block 23 315 2 :=
  @merge 23 315 1 1 row23a315n1 row23a316n1

theorem s23a317u0 : After 23 317 0 22 :=
  after_end 317 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a317u0)

theorem row23a317n1 : Block 23 317 1 :=
  after_row 317 22 (by decide) s23a317u0

theorem s23a318u0 : After 23 318 0 22 :=
  after_end 318 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a318u0)

theorem row23a318n1 : Block 23 318 1 :=
  after_row 318 22 (by decide) s23a318u0

theorem row23a317n2 : Block 23 317 2 :=
  @merge 23 317 1 1 row23a317n1 row23a318n1

theorem row23a315n4 : Block 23 315 4 :=
  @merge 23 315 2 2 row23a315n2 row23a317n2

theorem s23a319u0 : After 23 319 0 22 :=
  after_end 319 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a319u0)

theorem row23a319n1 : Block 23 319 1 :=
  after_row 319 22 (by decide) s23a319u0

theorem s23a320u0 : After 23 320 0 22 :=
  after_end 320 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a320u0)

theorem row23a320n1 : Block 23 320 1 :=
  after_row 320 22 (by decide) s23a320u0

theorem row23a319n2 : Block 23 319 2 :=
  @merge 23 319 1 1 row23a319n1 row23a320n1

theorem s23a321u0 : After 23 321 0 22 :=
  after_end 321 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a321u0)

theorem row23a321n1 : Block 23 321 1 :=
  after_row 321 22 (by decide) s23a321u0

theorem s23a322u0 : After 23 322 0 22 :=
  after_end 322 0 22 (by decide) (by decide) (Light.liftFew Light.cs23a322u0)

theorem row23a322n1 : Block 23 322 1 :=
  after_row 322 22 (by decide) s23a322u0

theorem row23a321n2 : Block 23 321 2 :=
  @merge 23 321 1 1 row23a321n1 row23a322n1

theorem row23a319n4 : Block 23 319 4 :=
  @merge 23 319 2 2 row23a319n2 row23a321n2

theorem row23a315n8 : Block 23 315 8 :=
  @merge 23 315 4 4 row23a315n4 row23a319n4

theorem row23a308n15 : Block 23 308 15 :=
  @merge 23 308 7 8 row23a308n7 row23a315n8

theorem row23a48n130 : Block 23 48 130 :=
  @merge 23 48 65 65 row23a48n65 row23a113n65

theorem row23a243n80 : Block 23 243 80 :=
  @merge 23 243 65 15 row23a243n65 row23a308n15

theorem row23a178n145 : Block 23 178 145 :=
  @merge 23 178 65 80 row23a178n65 row23a243n80

theorem row23a48n275 : Block 23 48 275 :=
  @merge 23 48 130 145 row23a48n130 row23a178n145

theorem s24a50u0 : After 24 50 0 23 :=
  after_end 50 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a50u0)

theorem row24a50n1 : Block 24 50 1 :=
  after_row 50 23 (by decide) s24a50u0

theorem s24a51u0 : After 24 51 0 23 :=
  after_end 51 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a51u0)

theorem row24a51n1 : Block 24 51 1 :=
  after_row 51 23 (by decide) s24a51u0

theorem row24a50n2 : Block 24 50 2 :=
  @merge 24 50 1 1 row24a50n1 row24a51n1

theorem s24a52u0 : After 24 52 0 23 :=
  after_end 52 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a52u0)

theorem row24a52n1 : Block 24 52 1 :=
  after_row 52 23 (by decide) s24a52u0

theorem s24a53u0 : After 24 53 0 23 :=
  after_end 53 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a53u0)

theorem row24a53n1 : Block 24 53 1 :=
  after_row 53 23 (by decide) s24a53u0

theorem row24a52n2 : Block 24 52 2 :=
  @merge 24 52 1 1 row24a52n1 row24a53n1

theorem row24a50n4 : Block 24 50 4 :=
  @merge 24 50 2 2 row24a50n2 row24a52n2

theorem s24a54u0 : After 24 54 0 23 :=
  after_end 54 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a54u0)

theorem row24a54n1 : Block 24 54 1 :=
  after_row 54 23 (by decide) s24a54u0

theorem s24a55u0 : After 24 55 0 23 :=
  after_end 55 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a55u0)

theorem row24a55n1 : Block 24 55 1 :=
  after_row 55 23 (by decide) s24a55u0

theorem row24a54n2 : Block 24 54 2 :=
  @merge 24 54 1 1 row24a54n1 row24a55n1

theorem s24a56u0 : After 24 56 0 23 :=
  after_end 56 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a56u0)

theorem row24a56n1 : Block 24 56 1 :=
  after_row 56 23 (by decide) s24a56u0

theorem s24a57u0 : After 24 57 0 23 :=
  after_end 57 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a57u0)

theorem row24a57n1 : Block 24 57 1 :=
  after_row 57 23 (by decide) s24a57u0

theorem row24a56n2 : Block 24 56 2 :=
  @merge 24 56 1 1 row24a56n1 row24a57n1

theorem row24a54n4 : Block 24 54 4 :=
  @merge 24 54 2 2 row24a54n2 row24a56n2

theorem row24a50n8 : Block 24 50 8 :=
  @merge 24 50 4 4 row24a50n4 row24a54n4

theorem s24a58u0 : After 24 58 0 23 :=
  after_end 58 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a58u0)

theorem row24a58n1 : Block 24 58 1 :=
  after_row 58 23 (by decide) s24a58u0

theorem s24a59u0 : After 24 59 0 23 :=
  after_end 59 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a59u0)

theorem row24a59n1 : Block 24 59 1 :=
  after_row 59 23 (by decide) s24a59u0

theorem row24a58n2 : Block 24 58 2 :=
  @merge 24 58 1 1 row24a58n1 row24a59n1

theorem s24a60u0 : After 24 60 0 23 :=
  after_end 60 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a60u0)

theorem row24a60n1 : Block 24 60 1 :=
  after_row 60 23 (by decide) s24a60u0

theorem s24a61u0 : After 24 61 0 23 :=
  after_end 61 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a61u0)

theorem row24a61n1 : Block 24 61 1 :=
  after_row 61 23 (by decide) s24a61u0

theorem row24a60n2 : Block 24 60 2 :=
  @merge 24 60 1 1 row24a60n1 row24a61n1

theorem row24a58n4 : Block 24 58 4 :=
  @merge 24 58 2 2 row24a58n2 row24a60n2

theorem s24a62u0 : After 24 62 0 23 :=
  after_end 62 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a62u0)

theorem row24a62n1 : Block 24 62 1 :=
  after_row 62 23 (by decide) s24a62u0

theorem s24a63u0 : After 24 63 0 23 :=
  after_end 63 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a63u0)

theorem row24a63n1 : Block 24 63 1 :=
  after_row 63 23 (by decide) s24a63u0

theorem row24a62n2 : Block 24 62 2 :=
  @merge 24 62 1 1 row24a62n1 row24a63n1

theorem s24a64u0 : After 24 64 0 23 :=
  after_end 64 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a64u0)

theorem row24a64n1 : Block 24 64 1 :=
  after_row 64 23 (by decide) s24a64u0

theorem s24a65u0 : After 24 65 0 23 :=
  after_end 65 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a65u0)

theorem row24a65n1 : Block 24 65 1 :=
  after_row 65 23 (by decide) s24a65u0

theorem row24a64n2 : Block 24 64 2 :=
  @merge 24 64 1 1 row24a64n1 row24a65n1

theorem row24a62n4 : Block 24 62 4 :=
  @merge 24 62 2 2 row24a62n2 row24a64n2

theorem row24a58n8 : Block 24 58 8 :=
  @merge 24 58 4 4 row24a58n4 row24a62n4

theorem row24a50n16 : Block 24 50 16 :=
  @merge 24 50 8 8 row24a50n8 row24a58n8

theorem s24a66u0 : After 24 66 0 23 :=
  after_end 66 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a66u0)

theorem row24a66n1 : Block 24 66 1 :=
  after_row 66 23 (by decide) s24a66u0

theorem s24a67u0 : After 24 67 0 23 :=
  after_end 67 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a67u0)

theorem row24a67n1 : Block 24 67 1 :=
  after_row 67 23 (by decide) s24a67u0

theorem row24a66n2 : Block 24 66 2 :=
  @merge 24 66 1 1 row24a66n1 row24a67n1

theorem s24a68u0 : After 24 68 0 23 :=
  after_end 68 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a68u0)

theorem row24a68n1 : Block 24 68 1 :=
  after_row 68 23 (by decide) s24a68u0

theorem s24a69u0 : After 24 69 0 23 :=
  after_end 69 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a69u0)

theorem row24a69n1 : Block 24 69 1 :=
  after_row 69 23 (by decide) s24a69u0

theorem row24a68n2 : Block 24 68 2 :=
  @merge 24 68 1 1 row24a68n1 row24a69n1

theorem row24a66n4 : Block 24 66 4 :=
  @merge 24 66 2 2 row24a66n2 row24a68n2

theorem s24a70u0 : After 24 70 0 23 :=
  after_end 70 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a70u0)

theorem row24a70n1 : Block 24 70 1 :=
  after_row 70 23 (by decide) s24a70u0

theorem s24a71u0 : After 24 71 0 23 :=
  after_end 71 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a71u0)

theorem row24a71n1 : Block 24 71 1 :=
  after_row 71 23 (by decide) s24a71u0

theorem row24a70n2 : Block 24 70 2 :=
  @merge 24 70 1 1 row24a70n1 row24a71n1

theorem s24a72u0 : After 24 72 0 23 :=
  after_end 72 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a72u0)

theorem row24a72n1 : Block 24 72 1 :=
  after_row 72 23 (by decide) s24a72u0

theorem s24a73u0 : After 24 73 0 23 :=
  after_end 73 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a73u0)

theorem row24a73n1 : Block 24 73 1 :=
  after_row 73 23 (by decide) s24a73u0

theorem row24a72n2 : Block 24 72 2 :=
  @merge 24 72 1 1 row24a72n1 row24a73n1

theorem row24a70n4 : Block 24 70 4 :=
  @merge 24 70 2 2 row24a70n2 row24a72n2

theorem row24a66n8 : Block 24 66 8 :=
  @merge 24 66 4 4 row24a66n4 row24a70n4

theorem s24a74u0 : After 24 74 0 23 :=
  after_end 74 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a74u0)

theorem row24a74n1 : Block 24 74 1 :=
  after_row 74 23 (by decide) s24a74u0

theorem s24a75u0 : After 24 75 0 23 :=
  after_end 75 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a75u0)

theorem row24a75n1 : Block 24 75 1 :=
  after_row 75 23 (by decide) s24a75u0

theorem row24a74n2 : Block 24 74 2 :=
  @merge 24 74 1 1 row24a74n1 row24a75n1

theorem s24a76u0 : After 24 76 0 23 :=
  after_end 76 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a76u0)

theorem row24a76n1 : Block 24 76 1 :=
  after_row 76 23 (by decide) s24a76u0

theorem s24a77u0 : After 24 77 0 23 :=
  after_end 77 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a77u0)

theorem row24a77n1 : Block 24 77 1 :=
  after_row 77 23 (by decide) s24a77u0

theorem row24a76n2 : Block 24 76 2 :=
  @merge 24 76 1 1 row24a76n1 row24a77n1

theorem row24a74n4 : Block 24 74 4 :=
  @merge 24 74 2 2 row24a74n2 row24a76n2

theorem s24a78u0 : After 24 78 0 23 :=
  after_end 78 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a78u0)

theorem row24a78n1 : Block 24 78 1 :=
  after_row 78 23 (by decide) s24a78u0

theorem s24a79u0 : After 24 79 0 23 :=
  after_end 79 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a79u0)

theorem row24a79n1 : Block 24 79 1 :=
  after_row 79 23 (by decide) s24a79u0

theorem row24a78n2 : Block 24 78 2 :=
  @merge 24 78 1 1 row24a78n1 row24a79n1

theorem s24a80u0 : After 24 80 0 23 :=
  after_end 80 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a80u0)

theorem row24a80n1 : Block 24 80 1 :=
  after_row 80 23 (by decide) s24a80u0

theorem s24a81u0 : After 24 81 0 23 :=
  after_end 81 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a81u0)

theorem row24a81n1 : Block 24 81 1 :=
  after_row 81 23 (by decide) s24a81u0

theorem row24a80n2 : Block 24 80 2 :=
  @merge 24 80 1 1 row24a80n1 row24a81n1

theorem row24a78n4 : Block 24 78 4 :=
  @merge 24 78 2 2 row24a78n2 row24a80n2

theorem row24a74n8 : Block 24 74 8 :=
  @merge 24 74 4 4 row24a74n4 row24a78n4

theorem row24a66n16 : Block 24 66 16 :=
  @merge 24 66 8 8 row24a66n8 row24a74n8

theorem row24a50n32 : Block 24 50 32 :=
  @merge 24 50 16 16 row24a50n16 row24a66n16

theorem s24a82u0 : After 24 82 0 23 :=
  after_end 82 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a82u0)

theorem row24a82n1 : Block 24 82 1 :=
  after_row 82 23 (by decide) s24a82u0

theorem s24a83u0 : After 24 83 0 23 :=
  after_end 83 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a83u0)

theorem row24a83n1 : Block 24 83 1 :=
  after_row 83 23 (by decide) s24a83u0

theorem row24a82n2 : Block 24 82 2 :=
  @merge 24 82 1 1 row24a82n1 row24a83n1

theorem s24a84u0 : After 24 84 0 23 :=
  after_end 84 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a84u0)

theorem row24a84n1 : Block 24 84 1 :=
  after_row 84 23 (by decide) s24a84u0

theorem s24a85u0 : After 24 85 0 23 :=
  after_end 85 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a85u0)

theorem row24a85n1 : Block 24 85 1 :=
  after_row 85 23 (by decide) s24a85u0

theorem row24a84n2 : Block 24 84 2 :=
  @merge 24 84 1 1 row24a84n1 row24a85n1

theorem row24a82n4 : Block 24 82 4 :=
  @merge 24 82 2 2 row24a82n2 row24a84n2

theorem s24a86u0 : After 24 86 0 23 :=
  after_end 86 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a86u0)

theorem row24a86n1 : Block 24 86 1 :=
  after_row 86 23 (by decide) s24a86u0

theorem s24a87u0 : After 24 87 0 23 :=
  after_end 87 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a87u0)

theorem row24a87n1 : Block 24 87 1 :=
  after_row 87 23 (by decide) s24a87u0

theorem row24a86n2 : Block 24 86 2 :=
  @merge 24 86 1 1 row24a86n1 row24a87n1

theorem s24a88u0 : After 24 88 0 23 :=
  after_end 88 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a88u0)

theorem row24a88n1 : Block 24 88 1 :=
  after_row 88 23 (by decide) s24a88u0

theorem s24a89u0 : After 24 89 0 23 :=
  after_end 89 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a89u0)

theorem row24a89n1 : Block 24 89 1 :=
  after_row 89 23 (by decide) s24a89u0

theorem row24a88n2 : Block 24 88 2 :=
  @merge 24 88 1 1 row24a88n1 row24a89n1

theorem row24a86n4 : Block 24 86 4 :=
  @merge 24 86 2 2 row24a86n2 row24a88n2

theorem row24a82n8 : Block 24 82 8 :=
  @merge 24 82 4 4 row24a82n4 row24a86n4

theorem s24a90u0 : After 24 90 0 23 :=
  after_end 90 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a90u0)

theorem row24a90n1 : Block 24 90 1 :=
  after_row 90 23 (by decide) s24a90u0

theorem s24a91u0 : After 24 91 0 23 :=
  after_end 91 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a91u0)

theorem row24a91n1 : Block 24 91 1 :=
  after_row 91 23 (by decide) s24a91u0

theorem row24a90n2 : Block 24 90 2 :=
  @merge 24 90 1 1 row24a90n1 row24a91n1

theorem s24a92u0 : After 24 92 0 23 :=
  after_end 92 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a92u0)

theorem row24a92n1 : Block 24 92 1 :=
  after_row 92 23 (by decide) s24a92u0

theorem s24a93u0 : After 24 93 0 23 :=
  after_end 93 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a93u0)

theorem row24a93n1 : Block 24 93 1 :=
  after_row 93 23 (by decide) s24a93u0

theorem row24a92n2 : Block 24 92 2 :=
  @merge 24 92 1 1 row24a92n1 row24a93n1

theorem row24a90n4 : Block 24 90 4 :=
  @merge 24 90 2 2 row24a90n2 row24a92n2

theorem s24a94u0 : After 24 94 0 23 :=
  after_end 94 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a94u0)

theorem row24a94n1 : Block 24 94 1 :=
  after_row 94 23 (by decide) s24a94u0

theorem s24a95u0 : After 24 95 0 23 :=
  after_end 95 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a95u0)

theorem row24a95n1 : Block 24 95 1 :=
  after_row 95 23 (by decide) s24a95u0

theorem row24a94n2 : Block 24 94 2 :=
  @merge 24 94 1 1 row24a94n1 row24a95n1

theorem s24a96u0 : After 24 96 0 23 :=
  after_end 96 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a96u0)

theorem row24a96n1 : Block 24 96 1 :=
  after_row 96 23 (by decide) s24a96u0

theorem s24a97u0 : After 24 97 0 23 :=
  after_end 97 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a97u0)

theorem row24a97n1 : Block 24 97 1 :=
  after_row 97 23 (by decide) s24a97u0

theorem row24a96n2 : Block 24 96 2 :=
  @merge 24 96 1 1 row24a96n1 row24a97n1

theorem row24a94n4 : Block 24 94 4 :=
  @merge 24 94 2 2 row24a94n2 row24a96n2

theorem row24a90n8 : Block 24 90 8 :=
  @merge 24 90 4 4 row24a90n4 row24a94n4

theorem row24a82n16 : Block 24 82 16 :=
  @merge 24 82 8 8 row24a82n8 row24a90n8

theorem s24a98u0 : After 24 98 0 23 :=
  after_end 98 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a98u0)

theorem row24a98n1 : Block 24 98 1 :=
  after_row 98 23 (by decide) s24a98u0

theorem s24a99u0 : After 24 99 0 23 :=
  after_end 99 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a99u0)

theorem row24a99n1 : Block 24 99 1 :=
  after_row 99 23 (by decide) s24a99u0

theorem row24a98n2 : Block 24 98 2 :=
  @merge 24 98 1 1 row24a98n1 row24a99n1

theorem s24a100u0 : After 24 100 0 23 :=
  after_end 100 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a100u0)

theorem row24a100n1 : Block 24 100 1 :=
  after_row 100 23 (by decide) s24a100u0

theorem s24a101u0 : After 24 101 0 23 :=
  after_end 101 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a101u0)

theorem row24a101n1 : Block 24 101 1 :=
  after_row 101 23 (by decide) s24a101u0

theorem row24a100n2 : Block 24 100 2 :=
  @merge 24 100 1 1 row24a100n1 row24a101n1

theorem row24a98n4 : Block 24 98 4 :=
  @merge 24 98 2 2 row24a98n2 row24a100n2

theorem s24a102u0 : After 24 102 0 23 :=
  after_end 102 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a102u0)

theorem row24a102n1 : Block 24 102 1 :=
  after_row 102 23 (by decide) s24a102u0

theorem s24a103u0 : After 24 103 0 23 :=
  after_end 103 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a103u0)

theorem row24a103n1 : Block 24 103 1 :=
  after_row 103 23 (by decide) s24a103u0

theorem row24a102n2 : Block 24 102 2 :=
  @merge 24 102 1 1 row24a102n1 row24a103n1

theorem s24a104u0 : After 24 104 0 23 :=
  after_end 104 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a104u0)

theorem row24a104n1 : Block 24 104 1 :=
  after_row 104 23 (by decide) s24a104u0

theorem s24a105u0 : After 24 105 0 23 :=
  after_end 105 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a105u0)

theorem row24a105n1 : Block 24 105 1 :=
  after_row 105 23 (by decide) s24a105u0

theorem row24a104n2 : Block 24 104 2 :=
  @merge 24 104 1 1 row24a104n1 row24a105n1

theorem row24a102n4 : Block 24 102 4 :=
  @merge 24 102 2 2 row24a102n2 row24a104n2

theorem row24a98n8 : Block 24 98 8 :=
  @merge 24 98 4 4 row24a98n4 row24a102n4

theorem s24a106u0 : After 24 106 0 23 :=
  after_end 106 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a106u0)

theorem row24a106n1 : Block 24 106 1 :=
  after_row 106 23 (by decide) s24a106u0

theorem s24a107u0 : After 24 107 0 23 :=
  after_end 107 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a107u0)

theorem row24a107n1 : Block 24 107 1 :=
  after_row 107 23 (by decide) s24a107u0

theorem row24a106n2 : Block 24 106 2 :=
  @merge 24 106 1 1 row24a106n1 row24a107n1

theorem s24a108u0 : After 24 108 0 23 :=
  after_end 108 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a108u0)

theorem row24a108n1 : Block 24 108 1 :=
  after_row 108 23 (by decide) s24a108u0

theorem s24a109u0 : After 24 109 0 23 :=
  after_end 109 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a109u0)

theorem row24a109n1 : Block 24 109 1 :=
  after_row 109 23 (by decide) s24a109u0

theorem row24a108n2 : Block 24 108 2 :=
  @merge 24 108 1 1 row24a108n1 row24a109n1

theorem row24a106n4 : Block 24 106 4 :=
  @merge 24 106 2 2 row24a106n2 row24a108n2

theorem s24a110u0 : After 24 110 0 23 :=
  after_end 110 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a110u0)

theorem row24a110n1 : Block 24 110 1 :=
  after_row 110 23 (by decide) s24a110u0

theorem s24a111u0 : After 24 111 0 23 :=
  after_end 111 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a111u0)

theorem row24a111n1 : Block 24 111 1 :=
  after_row 111 23 (by decide) s24a111u0

theorem row24a110n2 : Block 24 110 2 :=
  @merge 24 110 1 1 row24a110n1 row24a111n1

theorem s24a112u0 : After 24 112 0 23 :=
  after_end 112 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a112u0)

theorem row24a112n1 : Block 24 112 1 :=
  after_row 112 23 (by decide) s24a112u0

theorem s24a113u0 : After 24 113 0 23 :=
  after_end 113 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a113u0)

theorem row24a113n1 : Block 24 113 1 :=
  after_row 113 23 (by decide) s24a113u0

theorem s24a114u0 : After 24 114 0 23 :=
  after_end 114 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a114u0)

theorem row24a114n1 : Block 24 114 1 :=
  after_row 114 23 (by decide) s24a114u0

theorem row24a113n2 : Block 24 113 2 :=
  @merge 24 113 1 1 row24a113n1 row24a114n1

theorem row24a112n3 : Block 24 112 3 :=
  @merge 24 112 1 2 row24a112n1 row24a113n2

theorem row24a110n5 : Block 24 110 5 :=
  @merge 24 110 2 3 row24a110n2 row24a112n3

theorem row24a106n9 : Block 24 106 9 :=
  @merge 24 106 4 5 row24a106n4 row24a110n5

theorem row24a98n17 : Block 24 98 17 :=
  @merge 24 98 8 9 row24a98n8 row24a106n9

theorem row24a82n33 : Block 24 82 33 :=
  @merge 24 82 16 17 row24a82n16 row24a98n17

theorem row24a50n65 : Block 24 50 65 :=
  @merge 24 50 32 33 row24a50n32 row24a82n33

theorem s24a115u0 : After 24 115 0 23 :=
  after_end 115 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a115u0)

theorem row24a115n1 : Block 24 115 1 :=
  after_row 115 23 (by decide) s24a115u0

theorem s24a116u0 : After 24 116 0 23 :=
  after_end 116 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a116u0)

theorem row24a116n1 : Block 24 116 1 :=
  after_row 116 23 (by decide) s24a116u0

theorem row24a115n2 : Block 24 115 2 :=
  @merge 24 115 1 1 row24a115n1 row24a116n1

theorem s24a117u0 : After 24 117 0 23 :=
  after_end 117 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a117u0)

theorem row24a117n1 : Block 24 117 1 :=
  after_row 117 23 (by decide) s24a117u0

theorem s24a118u0 : After 24 118 0 23 :=
  after_end 118 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a118u0)

theorem row24a118n1 : Block 24 118 1 :=
  after_row 118 23 (by decide) s24a118u0

theorem row24a117n2 : Block 24 117 2 :=
  @merge 24 117 1 1 row24a117n1 row24a118n1

theorem row24a115n4 : Block 24 115 4 :=
  @merge 24 115 2 2 row24a115n2 row24a117n2

theorem s24a119u0 : After 24 119 0 23 :=
  after_end 119 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a119u0)

theorem row24a119n1 : Block 24 119 1 :=
  after_row 119 23 (by decide) s24a119u0

theorem s24a120u0 : After 24 120 0 23 :=
  after_end 120 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a120u0)

theorem row24a120n1 : Block 24 120 1 :=
  after_row 120 23 (by decide) s24a120u0

theorem row24a119n2 : Block 24 119 2 :=
  @merge 24 119 1 1 row24a119n1 row24a120n1

theorem s24a121u0 : After 24 121 0 23 :=
  after_end 121 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a121u0)

theorem row24a121n1 : Block 24 121 1 :=
  after_row 121 23 (by decide) s24a121u0

theorem s24a122u0 : After 24 122 0 23 :=
  after_end 122 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a122u0)

theorem row24a122n1 : Block 24 122 1 :=
  after_row 122 23 (by decide) s24a122u0

theorem row24a121n2 : Block 24 121 2 :=
  @merge 24 121 1 1 row24a121n1 row24a122n1

theorem row24a119n4 : Block 24 119 4 :=
  @merge 24 119 2 2 row24a119n2 row24a121n2

theorem row24a115n8 : Block 24 115 8 :=
  @merge 24 115 4 4 row24a115n4 row24a119n4

theorem s24a123u0 : After 24 123 0 23 :=
  after_end 123 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a123u0)

theorem row24a123n1 : Block 24 123 1 :=
  after_row 123 23 (by decide) s24a123u0

theorem s24a124u0 : After 24 124 0 23 :=
  after_end 124 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a124u0)

theorem row24a124n1 : Block 24 124 1 :=
  after_row 124 23 (by decide) s24a124u0

theorem row24a123n2 : Block 24 123 2 :=
  @merge 24 123 1 1 row24a123n1 row24a124n1

theorem s24a125u0 : After 24 125 0 23 :=
  after_end 125 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a125u0)

theorem row24a125n1 : Block 24 125 1 :=
  after_row 125 23 (by decide) s24a125u0

theorem s24a126u0 : After 24 126 0 23 :=
  after_end 126 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a126u0)

theorem row24a126n1 : Block 24 126 1 :=
  after_row 126 23 (by decide) s24a126u0

theorem row24a125n2 : Block 24 125 2 :=
  @merge 24 125 1 1 row24a125n1 row24a126n1

theorem row24a123n4 : Block 24 123 4 :=
  @merge 24 123 2 2 row24a123n2 row24a125n2

theorem s24a127u0 : After 24 127 0 23 :=
  after_end 127 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a127u0)

theorem row24a127n1 : Block 24 127 1 :=
  after_row 127 23 (by decide) s24a127u0

theorem s24a128u0 : After 24 128 0 23 :=
  after_end 128 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a128u0)

theorem row24a128n1 : Block 24 128 1 :=
  after_row 128 23 (by decide) s24a128u0

theorem row24a127n2 : Block 24 127 2 :=
  @merge 24 127 1 1 row24a127n1 row24a128n1

theorem s24a129u0 : After 24 129 0 23 :=
  after_end 129 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a129u0)

theorem row24a129n1 : Block 24 129 1 :=
  after_row 129 23 (by decide) s24a129u0

theorem s24a130u0 : After 24 130 0 23 :=
  after_end 130 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a130u0)

theorem row24a130n1 : Block 24 130 1 :=
  after_row 130 23 (by decide) s24a130u0

theorem row24a129n2 : Block 24 129 2 :=
  @merge 24 129 1 1 row24a129n1 row24a130n1

theorem row24a127n4 : Block 24 127 4 :=
  @merge 24 127 2 2 row24a127n2 row24a129n2

theorem row24a123n8 : Block 24 123 8 :=
  @merge 24 123 4 4 row24a123n4 row24a127n4

theorem row24a115n16 : Block 24 115 16 :=
  @merge 24 115 8 8 row24a115n8 row24a123n8

theorem s24a131u0 : After 24 131 0 23 :=
  after_end 131 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a131u0)

theorem row24a131n1 : Block 24 131 1 :=
  after_row 131 23 (by decide) s24a131u0

theorem s24a132u0 : After 24 132 0 23 :=
  after_end 132 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a132u0)

theorem row24a132n1 : Block 24 132 1 :=
  after_row 132 23 (by decide) s24a132u0

theorem row24a131n2 : Block 24 131 2 :=
  @merge 24 131 1 1 row24a131n1 row24a132n1

theorem s24a133u0 : After 24 133 0 23 :=
  after_end 133 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a133u0)

theorem row24a133n1 : Block 24 133 1 :=
  after_row 133 23 (by decide) s24a133u0

theorem s24a134u0 : After 24 134 0 23 :=
  after_end 134 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a134u0)

theorem row24a134n1 : Block 24 134 1 :=
  after_row 134 23 (by decide) s24a134u0

theorem row24a133n2 : Block 24 133 2 :=
  @merge 24 133 1 1 row24a133n1 row24a134n1

theorem row24a131n4 : Block 24 131 4 :=
  @merge 24 131 2 2 row24a131n2 row24a133n2

theorem s24a135u0 : After 24 135 0 23 :=
  after_end 135 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a135u0)

theorem row24a135n1 : Block 24 135 1 :=
  after_row 135 23 (by decide) s24a135u0

theorem s24a136u0 : After 24 136 0 23 :=
  after_end 136 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a136u0)

theorem row24a136n1 : Block 24 136 1 :=
  after_row 136 23 (by decide) s24a136u0

theorem row24a135n2 : Block 24 135 2 :=
  @merge 24 135 1 1 row24a135n1 row24a136n1

theorem s24a137u0 : After 24 137 0 23 :=
  after_end 137 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a137u0)

theorem row24a137n1 : Block 24 137 1 :=
  after_row 137 23 (by decide) s24a137u0

theorem s24a138u0 : After 24 138 0 23 :=
  after_end 138 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a138u0)

theorem row24a138n1 : Block 24 138 1 :=
  after_row 138 23 (by decide) s24a138u0

theorem row24a137n2 : Block 24 137 2 :=
  @merge 24 137 1 1 row24a137n1 row24a138n1

theorem row24a135n4 : Block 24 135 4 :=
  @merge 24 135 2 2 row24a135n2 row24a137n2

theorem row24a131n8 : Block 24 131 8 :=
  @merge 24 131 4 4 row24a131n4 row24a135n4

theorem s24a139u0 : After 24 139 0 23 :=
  after_end 139 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a139u0)

theorem row24a139n1 : Block 24 139 1 :=
  after_row 139 23 (by decide) s24a139u0

theorem s24a140u0 : After 24 140 0 23 :=
  after_end 140 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a140u0)

theorem row24a140n1 : Block 24 140 1 :=
  after_row 140 23 (by decide) s24a140u0

theorem row24a139n2 : Block 24 139 2 :=
  @merge 24 139 1 1 row24a139n1 row24a140n1

theorem s24a141u0 : After 24 141 0 23 :=
  after_end 141 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a141u0)

theorem row24a141n1 : Block 24 141 1 :=
  after_row 141 23 (by decide) s24a141u0

theorem s24a142u0 : After 24 142 0 23 :=
  after_end 142 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a142u0)

theorem row24a142n1 : Block 24 142 1 :=
  after_row 142 23 (by decide) s24a142u0

theorem row24a141n2 : Block 24 141 2 :=
  @merge 24 141 1 1 row24a141n1 row24a142n1

theorem row24a139n4 : Block 24 139 4 :=
  @merge 24 139 2 2 row24a139n2 row24a141n2

theorem s24a143u0 : After 24 143 0 23 :=
  after_end 143 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a143u0)

theorem row24a143n1 : Block 24 143 1 :=
  after_row 143 23 (by decide) s24a143u0

theorem s24a144u0 : After 24 144 0 23 :=
  after_end 144 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a144u0)

theorem row24a144n1 : Block 24 144 1 :=
  after_row 144 23 (by decide) s24a144u0

theorem row24a143n2 : Block 24 143 2 :=
  @merge 24 143 1 1 row24a143n1 row24a144n1

theorem s24a145u0 : After 24 145 0 23 :=
  after_end 145 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a145u0)

theorem row24a145n1 : Block 24 145 1 :=
  after_row 145 23 (by decide) s24a145u0

theorem s24a146u0 : After 24 146 0 23 :=
  after_end 146 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a146u0)

theorem row24a146n1 : Block 24 146 1 :=
  after_row 146 23 (by decide) s24a146u0

theorem row24a145n2 : Block 24 145 2 :=
  @merge 24 145 1 1 row24a145n1 row24a146n1

theorem row24a143n4 : Block 24 143 4 :=
  @merge 24 143 2 2 row24a143n2 row24a145n2

theorem row24a139n8 : Block 24 139 8 :=
  @merge 24 139 4 4 row24a139n4 row24a143n4

theorem row24a131n16 : Block 24 131 16 :=
  @merge 24 131 8 8 row24a131n8 row24a139n8

theorem row24a115n32 : Block 24 115 32 :=
  @merge 24 115 16 16 row24a115n16 row24a131n16

theorem s24a147u0 : After 24 147 0 23 :=
  after_end 147 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a147u0)

theorem row24a147n1 : Block 24 147 1 :=
  after_row 147 23 (by decide) s24a147u0

theorem s24a148u0 : After 24 148 0 23 :=
  after_end 148 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a148u0)

theorem row24a148n1 : Block 24 148 1 :=
  after_row 148 23 (by decide) s24a148u0

theorem row24a147n2 : Block 24 147 2 :=
  @merge 24 147 1 1 row24a147n1 row24a148n1

theorem s24a149u0 : After 24 149 0 23 :=
  after_end 149 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a149u0)

theorem row24a149n1 : Block 24 149 1 :=
  after_row 149 23 (by decide) s24a149u0

theorem s24a150u0 : After 24 150 0 23 :=
  after_end 150 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a150u0)

theorem row24a150n1 : Block 24 150 1 :=
  after_row 150 23 (by decide) s24a150u0

theorem row24a149n2 : Block 24 149 2 :=
  @merge 24 149 1 1 row24a149n1 row24a150n1

theorem row24a147n4 : Block 24 147 4 :=
  @merge 24 147 2 2 row24a147n2 row24a149n2

theorem s24a151u0 : After 24 151 0 23 :=
  after_end 151 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a151u0)

theorem row24a151n1 : Block 24 151 1 :=
  after_row 151 23 (by decide) s24a151u0

theorem s24a152u0 : After 24 152 0 23 :=
  after_end 152 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a152u0)

theorem row24a152n1 : Block 24 152 1 :=
  after_row 152 23 (by decide) s24a152u0

theorem row24a151n2 : Block 24 151 2 :=
  @merge 24 151 1 1 row24a151n1 row24a152n1

theorem s24a153u0 : After 24 153 0 23 :=
  after_end 153 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a153u0)

theorem row24a153n1 : Block 24 153 1 :=
  after_row 153 23 (by decide) s24a153u0

theorem s24a154u0 : After 24 154 0 23 :=
  after_end 154 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a154u0)

theorem row24a154n1 : Block 24 154 1 :=
  after_row 154 23 (by decide) s24a154u0

theorem row24a153n2 : Block 24 153 2 :=
  @merge 24 153 1 1 row24a153n1 row24a154n1

theorem row24a151n4 : Block 24 151 4 :=
  @merge 24 151 2 2 row24a151n2 row24a153n2

theorem row24a147n8 : Block 24 147 8 :=
  @merge 24 147 4 4 row24a147n4 row24a151n4

theorem s24a155u0 : After 24 155 0 23 :=
  after_end 155 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a155u0)

theorem row24a155n1 : Block 24 155 1 :=
  after_row 155 23 (by decide) s24a155u0

theorem s24a156u0 : After 24 156 0 23 :=
  after_end 156 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a156u0)

theorem row24a156n1 : Block 24 156 1 :=
  after_row 156 23 (by decide) s24a156u0

theorem row24a155n2 : Block 24 155 2 :=
  @merge 24 155 1 1 row24a155n1 row24a156n1

theorem s24a157u0 : After 24 157 0 23 :=
  after_end 157 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a157u0)

theorem row24a157n1 : Block 24 157 1 :=
  after_row 157 23 (by decide) s24a157u0

theorem s24a158u0 : After 24 158 0 23 :=
  after_end 158 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a158u0)

theorem row24a158n1 : Block 24 158 1 :=
  after_row 158 23 (by decide) s24a158u0

theorem row24a157n2 : Block 24 157 2 :=
  @merge 24 157 1 1 row24a157n1 row24a158n1

theorem row24a155n4 : Block 24 155 4 :=
  @merge 24 155 2 2 row24a155n2 row24a157n2

theorem s24a159u0 : After 24 159 0 23 :=
  after_end 159 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a159u0)

theorem row24a159n1 : Block 24 159 1 :=
  after_row 159 23 (by decide) s24a159u0

theorem s24a160u0 : After 24 160 0 23 :=
  after_end 160 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a160u0)

theorem row24a160n1 : Block 24 160 1 :=
  after_row 160 23 (by decide) s24a160u0

theorem row24a159n2 : Block 24 159 2 :=
  @merge 24 159 1 1 row24a159n1 row24a160n1

theorem s24a161u0 : After 24 161 0 23 :=
  after_end 161 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a161u0)

theorem row24a161n1 : Block 24 161 1 :=
  after_row 161 23 (by decide) s24a161u0

theorem s24a162u0 : After 24 162 0 23 :=
  after_end 162 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a162u0)

theorem row24a162n1 : Block 24 162 1 :=
  after_row 162 23 (by decide) s24a162u0

theorem row24a161n2 : Block 24 161 2 :=
  @merge 24 161 1 1 row24a161n1 row24a162n1

theorem row24a159n4 : Block 24 159 4 :=
  @merge 24 159 2 2 row24a159n2 row24a161n2

theorem row24a155n8 : Block 24 155 8 :=
  @merge 24 155 4 4 row24a155n4 row24a159n4

theorem row24a147n16 : Block 24 147 16 :=
  @merge 24 147 8 8 row24a147n8 row24a155n8

theorem s24a163u0 : After 24 163 0 23 :=
  after_end 163 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a163u0)

theorem row24a163n1 : Block 24 163 1 :=
  after_row 163 23 (by decide) s24a163u0

theorem s24a164u0 : After 24 164 0 23 :=
  after_end 164 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a164u0)

theorem row24a164n1 : Block 24 164 1 :=
  after_row 164 23 (by decide) s24a164u0

theorem row24a163n2 : Block 24 163 2 :=
  @merge 24 163 1 1 row24a163n1 row24a164n1

theorem s24a165u0 : After 24 165 0 23 :=
  after_end 165 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a165u0)

theorem row24a165n1 : Block 24 165 1 :=
  after_row 165 23 (by decide) s24a165u0

theorem s24a166u0 : After 24 166 0 23 :=
  after_end 166 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a166u0)

theorem row24a166n1 : Block 24 166 1 :=
  after_row 166 23 (by decide) s24a166u0

theorem row24a165n2 : Block 24 165 2 :=
  @merge 24 165 1 1 row24a165n1 row24a166n1

theorem row24a163n4 : Block 24 163 4 :=
  @merge 24 163 2 2 row24a163n2 row24a165n2

theorem s24a167u0 : After 24 167 0 23 :=
  after_end 167 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a167u0)

theorem row24a167n1 : Block 24 167 1 :=
  after_row 167 23 (by decide) s24a167u0

theorem s24a168u0 : After 24 168 0 23 :=
  after_end 168 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a168u0)

theorem row24a168n1 : Block 24 168 1 :=
  after_row 168 23 (by decide) s24a168u0

theorem row24a167n2 : Block 24 167 2 :=
  @merge 24 167 1 1 row24a167n1 row24a168n1

theorem s24a169u0 : After 24 169 0 23 :=
  after_end 169 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a169u0)

theorem row24a169n1 : Block 24 169 1 :=
  after_row 169 23 (by decide) s24a169u0

theorem s24a170u0 : After 24 170 0 23 :=
  after_end 170 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a170u0)

theorem row24a170n1 : Block 24 170 1 :=
  after_row 170 23 (by decide) s24a170u0

theorem row24a169n2 : Block 24 169 2 :=
  @merge 24 169 1 1 row24a169n1 row24a170n1

theorem row24a167n4 : Block 24 167 4 :=
  @merge 24 167 2 2 row24a167n2 row24a169n2

theorem row24a163n8 : Block 24 163 8 :=
  @merge 24 163 4 4 row24a163n4 row24a167n4

theorem s24a171u0 : After 24 171 0 23 :=
  after_end 171 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a171u0)

theorem row24a171n1 : Block 24 171 1 :=
  after_row 171 23 (by decide) s24a171u0

theorem s24a172u0 : After 24 172 0 23 :=
  after_end 172 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a172u0)

theorem row24a172n1 : Block 24 172 1 :=
  after_row 172 23 (by decide) s24a172u0

theorem row24a171n2 : Block 24 171 2 :=
  @merge 24 171 1 1 row24a171n1 row24a172n1

theorem s24a173u0 : After 24 173 0 23 :=
  after_end 173 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a173u0)

theorem row24a173n1 : Block 24 173 1 :=
  after_row 173 23 (by decide) s24a173u0

theorem s24a174u0 : After 24 174 0 23 :=
  after_end 174 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a174u0)

theorem row24a174n1 : Block 24 174 1 :=
  after_row 174 23 (by decide) s24a174u0

theorem row24a173n2 : Block 24 173 2 :=
  @merge 24 173 1 1 row24a173n1 row24a174n1

theorem row24a171n4 : Block 24 171 4 :=
  @merge 24 171 2 2 row24a171n2 row24a173n2

theorem s24a175u0 : After 24 175 0 23 :=
  after_end 175 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a175u0)

theorem row24a175n1 : Block 24 175 1 :=
  after_row 175 23 (by decide) s24a175u0

theorem s24a176u0 : After 24 176 0 23 :=
  after_end 176 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a176u0)

theorem row24a176n1 : Block 24 176 1 :=
  after_row 176 23 (by decide) s24a176u0

theorem row24a175n2 : Block 24 175 2 :=
  @merge 24 175 1 1 row24a175n1 row24a176n1

theorem s24a177u0 : After 24 177 0 23 :=
  after_end 177 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a177u0)

theorem row24a177n1 : Block 24 177 1 :=
  after_row 177 23 (by decide) s24a177u0

theorem s24a178u0 : After 24 178 0 23 :=
  after_end 178 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a178u0)

theorem row24a178n1 : Block 24 178 1 :=
  after_row 178 23 (by decide) s24a178u0

theorem s24a179u0 : After 24 179 0 23 :=
  after_end 179 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a179u0)

theorem row24a179n1 : Block 24 179 1 :=
  after_row 179 23 (by decide) s24a179u0

theorem row24a178n2 : Block 24 178 2 :=
  @merge 24 178 1 1 row24a178n1 row24a179n1

theorem row24a177n3 : Block 24 177 3 :=
  @merge 24 177 1 2 row24a177n1 row24a178n2

theorem row24a175n5 : Block 24 175 5 :=
  @merge 24 175 2 3 row24a175n2 row24a177n3

theorem row24a171n9 : Block 24 171 9 :=
  @merge 24 171 4 5 row24a171n4 row24a175n5

theorem row24a163n17 : Block 24 163 17 :=
  @merge 24 163 8 9 row24a163n8 row24a171n9

theorem row24a147n33 : Block 24 147 33 :=
  @merge 24 147 16 17 row24a147n16 row24a163n17

theorem row24a115n65 : Block 24 115 65 :=
  @merge 24 115 32 33 row24a115n32 row24a147n33

end PathPeriods.SearchBatch
