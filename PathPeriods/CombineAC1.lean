module

public import PathPeriods.LightProof
public import PathPeriods.DataM25A52N65
public import PathPeriods.DataM25A117N65
public import PathPeriods.DataM25A182N65
public import PathPeriods.DataM25A247N65
public import PathPeriods.DataM25A312N39
public import PathPeriods.DataM26A54N45
public import PathPeriods.DataM26A99N45
public import PathPeriods.DataM26A144N45
public import PathPeriods.DataM26A189N45
public import PathPeriods.DataM26A234N45
public import PathPeriods.DataM26A279N45
public import PathPeriods.DataM26A324N41
public import PathPeriods.DataM27A56N45
public import PathPeriods.DataM27A101N45
public import PathPeriods.DataM27A146N45
public import PathPeriods.DataM27A191N45
public import PathPeriods.DataM27A236N45
public import PathPeriods.DataM27A281N45
public import PathPeriods.DataM27A326N45
public import PathPeriods.DataM27A371N8

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s25a52u0 : After 25 52 0 24 :=
  after_end 52 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a52u0)

theorem row25a52n1 : Block 25 52 1 :=
  after_row 52 24 (by decide) s25a52u0

theorem s25a53u0 : After 25 53 0 24 :=
  after_end 53 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a53u0)

theorem row25a53n1 : Block 25 53 1 :=
  after_row 53 24 (by decide) s25a53u0

theorem row25a52n2 : Block 25 52 2 :=
  @merge 25 52 1 1 row25a52n1 row25a53n1

theorem s25a54u0 : After 25 54 0 24 :=
  after_end 54 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a54u0)

theorem row25a54n1 : Block 25 54 1 :=
  after_row 54 24 (by decide) s25a54u0

theorem s25a55u0 : After 25 55 0 24 :=
  after_end 55 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a55u0)

theorem row25a55n1 : Block 25 55 1 :=
  after_row 55 24 (by decide) s25a55u0

theorem row25a54n2 : Block 25 54 2 :=
  @merge 25 54 1 1 row25a54n1 row25a55n1

theorem row25a52n4 : Block 25 52 4 :=
  @merge 25 52 2 2 row25a52n2 row25a54n2

theorem s25a56u0 : After 25 56 0 24 :=
  after_end 56 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a56u0)

theorem row25a56n1 : Block 25 56 1 :=
  after_row 56 24 (by decide) s25a56u0

theorem s25a57u0 : After 25 57 0 24 :=
  after_end 57 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a57u0)

theorem row25a57n1 : Block 25 57 1 :=
  after_row 57 24 (by decide) s25a57u0

theorem row25a56n2 : Block 25 56 2 :=
  @merge 25 56 1 1 row25a56n1 row25a57n1

theorem s25a58u0 : After 25 58 0 24 :=
  after_end 58 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a58u0)

theorem row25a58n1 : Block 25 58 1 :=
  after_row 58 24 (by decide) s25a58u0

theorem s25a59u0 : After 25 59 0 24 :=
  after_end 59 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a59u0)

theorem row25a59n1 : Block 25 59 1 :=
  after_row 59 24 (by decide) s25a59u0

theorem row25a58n2 : Block 25 58 2 :=
  @merge 25 58 1 1 row25a58n1 row25a59n1

theorem row25a56n4 : Block 25 56 4 :=
  @merge 25 56 2 2 row25a56n2 row25a58n2

theorem row25a52n8 : Block 25 52 8 :=
  @merge 25 52 4 4 row25a52n4 row25a56n4

theorem s25a60u0 : After 25 60 0 24 :=
  after_end 60 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a60u0)

theorem row25a60n1 : Block 25 60 1 :=
  after_row 60 24 (by decide) s25a60u0

theorem s25a61u0 : After 25 61 0 24 :=
  after_end 61 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a61u0)

theorem row25a61n1 : Block 25 61 1 :=
  after_row 61 24 (by decide) s25a61u0

theorem row25a60n2 : Block 25 60 2 :=
  @merge 25 60 1 1 row25a60n1 row25a61n1

theorem s25a62u0 : After 25 62 0 24 :=
  after_end 62 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a62u0)

theorem row25a62n1 : Block 25 62 1 :=
  after_row 62 24 (by decide) s25a62u0

theorem s25a63u0 : After 25 63 0 24 :=
  after_end 63 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a63u0)

theorem row25a63n1 : Block 25 63 1 :=
  after_row 63 24 (by decide) s25a63u0

theorem row25a62n2 : Block 25 62 2 :=
  @merge 25 62 1 1 row25a62n1 row25a63n1

theorem row25a60n4 : Block 25 60 4 :=
  @merge 25 60 2 2 row25a60n2 row25a62n2

theorem s25a64u0 : After 25 64 0 24 :=
  after_end 64 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a64u0)

theorem row25a64n1 : Block 25 64 1 :=
  after_row 64 24 (by decide) s25a64u0

theorem s25a65u0 : After 25 65 0 24 :=
  after_end 65 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a65u0)

theorem row25a65n1 : Block 25 65 1 :=
  after_row 65 24 (by decide) s25a65u0

theorem row25a64n2 : Block 25 64 2 :=
  @merge 25 64 1 1 row25a64n1 row25a65n1

theorem s25a66u0 : After 25 66 0 24 :=
  after_end 66 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a66u0)

theorem row25a66n1 : Block 25 66 1 :=
  after_row 66 24 (by decide) s25a66u0

theorem s25a67u0 : After 25 67 0 24 :=
  after_end 67 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a67u0)

theorem row25a67n1 : Block 25 67 1 :=
  after_row 67 24 (by decide) s25a67u0

theorem row25a66n2 : Block 25 66 2 :=
  @merge 25 66 1 1 row25a66n1 row25a67n1

theorem row25a64n4 : Block 25 64 4 :=
  @merge 25 64 2 2 row25a64n2 row25a66n2

theorem row25a60n8 : Block 25 60 8 :=
  @merge 25 60 4 4 row25a60n4 row25a64n4

theorem row25a52n16 : Block 25 52 16 :=
  @merge 25 52 8 8 row25a52n8 row25a60n8

theorem s25a68u0 : After 25 68 0 24 :=
  after_end 68 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a68u0)

theorem row25a68n1 : Block 25 68 1 :=
  after_row 68 24 (by decide) s25a68u0

theorem s25a69u0 : After 25 69 0 24 :=
  after_end 69 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a69u0)

theorem row25a69n1 : Block 25 69 1 :=
  after_row 69 24 (by decide) s25a69u0

theorem row25a68n2 : Block 25 68 2 :=
  @merge 25 68 1 1 row25a68n1 row25a69n1

theorem s25a70u0 : After 25 70 0 24 :=
  after_end 70 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a70u0)

theorem row25a70n1 : Block 25 70 1 :=
  after_row 70 24 (by decide) s25a70u0

theorem s25a71u0 : After 25 71 0 24 :=
  after_end 71 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a71u0)

theorem row25a71n1 : Block 25 71 1 :=
  after_row 71 24 (by decide) s25a71u0

theorem row25a70n2 : Block 25 70 2 :=
  @merge 25 70 1 1 row25a70n1 row25a71n1

theorem row25a68n4 : Block 25 68 4 :=
  @merge 25 68 2 2 row25a68n2 row25a70n2

theorem s25a72u0 : After 25 72 0 24 :=
  after_end 72 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a72u0)

theorem row25a72n1 : Block 25 72 1 :=
  after_row 72 24 (by decide) s25a72u0

theorem s25a73u0 : After 25 73 0 24 :=
  after_end 73 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a73u0)

theorem row25a73n1 : Block 25 73 1 :=
  after_row 73 24 (by decide) s25a73u0

theorem row25a72n2 : Block 25 72 2 :=
  @merge 25 72 1 1 row25a72n1 row25a73n1

theorem s25a74u0 : After 25 74 0 24 :=
  after_end 74 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a74u0)

theorem row25a74n1 : Block 25 74 1 :=
  after_row 74 24 (by decide) s25a74u0

theorem s25a75u0 : After 25 75 0 24 :=
  after_end 75 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a75u0)

theorem row25a75n1 : Block 25 75 1 :=
  after_row 75 24 (by decide) s25a75u0

theorem row25a74n2 : Block 25 74 2 :=
  @merge 25 74 1 1 row25a74n1 row25a75n1

theorem row25a72n4 : Block 25 72 4 :=
  @merge 25 72 2 2 row25a72n2 row25a74n2

theorem row25a68n8 : Block 25 68 8 :=
  @merge 25 68 4 4 row25a68n4 row25a72n4

theorem s25a76u0 : After 25 76 0 24 :=
  after_end 76 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a76u0)

theorem row25a76n1 : Block 25 76 1 :=
  after_row 76 24 (by decide) s25a76u0

theorem s25a77u0 : After 25 77 0 24 :=
  after_end 77 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a77u0)

theorem row25a77n1 : Block 25 77 1 :=
  after_row 77 24 (by decide) s25a77u0

theorem row25a76n2 : Block 25 76 2 :=
  @merge 25 76 1 1 row25a76n1 row25a77n1

theorem s25a78u0 : After 25 78 0 24 :=
  after_end 78 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a78u0)

theorem row25a78n1 : Block 25 78 1 :=
  after_row 78 24 (by decide) s25a78u0

theorem s25a79u0 : After 25 79 0 24 :=
  after_end 79 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a79u0)

theorem row25a79n1 : Block 25 79 1 :=
  after_row 79 24 (by decide) s25a79u0

theorem row25a78n2 : Block 25 78 2 :=
  @merge 25 78 1 1 row25a78n1 row25a79n1

theorem row25a76n4 : Block 25 76 4 :=
  @merge 25 76 2 2 row25a76n2 row25a78n2

theorem s25a80u0 : After 25 80 0 24 :=
  after_end 80 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a80u0)

theorem row25a80n1 : Block 25 80 1 :=
  after_row 80 24 (by decide) s25a80u0

theorem s25a81u0 : After 25 81 0 24 :=
  after_end 81 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a81u0)

theorem row25a81n1 : Block 25 81 1 :=
  after_row 81 24 (by decide) s25a81u0

theorem row25a80n2 : Block 25 80 2 :=
  @merge 25 80 1 1 row25a80n1 row25a81n1

theorem s25a82u0 : After 25 82 0 24 :=
  after_end 82 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a82u0)

theorem row25a82n1 : Block 25 82 1 :=
  after_row 82 24 (by decide) s25a82u0

theorem s25a83u0 : After 25 83 0 24 :=
  after_end 83 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a83u0)

theorem row25a83n1 : Block 25 83 1 :=
  after_row 83 24 (by decide) s25a83u0

theorem row25a82n2 : Block 25 82 2 :=
  @merge 25 82 1 1 row25a82n1 row25a83n1

theorem row25a80n4 : Block 25 80 4 :=
  @merge 25 80 2 2 row25a80n2 row25a82n2

theorem row25a76n8 : Block 25 76 8 :=
  @merge 25 76 4 4 row25a76n4 row25a80n4

theorem row25a68n16 : Block 25 68 16 :=
  @merge 25 68 8 8 row25a68n8 row25a76n8

theorem row25a52n32 : Block 25 52 32 :=
  @merge 25 52 16 16 row25a52n16 row25a68n16

theorem s25a84u0 : After 25 84 0 24 :=
  after_end 84 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a84u0)

theorem row25a84n1 : Block 25 84 1 :=
  after_row 84 24 (by decide) s25a84u0

theorem s25a85u0 : After 25 85 0 24 :=
  after_end 85 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a85u0)

theorem row25a85n1 : Block 25 85 1 :=
  after_row 85 24 (by decide) s25a85u0

theorem row25a84n2 : Block 25 84 2 :=
  @merge 25 84 1 1 row25a84n1 row25a85n1

theorem s25a86u0 : After 25 86 0 24 :=
  after_end 86 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a86u0)

theorem row25a86n1 : Block 25 86 1 :=
  after_row 86 24 (by decide) s25a86u0

theorem s25a87u0 : After 25 87 0 24 :=
  after_end 87 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a87u0)

theorem row25a87n1 : Block 25 87 1 :=
  after_row 87 24 (by decide) s25a87u0

theorem row25a86n2 : Block 25 86 2 :=
  @merge 25 86 1 1 row25a86n1 row25a87n1

theorem row25a84n4 : Block 25 84 4 :=
  @merge 25 84 2 2 row25a84n2 row25a86n2

theorem s25a88u0 : After 25 88 0 24 :=
  after_end 88 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a88u0)

theorem row25a88n1 : Block 25 88 1 :=
  after_row 88 24 (by decide) s25a88u0

theorem s25a89u0 : After 25 89 0 24 :=
  after_end 89 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a89u0)

theorem row25a89n1 : Block 25 89 1 :=
  after_row 89 24 (by decide) s25a89u0

theorem row25a88n2 : Block 25 88 2 :=
  @merge 25 88 1 1 row25a88n1 row25a89n1

theorem s25a90u0 : After 25 90 0 24 :=
  after_end 90 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a90u0)

theorem row25a90n1 : Block 25 90 1 :=
  after_row 90 24 (by decide) s25a90u0

theorem s25a91u0 : After 25 91 0 24 :=
  after_end 91 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a91u0)

theorem row25a91n1 : Block 25 91 1 :=
  after_row 91 24 (by decide) s25a91u0

theorem row25a90n2 : Block 25 90 2 :=
  @merge 25 90 1 1 row25a90n1 row25a91n1

theorem row25a88n4 : Block 25 88 4 :=
  @merge 25 88 2 2 row25a88n2 row25a90n2

theorem row25a84n8 : Block 25 84 8 :=
  @merge 25 84 4 4 row25a84n4 row25a88n4

theorem s25a92u0 : After 25 92 0 24 :=
  after_end 92 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a92u0)

theorem row25a92n1 : Block 25 92 1 :=
  after_row 92 24 (by decide) s25a92u0

theorem s25a93u0 : After 25 93 0 24 :=
  after_end 93 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a93u0)

theorem row25a93n1 : Block 25 93 1 :=
  after_row 93 24 (by decide) s25a93u0

theorem row25a92n2 : Block 25 92 2 :=
  @merge 25 92 1 1 row25a92n1 row25a93n1

theorem s25a94u0 : After 25 94 0 24 :=
  after_end 94 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a94u0)

theorem row25a94n1 : Block 25 94 1 :=
  after_row 94 24 (by decide) s25a94u0

theorem s25a95u0 : After 25 95 0 24 :=
  after_end 95 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a95u0)

theorem row25a95n1 : Block 25 95 1 :=
  after_row 95 24 (by decide) s25a95u0

theorem row25a94n2 : Block 25 94 2 :=
  @merge 25 94 1 1 row25a94n1 row25a95n1

theorem row25a92n4 : Block 25 92 4 :=
  @merge 25 92 2 2 row25a92n2 row25a94n2

theorem s25a96u0 : After 25 96 0 24 :=
  after_end 96 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a96u0)

theorem row25a96n1 : Block 25 96 1 :=
  after_row 96 24 (by decide) s25a96u0

theorem s25a97u0 : After 25 97 0 24 :=
  after_end 97 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a97u0)

theorem row25a97n1 : Block 25 97 1 :=
  after_row 97 24 (by decide) s25a97u0

theorem row25a96n2 : Block 25 96 2 :=
  @merge 25 96 1 1 row25a96n1 row25a97n1

theorem s25a98u0 : After 25 98 0 24 :=
  after_end 98 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a98u0)

theorem row25a98n1 : Block 25 98 1 :=
  after_row 98 24 (by decide) s25a98u0

theorem s25a99u0 : After 25 99 0 24 :=
  after_end 99 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a99u0)

theorem row25a99n1 : Block 25 99 1 :=
  after_row 99 24 (by decide) s25a99u0

theorem row25a98n2 : Block 25 98 2 :=
  @merge 25 98 1 1 row25a98n1 row25a99n1

theorem row25a96n4 : Block 25 96 4 :=
  @merge 25 96 2 2 row25a96n2 row25a98n2

theorem row25a92n8 : Block 25 92 8 :=
  @merge 25 92 4 4 row25a92n4 row25a96n4

theorem row25a84n16 : Block 25 84 16 :=
  @merge 25 84 8 8 row25a84n8 row25a92n8

theorem s25a100u0 : After 25 100 0 24 :=
  after_end 100 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a100u0)

theorem row25a100n1 : Block 25 100 1 :=
  after_row 100 24 (by decide) s25a100u0

theorem s25a101u0 : After 25 101 0 24 :=
  after_end 101 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a101u0)

theorem row25a101n1 : Block 25 101 1 :=
  after_row 101 24 (by decide) s25a101u0

theorem row25a100n2 : Block 25 100 2 :=
  @merge 25 100 1 1 row25a100n1 row25a101n1

theorem s25a102u0 : After 25 102 0 24 :=
  after_end 102 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a102u0)

theorem row25a102n1 : Block 25 102 1 :=
  after_row 102 24 (by decide) s25a102u0

theorem s25a103u0 : After 25 103 0 24 :=
  after_end 103 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a103u0)

theorem row25a103n1 : Block 25 103 1 :=
  after_row 103 24 (by decide) s25a103u0

theorem row25a102n2 : Block 25 102 2 :=
  @merge 25 102 1 1 row25a102n1 row25a103n1

theorem row25a100n4 : Block 25 100 4 :=
  @merge 25 100 2 2 row25a100n2 row25a102n2

theorem s25a104u0 : After 25 104 0 24 :=
  after_end 104 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a104u0)

theorem row25a104n1 : Block 25 104 1 :=
  after_row 104 24 (by decide) s25a104u0

theorem s25a105u0 : After 25 105 0 24 :=
  after_end 105 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a105u0)

theorem row25a105n1 : Block 25 105 1 :=
  after_row 105 24 (by decide) s25a105u0

theorem row25a104n2 : Block 25 104 2 :=
  @merge 25 104 1 1 row25a104n1 row25a105n1

theorem s25a106u0 : After 25 106 0 24 :=
  after_end 106 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a106u0)

theorem row25a106n1 : Block 25 106 1 :=
  after_row 106 24 (by decide) s25a106u0

theorem s25a107u0 : After 25 107 0 24 :=
  after_end 107 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a107u0)

theorem row25a107n1 : Block 25 107 1 :=
  after_row 107 24 (by decide) s25a107u0

theorem row25a106n2 : Block 25 106 2 :=
  @merge 25 106 1 1 row25a106n1 row25a107n1

theorem row25a104n4 : Block 25 104 4 :=
  @merge 25 104 2 2 row25a104n2 row25a106n2

theorem row25a100n8 : Block 25 100 8 :=
  @merge 25 100 4 4 row25a100n4 row25a104n4

theorem s25a108u0 : After 25 108 0 24 :=
  after_end 108 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a108u0)

theorem row25a108n1 : Block 25 108 1 :=
  after_row 108 24 (by decide) s25a108u0

theorem s25a109u0 : After 25 109 0 24 :=
  after_end 109 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a109u0)

theorem row25a109n1 : Block 25 109 1 :=
  after_row 109 24 (by decide) s25a109u0

theorem row25a108n2 : Block 25 108 2 :=
  @merge 25 108 1 1 row25a108n1 row25a109n1

theorem s25a110u0 : After 25 110 0 24 :=
  after_end 110 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a110u0)

theorem row25a110n1 : Block 25 110 1 :=
  after_row 110 24 (by decide) s25a110u0

theorem s25a111u0 : After 25 111 0 24 :=
  after_end 111 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a111u0)

theorem row25a111n1 : Block 25 111 1 :=
  after_row 111 24 (by decide) s25a111u0

theorem row25a110n2 : Block 25 110 2 :=
  @merge 25 110 1 1 row25a110n1 row25a111n1

theorem row25a108n4 : Block 25 108 4 :=
  @merge 25 108 2 2 row25a108n2 row25a110n2

theorem s25a112u0 : After 25 112 0 24 :=
  after_end 112 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a112u0)

theorem row25a112n1 : Block 25 112 1 :=
  after_row 112 24 (by decide) s25a112u0

theorem s25a113u0 : After 25 113 0 24 :=
  after_end 113 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a113u0)

theorem row25a113n1 : Block 25 113 1 :=
  after_row 113 24 (by decide) s25a113u0

theorem row25a112n2 : Block 25 112 2 :=
  @merge 25 112 1 1 row25a112n1 row25a113n1

theorem s25a114u0 : After 25 114 0 24 :=
  after_end 114 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a114u0)

theorem row25a114n1 : Block 25 114 1 :=
  after_row 114 24 (by decide) s25a114u0

theorem s25a115u0 : After 25 115 0 24 :=
  after_end 115 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a115u0)

theorem row25a115n1 : Block 25 115 1 :=
  after_row 115 24 (by decide) s25a115u0

theorem s25a116u0 : After 25 116 0 24 :=
  after_end 116 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a116u0)

theorem row25a116n1 : Block 25 116 1 :=
  after_row 116 24 (by decide) s25a116u0

theorem row25a115n2 : Block 25 115 2 :=
  @merge 25 115 1 1 row25a115n1 row25a116n1

theorem row25a114n3 : Block 25 114 3 :=
  @merge 25 114 1 2 row25a114n1 row25a115n2

theorem row25a112n5 : Block 25 112 5 :=
  @merge 25 112 2 3 row25a112n2 row25a114n3

theorem row25a108n9 : Block 25 108 9 :=
  @merge 25 108 4 5 row25a108n4 row25a112n5

theorem row25a100n17 : Block 25 100 17 :=
  @merge 25 100 8 9 row25a100n8 row25a108n9

theorem row25a84n33 : Block 25 84 33 :=
  @merge 25 84 16 17 row25a84n16 row25a100n17

theorem row25a52n65 : Block 25 52 65 :=
  @merge 25 52 32 33 row25a52n32 row25a84n33

theorem s25a117u0 : After 25 117 0 24 :=
  after_end 117 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a117u0)

theorem row25a117n1 : Block 25 117 1 :=
  after_row 117 24 (by decide) s25a117u0

theorem s25a118u0 : After 25 118 0 24 :=
  after_end 118 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a118u0)

theorem row25a118n1 : Block 25 118 1 :=
  after_row 118 24 (by decide) s25a118u0

theorem row25a117n2 : Block 25 117 2 :=
  @merge 25 117 1 1 row25a117n1 row25a118n1

theorem s25a119u0 : After 25 119 0 24 :=
  after_end 119 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a119u0)

theorem row25a119n1 : Block 25 119 1 :=
  after_row 119 24 (by decide) s25a119u0

theorem s25a120u0 : After 25 120 0 24 :=
  after_end 120 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a120u0)

theorem row25a120n1 : Block 25 120 1 :=
  after_row 120 24 (by decide) s25a120u0

theorem row25a119n2 : Block 25 119 2 :=
  @merge 25 119 1 1 row25a119n1 row25a120n1

theorem row25a117n4 : Block 25 117 4 :=
  @merge 25 117 2 2 row25a117n2 row25a119n2

theorem s25a121u0 : After 25 121 0 24 :=
  after_end 121 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a121u0)

theorem row25a121n1 : Block 25 121 1 :=
  after_row 121 24 (by decide) s25a121u0

theorem s25a122u0 : After 25 122 0 24 :=
  after_end 122 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a122u0)

theorem row25a122n1 : Block 25 122 1 :=
  after_row 122 24 (by decide) s25a122u0

theorem row25a121n2 : Block 25 121 2 :=
  @merge 25 121 1 1 row25a121n1 row25a122n1

theorem s25a123u0 : After 25 123 0 24 :=
  after_end 123 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a123u0)

theorem row25a123n1 : Block 25 123 1 :=
  after_row 123 24 (by decide) s25a123u0

theorem s25a124u0 : After 25 124 0 24 :=
  after_end 124 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a124u0)

theorem row25a124n1 : Block 25 124 1 :=
  after_row 124 24 (by decide) s25a124u0

theorem row25a123n2 : Block 25 123 2 :=
  @merge 25 123 1 1 row25a123n1 row25a124n1

theorem row25a121n4 : Block 25 121 4 :=
  @merge 25 121 2 2 row25a121n2 row25a123n2

theorem row25a117n8 : Block 25 117 8 :=
  @merge 25 117 4 4 row25a117n4 row25a121n4

theorem s25a125u0 : After 25 125 0 24 :=
  after_end 125 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a125u0)

theorem row25a125n1 : Block 25 125 1 :=
  after_row 125 24 (by decide) s25a125u0

theorem s25a126u0 : After 25 126 0 24 :=
  after_end 126 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a126u0)

theorem row25a126n1 : Block 25 126 1 :=
  after_row 126 24 (by decide) s25a126u0

theorem row25a125n2 : Block 25 125 2 :=
  @merge 25 125 1 1 row25a125n1 row25a126n1

theorem s25a127u0 : After 25 127 0 24 :=
  after_end 127 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a127u0)

theorem row25a127n1 : Block 25 127 1 :=
  after_row 127 24 (by decide) s25a127u0

theorem s25a128u0 : After 25 128 0 24 :=
  after_end 128 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a128u0)

theorem row25a128n1 : Block 25 128 1 :=
  after_row 128 24 (by decide) s25a128u0

theorem row25a127n2 : Block 25 127 2 :=
  @merge 25 127 1 1 row25a127n1 row25a128n1

theorem row25a125n4 : Block 25 125 4 :=
  @merge 25 125 2 2 row25a125n2 row25a127n2

theorem s25a129u0 : After 25 129 0 24 :=
  after_end 129 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a129u0)

theorem row25a129n1 : Block 25 129 1 :=
  after_row 129 24 (by decide) s25a129u0

theorem s25a130u0 : After 25 130 0 24 :=
  after_end 130 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a130u0)

theorem row25a130n1 : Block 25 130 1 :=
  after_row 130 24 (by decide) s25a130u0

theorem row25a129n2 : Block 25 129 2 :=
  @merge 25 129 1 1 row25a129n1 row25a130n1

theorem s25a131u0 : After 25 131 0 24 :=
  after_end 131 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a131u0)

theorem row25a131n1 : Block 25 131 1 :=
  after_row 131 24 (by decide) s25a131u0

theorem s25a132u0 : After 25 132 0 24 :=
  after_end 132 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a132u0)

theorem row25a132n1 : Block 25 132 1 :=
  after_row 132 24 (by decide) s25a132u0

theorem row25a131n2 : Block 25 131 2 :=
  @merge 25 131 1 1 row25a131n1 row25a132n1

theorem row25a129n4 : Block 25 129 4 :=
  @merge 25 129 2 2 row25a129n2 row25a131n2

theorem row25a125n8 : Block 25 125 8 :=
  @merge 25 125 4 4 row25a125n4 row25a129n4

theorem row25a117n16 : Block 25 117 16 :=
  @merge 25 117 8 8 row25a117n8 row25a125n8

theorem s25a133u0 : After 25 133 0 24 :=
  after_end 133 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a133u0)

theorem row25a133n1 : Block 25 133 1 :=
  after_row 133 24 (by decide) s25a133u0

theorem s25a134u0 : After 25 134 0 24 :=
  after_end 134 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a134u0)

theorem row25a134n1 : Block 25 134 1 :=
  after_row 134 24 (by decide) s25a134u0

theorem row25a133n2 : Block 25 133 2 :=
  @merge 25 133 1 1 row25a133n1 row25a134n1

theorem s25a135u0 : After 25 135 0 24 :=
  after_end 135 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a135u0)

theorem row25a135n1 : Block 25 135 1 :=
  after_row 135 24 (by decide) s25a135u0

theorem s25a136u0 : After 25 136 0 24 :=
  after_end 136 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a136u0)

theorem row25a136n1 : Block 25 136 1 :=
  after_row 136 24 (by decide) s25a136u0

theorem row25a135n2 : Block 25 135 2 :=
  @merge 25 135 1 1 row25a135n1 row25a136n1

theorem row25a133n4 : Block 25 133 4 :=
  @merge 25 133 2 2 row25a133n2 row25a135n2

theorem s25a137u0 : After 25 137 0 24 :=
  after_end 137 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a137u0)

theorem row25a137n1 : Block 25 137 1 :=
  after_row 137 24 (by decide) s25a137u0

theorem s25a138u0 : After 25 138 0 24 :=
  after_end 138 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a138u0)

theorem row25a138n1 : Block 25 138 1 :=
  after_row 138 24 (by decide) s25a138u0

theorem row25a137n2 : Block 25 137 2 :=
  @merge 25 137 1 1 row25a137n1 row25a138n1

theorem s25a139u0 : After 25 139 0 24 :=
  after_end 139 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a139u0)

theorem row25a139n1 : Block 25 139 1 :=
  after_row 139 24 (by decide) s25a139u0

theorem s25a140u0 : After 25 140 0 24 :=
  after_end 140 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a140u0)

theorem row25a140n1 : Block 25 140 1 :=
  after_row 140 24 (by decide) s25a140u0

theorem row25a139n2 : Block 25 139 2 :=
  @merge 25 139 1 1 row25a139n1 row25a140n1

theorem row25a137n4 : Block 25 137 4 :=
  @merge 25 137 2 2 row25a137n2 row25a139n2

theorem row25a133n8 : Block 25 133 8 :=
  @merge 25 133 4 4 row25a133n4 row25a137n4

theorem s25a141u0 : After 25 141 0 24 :=
  after_end 141 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a141u0)

theorem row25a141n1 : Block 25 141 1 :=
  after_row 141 24 (by decide) s25a141u0

theorem s25a142u0 : After 25 142 0 24 :=
  after_end 142 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a142u0)

theorem row25a142n1 : Block 25 142 1 :=
  after_row 142 24 (by decide) s25a142u0

theorem row25a141n2 : Block 25 141 2 :=
  @merge 25 141 1 1 row25a141n1 row25a142n1

theorem s25a143u0 : After 25 143 0 24 :=
  after_end 143 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a143u0)

theorem row25a143n1 : Block 25 143 1 :=
  after_row 143 24 (by decide) s25a143u0

theorem s25a144u0 : After 25 144 0 24 :=
  after_end 144 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a144u0)

theorem row25a144n1 : Block 25 144 1 :=
  after_row 144 24 (by decide) s25a144u0

theorem row25a143n2 : Block 25 143 2 :=
  @merge 25 143 1 1 row25a143n1 row25a144n1

theorem row25a141n4 : Block 25 141 4 :=
  @merge 25 141 2 2 row25a141n2 row25a143n2

theorem s25a145u0 : After 25 145 0 24 :=
  after_end 145 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a145u0)

theorem row25a145n1 : Block 25 145 1 :=
  after_row 145 24 (by decide) s25a145u0

theorem s25a146u0 : After 25 146 0 24 :=
  after_end 146 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a146u0)

theorem row25a146n1 : Block 25 146 1 :=
  after_row 146 24 (by decide) s25a146u0

theorem row25a145n2 : Block 25 145 2 :=
  @merge 25 145 1 1 row25a145n1 row25a146n1

theorem s25a147u0 : After 25 147 0 24 :=
  after_end 147 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a147u0)

theorem row25a147n1 : Block 25 147 1 :=
  after_row 147 24 (by decide) s25a147u0

theorem s25a148u0 : After 25 148 0 24 :=
  after_end 148 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a148u0)

theorem row25a148n1 : Block 25 148 1 :=
  after_row 148 24 (by decide) s25a148u0

theorem row25a147n2 : Block 25 147 2 :=
  @merge 25 147 1 1 row25a147n1 row25a148n1

theorem row25a145n4 : Block 25 145 4 :=
  @merge 25 145 2 2 row25a145n2 row25a147n2

theorem row25a141n8 : Block 25 141 8 :=
  @merge 25 141 4 4 row25a141n4 row25a145n4

theorem row25a133n16 : Block 25 133 16 :=
  @merge 25 133 8 8 row25a133n8 row25a141n8

theorem row25a117n32 : Block 25 117 32 :=
  @merge 25 117 16 16 row25a117n16 row25a133n16

theorem s25a149u0 : After 25 149 0 24 :=
  after_end 149 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a149u0)

theorem row25a149n1 : Block 25 149 1 :=
  after_row 149 24 (by decide) s25a149u0

theorem s25a150u0 : After 25 150 0 24 :=
  after_end 150 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a150u0)

theorem row25a150n1 : Block 25 150 1 :=
  after_row 150 24 (by decide) s25a150u0

theorem row25a149n2 : Block 25 149 2 :=
  @merge 25 149 1 1 row25a149n1 row25a150n1

theorem s25a151u0 : After 25 151 0 24 :=
  after_end 151 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a151u0)

theorem row25a151n1 : Block 25 151 1 :=
  after_row 151 24 (by decide) s25a151u0

theorem s25a152u0 : After 25 152 0 24 :=
  after_end 152 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a152u0)

theorem row25a152n1 : Block 25 152 1 :=
  after_row 152 24 (by decide) s25a152u0

theorem row25a151n2 : Block 25 151 2 :=
  @merge 25 151 1 1 row25a151n1 row25a152n1

theorem row25a149n4 : Block 25 149 4 :=
  @merge 25 149 2 2 row25a149n2 row25a151n2

theorem s25a153u0 : After 25 153 0 24 :=
  after_end 153 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a153u0)

theorem row25a153n1 : Block 25 153 1 :=
  after_row 153 24 (by decide) s25a153u0

theorem s25a154u0 : After 25 154 0 24 :=
  after_end 154 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a154u0)

theorem row25a154n1 : Block 25 154 1 :=
  after_row 154 24 (by decide) s25a154u0

theorem row25a153n2 : Block 25 153 2 :=
  @merge 25 153 1 1 row25a153n1 row25a154n1

theorem s25a155u0 : After 25 155 0 24 :=
  after_end 155 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a155u0)

theorem row25a155n1 : Block 25 155 1 :=
  after_row 155 24 (by decide) s25a155u0

theorem s25a156u0 : After 25 156 0 24 :=
  after_end 156 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a156u0)

theorem row25a156n1 : Block 25 156 1 :=
  after_row 156 24 (by decide) s25a156u0

theorem row25a155n2 : Block 25 155 2 :=
  @merge 25 155 1 1 row25a155n1 row25a156n1

theorem row25a153n4 : Block 25 153 4 :=
  @merge 25 153 2 2 row25a153n2 row25a155n2

theorem row25a149n8 : Block 25 149 8 :=
  @merge 25 149 4 4 row25a149n4 row25a153n4

theorem s25a157u0 : After 25 157 0 24 :=
  after_end 157 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a157u0)

theorem row25a157n1 : Block 25 157 1 :=
  after_row 157 24 (by decide) s25a157u0

theorem s25a158u0 : After 25 158 0 24 :=
  after_end 158 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a158u0)

theorem row25a158n1 : Block 25 158 1 :=
  after_row 158 24 (by decide) s25a158u0

theorem row25a157n2 : Block 25 157 2 :=
  @merge 25 157 1 1 row25a157n1 row25a158n1

theorem s25a159u0 : After 25 159 0 24 :=
  after_end 159 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a159u0)

theorem row25a159n1 : Block 25 159 1 :=
  after_row 159 24 (by decide) s25a159u0

theorem s25a160u0 : After 25 160 0 24 :=
  after_end 160 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a160u0)

theorem row25a160n1 : Block 25 160 1 :=
  after_row 160 24 (by decide) s25a160u0

theorem row25a159n2 : Block 25 159 2 :=
  @merge 25 159 1 1 row25a159n1 row25a160n1

theorem row25a157n4 : Block 25 157 4 :=
  @merge 25 157 2 2 row25a157n2 row25a159n2

theorem s25a161u0 : After 25 161 0 24 :=
  after_end 161 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a161u0)

theorem row25a161n1 : Block 25 161 1 :=
  after_row 161 24 (by decide) s25a161u0

theorem s25a162u0 : After 25 162 0 24 :=
  after_end 162 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a162u0)

theorem row25a162n1 : Block 25 162 1 :=
  after_row 162 24 (by decide) s25a162u0

theorem row25a161n2 : Block 25 161 2 :=
  @merge 25 161 1 1 row25a161n1 row25a162n1

theorem s25a163u0 : After 25 163 0 24 :=
  after_end 163 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a163u0)

theorem row25a163n1 : Block 25 163 1 :=
  after_row 163 24 (by decide) s25a163u0

theorem s25a164u0 : After 25 164 0 24 :=
  after_end 164 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a164u0)

theorem row25a164n1 : Block 25 164 1 :=
  after_row 164 24 (by decide) s25a164u0

theorem row25a163n2 : Block 25 163 2 :=
  @merge 25 163 1 1 row25a163n1 row25a164n1

theorem row25a161n4 : Block 25 161 4 :=
  @merge 25 161 2 2 row25a161n2 row25a163n2

theorem row25a157n8 : Block 25 157 8 :=
  @merge 25 157 4 4 row25a157n4 row25a161n4

theorem row25a149n16 : Block 25 149 16 :=
  @merge 25 149 8 8 row25a149n8 row25a157n8

theorem s25a165u0 : After 25 165 0 24 :=
  after_end 165 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a165u0)

theorem row25a165n1 : Block 25 165 1 :=
  after_row 165 24 (by decide) s25a165u0

theorem s25a166u0 : After 25 166 0 24 :=
  after_end 166 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a166u0)

theorem row25a166n1 : Block 25 166 1 :=
  after_row 166 24 (by decide) s25a166u0

theorem row25a165n2 : Block 25 165 2 :=
  @merge 25 165 1 1 row25a165n1 row25a166n1

theorem s25a167u0 : After 25 167 0 24 :=
  after_end 167 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a167u0)

theorem row25a167n1 : Block 25 167 1 :=
  after_row 167 24 (by decide) s25a167u0

theorem s25a168u0 : After 25 168 0 24 :=
  after_end 168 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a168u0)

theorem row25a168n1 : Block 25 168 1 :=
  after_row 168 24 (by decide) s25a168u0

theorem row25a167n2 : Block 25 167 2 :=
  @merge 25 167 1 1 row25a167n1 row25a168n1

theorem row25a165n4 : Block 25 165 4 :=
  @merge 25 165 2 2 row25a165n2 row25a167n2

theorem s25a169u0 : After 25 169 0 24 :=
  after_end 169 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a169u0)

theorem row25a169n1 : Block 25 169 1 :=
  after_row 169 24 (by decide) s25a169u0

theorem s25a170u0 : After 25 170 0 24 :=
  after_end 170 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a170u0)

theorem row25a170n1 : Block 25 170 1 :=
  after_row 170 24 (by decide) s25a170u0

theorem row25a169n2 : Block 25 169 2 :=
  @merge 25 169 1 1 row25a169n1 row25a170n1

theorem s25a171u0 : After 25 171 0 24 :=
  after_end 171 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a171u0)

theorem row25a171n1 : Block 25 171 1 :=
  after_row 171 24 (by decide) s25a171u0

theorem s25a172u0 : After 25 172 0 24 :=
  after_end 172 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a172u0)

theorem row25a172n1 : Block 25 172 1 :=
  after_row 172 24 (by decide) s25a172u0

theorem row25a171n2 : Block 25 171 2 :=
  @merge 25 171 1 1 row25a171n1 row25a172n1

theorem row25a169n4 : Block 25 169 4 :=
  @merge 25 169 2 2 row25a169n2 row25a171n2

theorem row25a165n8 : Block 25 165 8 :=
  @merge 25 165 4 4 row25a165n4 row25a169n4

theorem s25a173u0 : After 25 173 0 24 :=
  after_end 173 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a173u0)

theorem row25a173n1 : Block 25 173 1 :=
  after_row 173 24 (by decide) s25a173u0

theorem s25a174u0 : After 25 174 0 24 :=
  after_end 174 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a174u0)

theorem row25a174n1 : Block 25 174 1 :=
  after_row 174 24 (by decide) s25a174u0

theorem row25a173n2 : Block 25 173 2 :=
  @merge 25 173 1 1 row25a173n1 row25a174n1

theorem s25a175u0 : After 25 175 0 24 :=
  after_end 175 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a175u0)

theorem row25a175n1 : Block 25 175 1 :=
  after_row 175 24 (by decide) s25a175u0

theorem s25a176u0 : After 25 176 0 24 :=
  after_end 176 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a176u0)

theorem row25a176n1 : Block 25 176 1 :=
  after_row 176 24 (by decide) s25a176u0

theorem row25a175n2 : Block 25 175 2 :=
  @merge 25 175 1 1 row25a175n1 row25a176n1

theorem row25a173n4 : Block 25 173 4 :=
  @merge 25 173 2 2 row25a173n2 row25a175n2

theorem s25a177u0 : After 25 177 0 24 :=
  after_end 177 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a177u0)

theorem row25a177n1 : Block 25 177 1 :=
  after_row 177 24 (by decide) s25a177u0

theorem s25a178u0 : After 25 178 0 24 :=
  after_end 178 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a178u0)

theorem row25a178n1 : Block 25 178 1 :=
  after_row 178 24 (by decide) s25a178u0

theorem row25a177n2 : Block 25 177 2 :=
  @merge 25 177 1 1 row25a177n1 row25a178n1

theorem s25a179u0 : After 25 179 0 24 :=
  after_end 179 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a179u0)

theorem row25a179n1 : Block 25 179 1 :=
  after_row 179 24 (by decide) s25a179u0

theorem s25a180u0 : After 25 180 0 24 :=
  after_end 180 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a180u0)

theorem row25a180n1 : Block 25 180 1 :=
  after_row 180 24 (by decide) s25a180u0

theorem s25a181u0 : After 25 181 0 24 :=
  after_end 181 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a181u0)

theorem row25a181n1 : Block 25 181 1 :=
  after_row 181 24 (by decide) s25a181u0

theorem row25a180n2 : Block 25 180 2 :=
  @merge 25 180 1 1 row25a180n1 row25a181n1

theorem row25a179n3 : Block 25 179 3 :=
  @merge 25 179 1 2 row25a179n1 row25a180n2

theorem row25a177n5 : Block 25 177 5 :=
  @merge 25 177 2 3 row25a177n2 row25a179n3

theorem row25a173n9 : Block 25 173 9 :=
  @merge 25 173 4 5 row25a173n4 row25a177n5

theorem row25a165n17 : Block 25 165 17 :=
  @merge 25 165 8 9 row25a165n8 row25a173n9

theorem row25a149n33 : Block 25 149 33 :=
  @merge 25 149 16 17 row25a149n16 row25a165n17

theorem row25a117n65 : Block 25 117 65 :=
  @merge 25 117 32 33 row25a117n32 row25a149n33

theorem s25a182u0 : After 25 182 0 24 :=
  after_end 182 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a182u0)

theorem row25a182n1 : Block 25 182 1 :=
  after_row 182 24 (by decide) s25a182u0

theorem s25a183u0 : After 25 183 0 24 :=
  after_end 183 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a183u0)

theorem row25a183n1 : Block 25 183 1 :=
  after_row 183 24 (by decide) s25a183u0

theorem row25a182n2 : Block 25 182 2 :=
  @merge 25 182 1 1 row25a182n1 row25a183n1

theorem s25a184u0 : After 25 184 0 24 :=
  after_end 184 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a184u0)

theorem row25a184n1 : Block 25 184 1 :=
  after_row 184 24 (by decide) s25a184u0

theorem s25a185u0 : After 25 185 0 24 :=
  after_end 185 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a185u0)

theorem row25a185n1 : Block 25 185 1 :=
  after_row 185 24 (by decide) s25a185u0

theorem row25a184n2 : Block 25 184 2 :=
  @merge 25 184 1 1 row25a184n1 row25a185n1

theorem row25a182n4 : Block 25 182 4 :=
  @merge 25 182 2 2 row25a182n2 row25a184n2

theorem s25a186u0 : After 25 186 0 24 :=
  after_end 186 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a186u0)

theorem row25a186n1 : Block 25 186 1 :=
  after_row 186 24 (by decide) s25a186u0

theorem s25a187u0 : After 25 187 0 24 :=
  after_end 187 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a187u0)

theorem row25a187n1 : Block 25 187 1 :=
  after_row 187 24 (by decide) s25a187u0

theorem row25a186n2 : Block 25 186 2 :=
  @merge 25 186 1 1 row25a186n1 row25a187n1

theorem s25a188u0 : After 25 188 0 24 :=
  after_end 188 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a188u0)

theorem row25a188n1 : Block 25 188 1 :=
  after_row 188 24 (by decide) s25a188u0

theorem s25a189u0 : After 25 189 0 24 :=
  after_end 189 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a189u0)

theorem row25a189n1 : Block 25 189 1 :=
  after_row 189 24 (by decide) s25a189u0

theorem row25a188n2 : Block 25 188 2 :=
  @merge 25 188 1 1 row25a188n1 row25a189n1

theorem row25a186n4 : Block 25 186 4 :=
  @merge 25 186 2 2 row25a186n2 row25a188n2

theorem row25a182n8 : Block 25 182 8 :=
  @merge 25 182 4 4 row25a182n4 row25a186n4

theorem s25a190u0 : After 25 190 0 24 :=
  after_end 190 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a190u0)

theorem row25a190n1 : Block 25 190 1 :=
  after_row 190 24 (by decide) s25a190u0

theorem s25a191u0 : After 25 191 0 24 :=
  after_end 191 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a191u0)

theorem row25a191n1 : Block 25 191 1 :=
  after_row 191 24 (by decide) s25a191u0

theorem row25a190n2 : Block 25 190 2 :=
  @merge 25 190 1 1 row25a190n1 row25a191n1

theorem s25a192u0 : After 25 192 0 24 :=
  after_end 192 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a192u0)

theorem row25a192n1 : Block 25 192 1 :=
  after_row 192 24 (by decide) s25a192u0

theorem s25a193u0 : After 25 193 0 24 :=
  after_end 193 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a193u0)

theorem row25a193n1 : Block 25 193 1 :=
  after_row 193 24 (by decide) s25a193u0

theorem row25a192n2 : Block 25 192 2 :=
  @merge 25 192 1 1 row25a192n1 row25a193n1

theorem row25a190n4 : Block 25 190 4 :=
  @merge 25 190 2 2 row25a190n2 row25a192n2

theorem s25a194u0 : After 25 194 0 24 :=
  after_end 194 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a194u0)

theorem row25a194n1 : Block 25 194 1 :=
  after_row 194 24 (by decide) s25a194u0

theorem s25a195u0 : After 25 195 0 24 :=
  after_end 195 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a195u0)

theorem row25a195n1 : Block 25 195 1 :=
  after_row 195 24 (by decide) s25a195u0

theorem row25a194n2 : Block 25 194 2 :=
  @merge 25 194 1 1 row25a194n1 row25a195n1

theorem s25a196u0 : After 25 196 0 24 :=
  after_end 196 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a196u0)

theorem row25a196n1 : Block 25 196 1 :=
  after_row 196 24 (by decide) s25a196u0

theorem s25a197u0 : After 25 197 0 24 :=
  after_end 197 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a197u0)

theorem row25a197n1 : Block 25 197 1 :=
  after_row 197 24 (by decide) s25a197u0

theorem row25a196n2 : Block 25 196 2 :=
  @merge 25 196 1 1 row25a196n1 row25a197n1

theorem row25a194n4 : Block 25 194 4 :=
  @merge 25 194 2 2 row25a194n2 row25a196n2

theorem row25a190n8 : Block 25 190 8 :=
  @merge 25 190 4 4 row25a190n4 row25a194n4

theorem row25a182n16 : Block 25 182 16 :=
  @merge 25 182 8 8 row25a182n8 row25a190n8

theorem s25a198u0 : After 25 198 0 24 :=
  after_end 198 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a198u0)

theorem row25a198n1 : Block 25 198 1 :=
  after_row 198 24 (by decide) s25a198u0

theorem s25a199u0 : After 25 199 0 24 :=
  after_end 199 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a199u0)

theorem row25a199n1 : Block 25 199 1 :=
  after_row 199 24 (by decide) s25a199u0

theorem row25a198n2 : Block 25 198 2 :=
  @merge 25 198 1 1 row25a198n1 row25a199n1

theorem s25a200u0 : After 25 200 0 24 :=
  after_end 200 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a200u0)

theorem row25a200n1 : Block 25 200 1 :=
  after_row 200 24 (by decide) s25a200u0

theorem s25a201u0 : After 25 201 0 24 :=
  after_end 201 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a201u0)

theorem row25a201n1 : Block 25 201 1 :=
  after_row 201 24 (by decide) s25a201u0

theorem row25a200n2 : Block 25 200 2 :=
  @merge 25 200 1 1 row25a200n1 row25a201n1

theorem row25a198n4 : Block 25 198 4 :=
  @merge 25 198 2 2 row25a198n2 row25a200n2

theorem s25a202u0 : After 25 202 0 24 :=
  after_end 202 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a202u0)

theorem row25a202n1 : Block 25 202 1 :=
  after_row 202 24 (by decide) s25a202u0

theorem s25a203u0 : After 25 203 0 24 :=
  after_end 203 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a203u0)

theorem row25a203n1 : Block 25 203 1 :=
  after_row 203 24 (by decide) s25a203u0

theorem row25a202n2 : Block 25 202 2 :=
  @merge 25 202 1 1 row25a202n1 row25a203n1

theorem s25a204u0 : After 25 204 0 24 :=
  after_end 204 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a204u0)

theorem row25a204n1 : Block 25 204 1 :=
  after_row 204 24 (by decide) s25a204u0

theorem s25a205u0 : After 25 205 0 24 :=
  after_end 205 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a205u0)

theorem row25a205n1 : Block 25 205 1 :=
  after_row 205 24 (by decide) s25a205u0

theorem row25a204n2 : Block 25 204 2 :=
  @merge 25 204 1 1 row25a204n1 row25a205n1

theorem row25a202n4 : Block 25 202 4 :=
  @merge 25 202 2 2 row25a202n2 row25a204n2

theorem row25a198n8 : Block 25 198 8 :=
  @merge 25 198 4 4 row25a198n4 row25a202n4

theorem s25a206u0 : After 25 206 0 24 :=
  after_end 206 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a206u0)

theorem row25a206n1 : Block 25 206 1 :=
  after_row 206 24 (by decide) s25a206u0

theorem s25a207u0 : After 25 207 0 24 :=
  after_end 207 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a207u0)

theorem row25a207n1 : Block 25 207 1 :=
  after_row 207 24 (by decide) s25a207u0

theorem row25a206n2 : Block 25 206 2 :=
  @merge 25 206 1 1 row25a206n1 row25a207n1

theorem s25a208u0 : After 25 208 0 24 :=
  after_end 208 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a208u0)

theorem row25a208n1 : Block 25 208 1 :=
  after_row 208 24 (by decide) s25a208u0

theorem s25a209u0 : After 25 209 0 24 :=
  after_end 209 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a209u0)

theorem row25a209n1 : Block 25 209 1 :=
  after_row 209 24 (by decide) s25a209u0

theorem row25a208n2 : Block 25 208 2 :=
  @merge 25 208 1 1 row25a208n1 row25a209n1

theorem row25a206n4 : Block 25 206 4 :=
  @merge 25 206 2 2 row25a206n2 row25a208n2

theorem s25a210u0 : After 25 210 0 24 :=
  after_end 210 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a210u0)

theorem row25a210n1 : Block 25 210 1 :=
  after_row 210 24 (by decide) s25a210u0

theorem s25a211u0 : After 25 211 0 24 :=
  after_end 211 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a211u0)

theorem row25a211n1 : Block 25 211 1 :=
  after_row 211 24 (by decide) s25a211u0

theorem row25a210n2 : Block 25 210 2 :=
  @merge 25 210 1 1 row25a210n1 row25a211n1

theorem s25a212u0 : After 25 212 0 24 :=
  after_end 212 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a212u0)

theorem row25a212n1 : Block 25 212 1 :=
  after_row 212 24 (by decide) s25a212u0

theorem s25a213u0 : After 25 213 0 24 :=
  after_end 213 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a213u0)

theorem row25a213n1 : Block 25 213 1 :=
  after_row 213 24 (by decide) s25a213u0

theorem row25a212n2 : Block 25 212 2 :=
  @merge 25 212 1 1 row25a212n1 row25a213n1

theorem row25a210n4 : Block 25 210 4 :=
  @merge 25 210 2 2 row25a210n2 row25a212n2

theorem row25a206n8 : Block 25 206 8 :=
  @merge 25 206 4 4 row25a206n4 row25a210n4

theorem row25a198n16 : Block 25 198 16 :=
  @merge 25 198 8 8 row25a198n8 row25a206n8

theorem row25a182n32 : Block 25 182 32 :=
  @merge 25 182 16 16 row25a182n16 row25a198n16

theorem s25a214u0 : After 25 214 0 24 :=
  after_end 214 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a214u0)

theorem row25a214n1 : Block 25 214 1 :=
  after_row 214 24 (by decide) s25a214u0

theorem s25a215u0 : After 25 215 0 24 :=
  after_end 215 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a215u0)

theorem row25a215n1 : Block 25 215 1 :=
  after_row 215 24 (by decide) s25a215u0

theorem row25a214n2 : Block 25 214 2 :=
  @merge 25 214 1 1 row25a214n1 row25a215n1

theorem s25a216u0 : After 25 216 0 24 :=
  after_end 216 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a216u0)

theorem row25a216n1 : Block 25 216 1 :=
  after_row 216 24 (by decide) s25a216u0

theorem s25a217u0 : After 25 217 0 24 :=
  after_end 217 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a217u0)

theorem row25a217n1 : Block 25 217 1 :=
  after_row 217 24 (by decide) s25a217u0

theorem row25a216n2 : Block 25 216 2 :=
  @merge 25 216 1 1 row25a216n1 row25a217n1

theorem row25a214n4 : Block 25 214 4 :=
  @merge 25 214 2 2 row25a214n2 row25a216n2

theorem s25a218u0 : After 25 218 0 24 :=
  after_end 218 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a218u0)

theorem row25a218n1 : Block 25 218 1 :=
  after_row 218 24 (by decide) s25a218u0

theorem s25a219u0 : After 25 219 0 24 :=
  after_end 219 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a219u0)

theorem row25a219n1 : Block 25 219 1 :=
  after_row 219 24 (by decide) s25a219u0

theorem row25a218n2 : Block 25 218 2 :=
  @merge 25 218 1 1 row25a218n1 row25a219n1

theorem s25a220u0 : After 25 220 0 24 :=
  after_end 220 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a220u0)

theorem row25a220n1 : Block 25 220 1 :=
  after_row 220 24 (by decide) s25a220u0

theorem s25a221u0 : After 25 221 0 24 :=
  after_end 221 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a221u0)

theorem row25a221n1 : Block 25 221 1 :=
  after_row 221 24 (by decide) s25a221u0

theorem row25a220n2 : Block 25 220 2 :=
  @merge 25 220 1 1 row25a220n1 row25a221n1

theorem row25a218n4 : Block 25 218 4 :=
  @merge 25 218 2 2 row25a218n2 row25a220n2

theorem row25a214n8 : Block 25 214 8 :=
  @merge 25 214 4 4 row25a214n4 row25a218n4

theorem s25a222u0 : After 25 222 0 24 :=
  after_end 222 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a222u0)

theorem row25a222n1 : Block 25 222 1 :=
  after_row 222 24 (by decide) s25a222u0

theorem s25a223u0 : After 25 223 0 24 :=
  after_end 223 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a223u0)

theorem row25a223n1 : Block 25 223 1 :=
  after_row 223 24 (by decide) s25a223u0

theorem row25a222n2 : Block 25 222 2 :=
  @merge 25 222 1 1 row25a222n1 row25a223n1

theorem s25a224u0 : After 25 224 0 24 :=
  after_end 224 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a224u0)

theorem row25a224n1 : Block 25 224 1 :=
  after_row 224 24 (by decide) s25a224u0

theorem s25a225u0 : After 25 225 0 24 :=
  after_end 225 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a225u0)

theorem row25a225n1 : Block 25 225 1 :=
  after_row 225 24 (by decide) s25a225u0

theorem row25a224n2 : Block 25 224 2 :=
  @merge 25 224 1 1 row25a224n1 row25a225n1

theorem row25a222n4 : Block 25 222 4 :=
  @merge 25 222 2 2 row25a222n2 row25a224n2

theorem s25a226u0 : After 25 226 0 24 :=
  after_end 226 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a226u0)

theorem row25a226n1 : Block 25 226 1 :=
  after_row 226 24 (by decide) s25a226u0

theorem s25a227u0 : After 25 227 0 24 :=
  after_end 227 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a227u0)

theorem row25a227n1 : Block 25 227 1 :=
  after_row 227 24 (by decide) s25a227u0

theorem row25a226n2 : Block 25 226 2 :=
  @merge 25 226 1 1 row25a226n1 row25a227n1

theorem s25a228u0 : After 25 228 0 24 :=
  after_end 228 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a228u0)

theorem row25a228n1 : Block 25 228 1 :=
  after_row 228 24 (by decide) s25a228u0

theorem s25a229u0 : After 25 229 0 24 :=
  after_end 229 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a229u0)

theorem row25a229n1 : Block 25 229 1 :=
  after_row 229 24 (by decide) s25a229u0

theorem row25a228n2 : Block 25 228 2 :=
  @merge 25 228 1 1 row25a228n1 row25a229n1

theorem row25a226n4 : Block 25 226 4 :=
  @merge 25 226 2 2 row25a226n2 row25a228n2

theorem row25a222n8 : Block 25 222 8 :=
  @merge 25 222 4 4 row25a222n4 row25a226n4

theorem row25a214n16 : Block 25 214 16 :=
  @merge 25 214 8 8 row25a214n8 row25a222n8

theorem s25a230u0 : After 25 230 0 24 :=
  after_end 230 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a230u0)

theorem row25a230n1 : Block 25 230 1 :=
  after_row 230 24 (by decide) s25a230u0

theorem s25a231u0 : After 25 231 0 24 :=
  after_end 231 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a231u0)

theorem row25a231n1 : Block 25 231 1 :=
  after_row 231 24 (by decide) s25a231u0

theorem row25a230n2 : Block 25 230 2 :=
  @merge 25 230 1 1 row25a230n1 row25a231n1

theorem s25a232u0 : After 25 232 0 24 :=
  after_end 232 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a232u0)

theorem row25a232n1 : Block 25 232 1 :=
  after_row 232 24 (by decide) s25a232u0

theorem s25a233u0 : After 25 233 0 24 :=
  after_end 233 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a233u0)

theorem row25a233n1 : Block 25 233 1 :=
  after_row 233 24 (by decide) s25a233u0

theorem row25a232n2 : Block 25 232 2 :=
  @merge 25 232 1 1 row25a232n1 row25a233n1

theorem row25a230n4 : Block 25 230 4 :=
  @merge 25 230 2 2 row25a230n2 row25a232n2

theorem s25a234u0 : After 25 234 0 24 :=
  after_end 234 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a234u0)

theorem row25a234n1 : Block 25 234 1 :=
  after_row 234 24 (by decide) s25a234u0

theorem s25a235u0 : After 25 235 0 24 :=
  after_end 235 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a235u0)

theorem row25a235n1 : Block 25 235 1 :=
  after_row 235 24 (by decide) s25a235u0

theorem row25a234n2 : Block 25 234 2 :=
  @merge 25 234 1 1 row25a234n1 row25a235n1

theorem s25a236u0 : After 25 236 0 24 :=
  after_end 236 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a236u0)

theorem row25a236n1 : Block 25 236 1 :=
  after_row 236 24 (by decide) s25a236u0

theorem s25a237u0 : After 25 237 0 24 :=
  after_end 237 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a237u0)

theorem row25a237n1 : Block 25 237 1 :=
  after_row 237 24 (by decide) s25a237u0

theorem row25a236n2 : Block 25 236 2 :=
  @merge 25 236 1 1 row25a236n1 row25a237n1

theorem row25a234n4 : Block 25 234 4 :=
  @merge 25 234 2 2 row25a234n2 row25a236n2

theorem row25a230n8 : Block 25 230 8 :=
  @merge 25 230 4 4 row25a230n4 row25a234n4

theorem s25a238u0 : After 25 238 0 24 :=
  after_end 238 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a238u0)

theorem row25a238n1 : Block 25 238 1 :=
  after_row 238 24 (by decide) s25a238u0

theorem s25a239u0 : After 25 239 0 24 :=
  after_end 239 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a239u0)

theorem row25a239n1 : Block 25 239 1 :=
  after_row 239 24 (by decide) s25a239u0

theorem row25a238n2 : Block 25 238 2 :=
  @merge 25 238 1 1 row25a238n1 row25a239n1

theorem s25a240u0 : After 25 240 0 24 :=
  after_end 240 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a240u0)

theorem row25a240n1 : Block 25 240 1 :=
  after_row 240 24 (by decide) s25a240u0

theorem s25a241u0 : After 25 241 0 24 :=
  after_end 241 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a241u0)

theorem row25a241n1 : Block 25 241 1 :=
  after_row 241 24 (by decide) s25a241u0

theorem row25a240n2 : Block 25 240 2 :=
  @merge 25 240 1 1 row25a240n1 row25a241n1

theorem row25a238n4 : Block 25 238 4 :=
  @merge 25 238 2 2 row25a238n2 row25a240n2

theorem s25a242u0 : After 25 242 0 24 :=
  after_end 242 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a242u0)

theorem row25a242n1 : Block 25 242 1 :=
  after_row 242 24 (by decide) s25a242u0

theorem s25a243u0 : After 25 243 0 24 :=
  after_end 243 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a243u0)

theorem row25a243n1 : Block 25 243 1 :=
  after_row 243 24 (by decide) s25a243u0

theorem row25a242n2 : Block 25 242 2 :=
  @merge 25 242 1 1 row25a242n1 row25a243n1

theorem s25a244u0 : After 25 244 0 24 :=
  after_end 244 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a244u0)

theorem row25a244n1 : Block 25 244 1 :=
  after_row 244 24 (by decide) s25a244u0

theorem s25a245u0 : After 25 245 0 24 :=
  after_end 245 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a245u0)

theorem row25a245n1 : Block 25 245 1 :=
  after_row 245 24 (by decide) s25a245u0

theorem s25a246u0 : After 25 246 0 24 :=
  after_end 246 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a246u0)

theorem row25a246n1 : Block 25 246 1 :=
  after_row 246 24 (by decide) s25a246u0

theorem row25a245n2 : Block 25 245 2 :=
  @merge 25 245 1 1 row25a245n1 row25a246n1

theorem row25a244n3 : Block 25 244 3 :=
  @merge 25 244 1 2 row25a244n1 row25a245n2

theorem row25a242n5 : Block 25 242 5 :=
  @merge 25 242 2 3 row25a242n2 row25a244n3

theorem row25a238n9 : Block 25 238 9 :=
  @merge 25 238 4 5 row25a238n4 row25a242n5

theorem row25a230n17 : Block 25 230 17 :=
  @merge 25 230 8 9 row25a230n8 row25a238n9

theorem row25a214n33 : Block 25 214 33 :=
  @merge 25 214 16 17 row25a214n16 row25a230n17

theorem row25a182n65 : Block 25 182 65 :=
  @merge 25 182 32 33 row25a182n32 row25a214n33

theorem s25a247u0 : After 25 247 0 24 :=
  after_end 247 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a247u0)

theorem row25a247n1 : Block 25 247 1 :=
  after_row 247 24 (by decide) s25a247u0

theorem s25a248u0 : After 25 248 0 24 :=
  after_end 248 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a248u0)

theorem row25a248n1 : Block 25 248 1 :=
  after_row 248 24 (by decide) s25a248u0

theorem row25a247n2 : Block 25 247 2 :=
  @merge 25 247 1 1 row25a247n1 row25a248n1

theorem s25a249u0 : After 25 249 0 24 :=
  after_end 249 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a249u0)

theorem row25a249n1 : Block 25 249 1 :=
  after_row 249 24 (by decide) s25a249u0

theorem s25a250u0 : After 25 250 0 24 :=
  after_end 250 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a250u0)

theorem row25a250n1 : Block 25 250 1 :=
  after_row 250 24 (by decide) s25a250u0

theorem row25a249n2 : Block 25 249 2 :=
  @merge 25 249 1 1 row25a249n1 row25a250n1

theorem row25a247n4 : Block 25 247 4 :=
  @merge 25 247 2 2 row25a247n2 row25a249n2

theorem s25a251u0 : After 25 251 0 24 :=
  after_end 251 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a251u0)

theorem row25a251n1 : Block 25 251 1 :=
  after_row 251 24 (by decide) s25a251u0

theorem s25a252u0 : After 25 252 0 24 :=
  after_end 252 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a252u0)

theorem row25a252n1 : Block 25 252 1 :=
  after_row 252 24 (by decide) s25a252u0

theorem row25a251n2 : Block 25 251 2 :=
  @merge 25 251 1 1 row25a251n1 row25a252n1

theorem s25a253u0 : After 25 253 0 24 :=
  after_end 253 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a253u0)

theorem row25a253n1 : Block 25 253 1 :=
  after_row 253 24 (by decide) s25a253u0

theorem s25a254u0 : After 25 254 0 24 :=
  after_end 254 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a254u0)

theorem row25a254n1 : Block 25 254 1 :=
  after_row 254 24 (by decide) s25a254u0

theorem row25a253n2 : Block 25 253 2 :=
  @merge 25 253 1 1 row25a253n1 row25a254n1

theorem row25a251n4 : Block 25 251 4 :=
  @merge 25 251 2 2 row25a251n2 row25a253n2

theorem row25a247n8 : Block 25 247 8 :=
  @merge 25 247 4 4 row25a247n4 row25a251n4

theorem s25a255u0 : After 25 255 0 24 :=
  after_end 255 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a255u0)

theorem row25a255n1 : Block 25 255 1 :=
  after_row 255 24 (by decide) s25a255u0

theorem s25a256u0 : After 25 256 0 24 :=
  after_end 256 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a256u0)

theorem row25a256n1 : Block 25 256 1 :=
  after_row 256 24 (by decide) s25a256u0

theorem row25a255n2 : Block 25 255 2 :=
  @merge 25 255 1 1 row25a255n1 row25a256n1

theorem s25a257u0 : After 25 257 0 24 :=
  after_end 257 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a257u0)

theorem row25a257n1 : Block 25 257 1 :=
  after_row 257 24 (by decide) s25a257u0

theorem s25a258u0 : After 25 258 0 24 :=
  after_end 258 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a258u0)

theorem row25a258n1 : Block 25 258 1 :=
  after_row 258 24 (by decide) s25a258u0

theorem row25a257n2 : Block 25 257 2 :=
  @merge 25 257 1 1 row25a257n1 row25a258n1

theorem row25a255n4 : Block 25 255 4 :=
  @merge 25 255 2 2 row25a255n2 row25a257n2

theorem s25a259u0 : After 25 259 0 24 :=
  after_end 259 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a259u0)

theorem row25a259n1 : Block 25 259 1 :=
  after_row 259 24 (by decide) s25a259u0

theorem s25a260u0 : After 25 260 0 24 :=
  after_end 260 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a260u0)

theorem row25a260n1 : Block 25 260 1 :=
  after_row 260 24 (by decide) s25a260u0

theorem row25a259n2 : Block 25 259 2 :=
  @merge 25 259 1 1 row25a259n1 row25a260n1

theorem s25a261u0 : After 25 261 0 24 :=
  after_end 261 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a261u0)

theorem row25a261n1 : Block 25 261 1 :=
  after_row 261 24 (by decide) s25a261u0

theorem s25a262u0 : After 25 262 0 24 :=
  after_end 262 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a262u0)

theorem row25a262n1 : Block 25 262 1 :=
  after_row 262 24 (by decide) s25a262u0

theorem row25a261n2 : Block 25 261 2 :=
  @merge 25 261 1 1 row25a261n1 row25a262n1

theorem row25a259n4 : Block 25 259 4 :=
  @merge 25 259 2 2 row25a259n2 row25a261n2

theorem row25a255n8 : Block 25 255 8 :=
  @merge 25 255 4 4 row25a255n4 row25a259n4

theorem row25a247n16 : Block 25 247 16 :=
  @merge 25 247 8 8 row25a247n8 row25a255n8

theorem s25a263u0 : After 25 263 0 24 :=
  after_end 263 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a263u0)

theorem row25a263n1 : Block 25 263 1 :=
  after_row 263 24 (by decide) s25a263u0

theorem s25a264u0 : After 25 264 0 24 :=
  after_end 264 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a264u0)

theorem row25a264n1 : Block 25 264 1 :=
  after_row 264 24 (by decide) s25a264u0

theorem row25a263n2 : Block 25 263 2 :=
  @merge 25 263 1 1 row25a263n1 row25a264n1

theorem s25a265u0 : After 25 265 0 24 :=
  after_end 265 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a265u0)

theorem row25a265n1 : Block 25 265 1 :=
  after_row 265 24 (by decide) s25a265u0

theorem s25a266u0 : After 25 266 0 24 :=
  after_end 266 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a266u0)

theorem row25a266n1 : Block 25 266 1 :=
  after_row 266 24 (by decide) s25a266u0

theorem row25a265n2 : Block 25 265 2 :=
  @merge 25 265 1 1 row25a265n1 row25a266n1

theorem row25a263n4 : Block 25 263 4 :=
  @merge 25 263 2 2 row25a263n2 row25a265n2

theorem s25a267u0 : After 25 267 0 24 :=
  after_end 267 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a267u0)

theorem row25a267n1 : Block 25 267 1 :=
  after_row 267 24 (by decide) s25a267u0

theorem s25a268u0 : After 25 268 0 24 :=
  after_end 268 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a268u0)

theorem row25a268n1 : Block 25 268 1 :=
  after_row 268 24 (by decide) s25a268u0

theorem row25a267n2 : Block 25 267 2 :=
  @merge 25 267 1 1 row25a267n1 row25a268n1

theorem s25a269u0 : After 25 269 0 24 :=
  after_end 269 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a269u0)

theorem row25a269n1 : Block 25 269 1 :=
  after_row 269 24 (by decide) s25a269u0

theorem s25a270u0 : After 25 270 0 24 :=
  after_end 270 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a270u0)

theorem row25a270n1 : Block 25 270 1 :=
  after_row 270 24 (by decide) s25a270u0

theorem row25a269n2 : Block 25 269 2 :=
  @merge 25 269 1 1 row25a269n1 row25a270n1

theorem row25a267n4 : Block 25 267 4 :=
  @merge 25 267 2 2 row25a267n2 row25a269n2

theorem row25a263n8 : Block 25 263 8 :=
  @merge 25 263 4 4 row25a263n4 row25a267n4

theorem s25a271u0 : After 25 271 0 24 :=
  after_end 271 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a271u0)

theorem row25a271n1 : Block 25 271 1 :=
  after_row 271 24 (by decide) s25a271u0

theorem s25a272u0 : After 25 272 0 24 :=
  after_end 272 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a272u0)

theorem row25a272n1 : Block 25 272 1 :=
  after_row 272 24 (by decide) s25a272u0

theorem row25a271n2 : Block 25 271 2 :=
  @merge 25 271 1 1 row25a271n1 row25a272n1

theorem s25a273u0 : After 25 273 0 24 :=
  after_end 273 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a273u0)

theorem row25a273n1 : Block 25 273 1 :=
  after_row 273 24 (by decide) s25a273u0

theorem s25a274u0 : After 25 274 0 24 :=
  after_end 274 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a274u0)

theorem row25a274n1 : Block 25 274 1 :=
  after_row 274 24 (by decide) s25a274u0

theorem row25a273n2 : Block 25 273 2 :=
  @merge 25 273 1 1 row25a273n1 row25a274n1

theorem row25a271n4 : Block 25 271 4 :=
  @merge 25 271 2 2 row25a271n2 row25a273n2

theorem s25a275u0 : After 25 275 0 24 :=
  after_end 275 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a275u0)

theorem row25a275n1 : Block 25 275 1 :=
  after_row 275 24 (by decide) s25a275u0

theorem s25a276u0 : After 25 276 0 24 :=
  after_end 276 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a276u0)

theorem row25a276n1 : Block 25 276 1 :=
  after_row 276 24 (by decide) s25a276u0

theorem row25a275n2 : Block 25 275 2 :=
  @merge 25 275 1 1 row25a275n1 row25a276n1

theorem s25a277u0 : After 25 277 0 24 :=
  after_end 277 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a277u0)

theorem row25a277n1 : Block 25 277 1 :=
  after_row 277 24 (by decide) s25a277u0

theorem s25a278u0 : After 25 278 0 24 :=
  after_end 278 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a278u0)

theorem row25a278n1 : Block 25 278 1 :=
  after_row 278 24 (by decide) s25a278u0

theorem row25a277n2 : Block 25 277 2 :=
  @merge 25 277 1 1 row25a277n1 row25a278n1

theorem row25a275n4 : Block 25 275 4 :=
  @merge 25 275 2 2 row25a275n2 row25a277n2

theorem row25a271n8 : Block 25 271 8 :=
  @merge 25 271 4 4 row25a271n4 row25a275n4

theorem row25a263n16 : Block 25 263 16 :=
  @merge 25 263 8 8 row25a263n8 row25a271n8

theorem row25a247n32 : Block 25 247 32 :=
  @merge 25 247 16 16 row25a247n16 row25a263n16

theorem s25a279u0 : After 25 279 0 24 :=
  after_end 279 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a279u0)

theorem row25a279n1 : Block 25 279 1 :=
  after_row 279 24 (by decide) s25a279u0

theorem s25a280u0 : After 25 280 0 24 :=
  after_end 280 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a280u0)

theorem row25a280n1 : Block 25 280 1 :=
  after_row 280 24 (by decide) s25a280u0

theorem row25a279n2 : Block 25 279 2 :=
  @merge 25 279 1 1 row25a279n1 row25a280n1

theorem s25a281u0 : After 25 281 0 24 :=
  after_end 281 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a281u0)

theorem row25a281n1 : Block 25 281 1 :=
  after_row 281 24 (by decide) s25a281u0

theorem s25a282u0 : After 25 282 0 24 :=
  after_end 282 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a282u0)

theorem row25a282n1 : Block 25 282 1 :=
  after_row 282 24 (by decide) s25a282u0

theorem row25a281n2 : Block 25 281 2 :=
  @merge 25 281 1 1 row25a281n1 row25a282n1

theorem row25a279n4 : Block 25 279 4 :=
  @merge 25 279 2 2 row25a279n2 row25a281n2

theorem s25a283u0 : After 25 283 0 24 :=
  after_end 283 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a283u0)

theorem row25a283n1 : Block 25 283 1 :=
  after_row 283 24 (by decide) s25a283u0

theorem s25a284u0 : After 25 284 0 24 :=
  after_end 284 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a284u0)

theorem row25a284n1 : Block 25 284 1 :=
  after_row 284 24 (by decide) s25a284u0

theorem row25a283n2 : Block 25 283 2 :=
  @merge 25 283 1 1 row25a283n1 row25a284n1

theorem s25a285u0 : After 25 285 0 24 :=
  after_end 285 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a285u0)

theorem row25a285n1 : Block 25 285 1 :=
  after_row 285 24 (by decide) s25a285u0

theorem s25a286u0 : After 25 286 0 24 :=
  after_end 286 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a286u0)

theorem row25a286n1 : Block 25 286 1 :=
  after_row 286 24 (by decide) s25a286u0

theorem row25a285n2 : Block 25 285 2 :=
  @merge 25 285 1 1 row25a285n1 row25a286n1

theorem row25a283n4 : Block 25 283 4 :=
  @merge 25 283 2 2 row25a283n2 row25a285n2

theorem row25a279n8 : Block 25 279 8 :=
  @merge 25 279 4 4 row25a279n4 row25a283n4

theorem s25a287u0 : After 25 287 0 24 :=
  after_end 287 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a287u0)

theorem row25a287n1 : Block 25 287 1 :=
  after_row 287 24 (by decide) s25a287u0

theorem s25a288u0 : After 25 288 0 24 :=
  after_end 288 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a288u0)

theorem row25a288n1 : Block 25 288 1 :=
  after_row 288 24 (by decide) s25a288u0

theorem row25a287n2 : Block 25 287 2 :=
  @merge 25 287 1 1 row25a287n1 row25a288n1

theorem s25a289u0 : After 25 289 0 24 :=
  after_end 289 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a289u0)

theorem row25a289n1 : Block 25 289 1 :=
  after_row 289 24 (by decide) s25a289u0

theorem s25a290u0 : After 25 290 0 24 :=
  after_end 290 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a290u0)

theorem row25a290n1 : Block 25 290 1 :=
  after_row 290 24 (by decide) s25a290u0

theorem row25a289n2 : Block 25 289 2 :=
  @merge 25 289 1 1 row25a289n1 row25a290n1

theorem row25a287n4 : Block 25 287 4 :=
  @merge 25 287 2 2 row25a287n2 row25a289n2

theorem s25a291u0 : After 25 291 0 24 :=
  after_end 291 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a291u0)

theorem row25a291n1 : Block 25 291 1 :=
  after_row 291 24 (by decide) s25a291u0

theorem s25a292u0 : After 25 292 0 24 :=
  after_end 292 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a292u0)

theorem row25a292n1 : Block 25 292 1 :=
  after_row 292 24 (by decide) s25a292u0

theorem row25a291n2 : Block 25 291 2 :=
  @merge 25 291 1 1 row25a291n1 row25a292n1

theorem s25a293u0 : After 25 293 0 24 :=
  after_end 293 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a293u0)

theorem row25a293n1 : Block 25 293 1 :=
  after_row 293 24 (by decide) s25a293u0

theorem s25a294u0 : After 25 294 0 24 :=
  after_end 294 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a294u0)

theorem row25a294n1 : Block 25 294 1 :=
  after_row 294 24 (by decide) s25a294u0

theorem row25a293n2 : Block 25 293 2 :=
  @merge 25 293 1 1 row25a293n1 row25a294n1

theorem row25a291n4 : Block 25 291 4 :=
  @merge 25 291 2 2 row25a291n2 row25a293n2

theorem row25a287n8 : Block 25 287 8 :=
  @merge 25 287 4 4 row25a287n4 row25a291n4

theorem row25a279n16 : Block 25 279 16 :=
  @merge 25 279 8 8 row25a279n8 row25a287n8

theorem s25a295u0 : After 25 295 0 24 :=
  after_end 295 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a295u0)

theorem row25a295n1 : Block 25 295 1 :=
  after_row 295 24 (by decide) s25a295u0

theorem s25a296u0 : After 25 296 0 24 :=
  after_end 296 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a296u0)

theorem row25a296n1 : Block 25 296 1 :=
  after_row 296 24 (by decide) s25a296u0

theorem row25a295n2 : Block 25 295 2 :=
  @merge 25 295 1 1 row25a295n1 row25a296n1

theorem s25a297u0 : After 25 297 0 24 :=
  after_end 297 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a297u0)

theorem row25a297n1 : Block 25 297 1 :=
  after_row 297 24 (by decide) s25a297u0

theorem s25a298u0 : After 25 298 0 24 :=
  after_end 298 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a298u0)

theorem row25a298n1 : Block 25 298 1 :=
  after_row 298 24 (by decide) s25a298u0

theorem row25a297n2 : Block 25 297 2 :=
  @merge 25 297 1 1 row25a297n1 row25a298n1

theorem row25a295n4 : Block 25 295 4 :=
  @merge 25 295 2 2 row25a295n2 row25a297n2

theorem s25a299u0 : After 25 299 0 24 :=
  after_end 299 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a299u0)

theorem row25a299n1 : Block 25 299 1 :=
  after_row 299 24 (by decide) s25a299u0

theorem s25a300u0 : After 25 300 0 24 :=
  after_end 300 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a300u0)

theorem row25a300n1 : Block 25 300 1 :=
  after_row 300 24 (by decide) s25a300u0

theorem row25a299n2 : Block 25 299 2 :=
  @merge 25 299 1 1 row25a299n1 row25a300n1

theorem s25a301u0 : After 25 301 0 24 :=
  after_end 301 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a301u0)

theorem row25a301n1 : Block 25 301 1 :=
  after_row 301 24 (by decide) s25a301u0

theorem s25a302u0 : After 25 302 0 24 :=
  after_end 302 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a302u0)

theorem row25a302n1 : Block 25 302 1 :=
  after_row 302 24 (by decide) s25a302u0

theorem row25a301n2 : Block 25 301 2 :=
  @merge 25 301 1 1 row25a301n1 row25a302n1

theorem row25a299n4 : Block 25 299 4 :=
  @merge 25 299 2 2 row25a299n2 row25a301n2

theorem row25a295n8 : Block 25 295 8 :=
  @merge 25 295 4 4 row25a295n4 row25a299n4

theorem s25a303u0 : After 25 303 0 24 :=
  after_end 303 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a303u0)

theorem row25a303n1 : Block 25 303 1 :=
  after_row 303 24 (by decide) s25a303u0

theorem s25a304u0 : After 25 304 0 24 :=
  after_end 304 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a304u0)

theorem row25a304n1 : Block 25 304 1 :=
  after_row 304 24 (by decide) s25a304u0

theorem row25a303n2 : Block 25 303 2 :=
  @merge 25 303 1 1 row25a303n1 row25a304n1

theorem s25a305u0 : After 25 305 0 24 :=
  after_end 305 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a305u0)

theorem row25a305n1 : Block 25 305 1 :=
  after_row 305 24 (by decide) s25a305u0

theorem s25a306u0 : After 25 306 0 24 :=
  after_end 306 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a306u0)

theorem row25a306n1 : Block 25 306 1 :=
  after_row 306 24 (by decide) s25a306u0

theorem row25a305n2 : Block 25 305 2 :=
  @merge 25 305 1 1 row25a305n1 row25a306n1

theorem row25a303n4 : Block 25 303 4 :=
  @merge 25 303 2 2 row25a303n2 row25a305n2

theorem s25a307u0 : After 25 307 0 24 :=
  after_end 307 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a307u0)

theorem row25a307n1 : Block 25 307 1 :=
  after_row 307 24 (by decide) s25a307u0

theorem s25a308u0 : After 25 308 0 24 :=
  after_end 308 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a308u0)

theorem row25a308n1 : Block 25 308 1 :=
  after_row 308 24 (by decide) s25a308u0

theorem row25a307n2 : Block 25 307 2 :=
  @merge 25 307 1 1 row25a307n1 row25a308n1

theorem s25a309u0 : After 25 309 0 24 :=
  after_end 309 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a309u0)

theorem row25a309n1 : Block 25 309 1 :=
  after_row 309 24 (by decide) s25a309u0

theorem s25a310u0 : After 25 310 0 24 :=
  after_end 310 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a310u0)

theorem row25a310n1 : Block 25 310 1 :=
  after_row 310 24 (by decide) s25a310u0

theorem s25a311u0 : After 25 311 0 24 :=
  after_end 311 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a311u0)

theorem row25a311n1 : Block 25 311 1 :=
  after_row 311 24 (by decide) s25a311u0

theorem row25a310n2 : Block 25 310 2 :=
  @merge 25 310 1 1 row25a310n1 row25a311n1

theorem row25a309n3 : Block 25 309 3 :=
  @merge 25 309 1 2 row25a309n1 row25a310n2

theorem row25a307n5 : Block 25 307 5 :=
  @merge 25 307 2 3 row25a307n2 row25a309n3

theorem row25a303n9 : Block 25 303 9 :=
  @merge 25 303 4 5 row25a303n4 row25a307n5

theorem row25a295n17 : Block 25 295 17 :=
  @merge 25 295 8 9 row25a295n8 row25a303n9

theorem row25a279n33 : Block 25 279 33 :=
  @merge 25 279 16 17 row25a279n16 row25a295n17

theorem row25a247n65 : Block 25 247 65 :=
  @merge 25 247 32 33 row25a247n32 row25a279n33

theorem s25a312u0 : After 25 312 0 24 :=
  after_end 312 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a312u0)

theorem row25a312n1 : Block 25 312 1 :=
  after_row 312 24 (by decide) s25a312u0

theorem s25a313u0 : After 25 313 0 24 :=
  after_end 313 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a313u0)

theorem row25a313n1 : Block 25 313 1 :=
  after_row 313 24 (by decide) s25a313u0

theorem row25a312n2 : Block 25 312 2 :=
  @merge 25 312 1 1 row25a312n1 row25a313n1

theorem s25a314u0 : After 25 314 0 24 :=
  after_end 314 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a314u0)

theorem row25a314n1 : Block 25 314 1 :=
  after_row 314 24 (by decide) s25a314u0

theorem s25a315u0 : After 25 315 0 24 :=
  after_end 315 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a315u0)

theorem row25a315n1 : Block 25 315 1 :=
  after_row 315 24 (by decide) s25a315u0

theorem row25a314n2 : Block 25 314 2 :=
  @merge 25 314 1 1 row25a314n1 row25a315n1

theorem row25a312n4 : Block 25 312 4 :=
  @merge 25 312 2 2 row25a312n2 row25a314n2

theorem s25a316u0 : After 25 316 0 24 :=
  after_end 316 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a316u0)

theorem row25a316n1 : Block 25 316 1 :=
  after_row 316 24 (by decide) s25a316u0

theorem s25a317u0 : After 25 317 0 24 :=
  after_end 317 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a317u0)

theorem row25a317n1 : Block 25 317 1 :=
  after_row 317 24 (by decide) s25a317u0

theorem row25a316n2 : Block 25 316 2 :=
  @merge 25 316 1 1 row25a316n1 row25a317n1

theorem s25a318u0 : After 25 318 0 24 :=
  after_end 318 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a318u0)

theorem row25a318n1 : Block 25 318 1 :=
  after_row 318 24 (by decide) s25a318u0

theorem s25a319u0 : After 25 319 0 24 :=
  after_end 319 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a319u0)

theorem row25a319n1 : Block 25 319 1 :=
  after_row 319 24 (by decide) s25a319u0

theorem s25a320u0 : After 25 320 0 24 :=
  after_end 320 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a320u0)

theorem row25a320n1 : Block 25 320 1 :=
  after_row 320 24 (by decide) s25a320u0

theorem row25a319n2 : Block 25 319 2 :=
  @merge 25 319 1 1 row25a319n1 row25a320n1

theorem row25a318n3 : Block 25 318 3 :=
  @merge 25 318 1 2 row25a318n1 row25a319n2

theorem row25a316n5 : Block 25 316 5 :=
  @merge 25 316 2 3 row25a316n2 row25a318n3

theorem row25a312n9 : Block 25 312 9 :=
  @merge 25 312 4 5 row25a312n4 row25a316n5

theorem s25a321u0 : After 25 321 0 24 :=
  after_end 321 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a321u0)

theorem row25a321n1 : Block 25 321 1 :=
  after_row 321 24 (by decide) s25a321u0

theorem s25a322u0 : After 25 322 0 24 :=
  after_end 322 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a322u0)

theorem row25a322n1 : Block 25 322 1 :=
  after_row 322 24 (by decide) s25a322u0

theorem row25a321n2 : Block 25 321 2 :=
  @merge 25 321 1 1 row25a321n1 row25a322n1

theorem s25a323u0 : After 25 323 0 24 :=
  after_end 323 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a323u0)

theorem row25a323n1 : Block 25 323 1 :=
  after_row 323 24 (by decide) s25a323u0

theorem s25a324u0 : After 25 324 0 24 :=
  after_end 324 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a324u0)

theorem row25a324n1 : Block 25 324 1 :=
  after_row 324 24 (by decide) s25a324u0

theorem s25a325u0 : After 25 325 0 24 :=
  after_end 325 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a325u0)

theorem row25a325n1 : Block 25 325 1 :=
  after_row 325 24 (by decide) s25a325u0

theorem row25a324n2 : Block 25 324 2 :=
  @merge 25 324 1 1 row25a324n1 row25a325n1

theorem row25a323n3 : Block 25 323 3 :=
  @merge 25 323 1 2 row25a323n1 row25a324n2

theorem row25a321n5 : Block 25 321 5 :=
  @merge 25 321 2 3 row25a321n2 row25a323n3

theorem s25a326u0 : After 25 326 0 24 :=
  after_end 326 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a326u0)

theorem row25a326n1 : Block 25 326 1 :=
  after_row 326 24 (by decide) s25a326u0

theorem s25a327u0 : After 25 327 0 24 :=
  after_end 327 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a327u0)

theorem row25a327n1 : Block 25 327 1 :=
  after_row 327 24 (by decide) s25a327u0

theorem row25a326n2 : Block 25 326 2 :=
  @merge 25 326 1 1 row25a326n1 row25a327n1

theorem s25a328u0 : After 25 328 0 24 :=
  after_end 328 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a328u0)

theorem row25a328n1 : Block 25 328 1 :=
  after_row 328 24 (by decide) s25a328u0

theorem s25a329u0 : After 25 329 0 24 :=
  after_end 329 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a329u0)

theorem row25a329n1 : Block 25 329 1 :=
  after_row 329 24 (by decide) s25a329u0

theorem s25a330u0 : After 25 330 0 24 :=
  after_end 330 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a330u0)

theorem row25a330n1 : Block 25 330 1 :=
  after_row 330 24 (by decide) s25a330u0

theorem row25a329n2 : Block 25 329 2 :=
  @merge 25 329 1 1 row25a329n1 row25a330n1

theorem row25a328n3 : Block 25 328 3 :=
  @merge 25 328 1 2 row25a328n1 row25a329n2

theorem row25a326n5 : Block 25 326 5 :=
  @merge 25 326 2 3 row25a326n2 row25a328n3

theorem row25a321n10 : Block 25 321 10 :=
  @merge 25 321 5 5 row25a321n5 row25a326n5

theorem row25a312n19 : Block 25 312 19 :=
  @merge 25 312 9 10 row25a312n9 row25a321n10

theorem s25a331u0 : After 25 331 0 24 :=
  after_end 331 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a331u0)

theorem row25a331n1 : Block 25 331 1 :=
  after_row 331 24 (by decide) s25a331u0

theorem s25a332u0 : After 25 332 0 24 :=
  after_end 332 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a332u0)

theorem row25a332n1 : Block 25 332 1 :=
  after_row 332 24 (by decide) s25a332u0

theorem row25a331n2 : Block 25 331 2 :=
  @merge 25 331 1 1 row25a331n1 row25a332n1

theorem s25a333u0 : After 25 333 0 24 :=
  after_end 333 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a333u0)

theorem row25a333n1 : Block 25 333 1 :=
  after_row 333 24 (by decide) s25a333u0

theorem s25a334u0 : After 25 334 0 24 :=
  after_end 334 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a334u0)

theorem row25a334n1 : Block 25 334 1 :=
  after_row 334 24 (by decide) s25a334u0

theorem s25a335u0 : After 25 335 0 24 :=
  after_end 335 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a335u0)

theorem row25a335n1 : Block 25 335 1 :=
  after_row 335 24 (by decide) s25a335u0

theorem row25a334n2 : Block 25 334 2 :=
  @merge 25 334 1 1 row25a334n1 row25a335n1

theorem row25a333n3 : Block 25 333 3 :=
  @merge 25 333 1 2 row25a333n1 row25a334n2

theorem row25a331n5 : Block 25 331 5 :=
  @merge 25 331 2 3 row25a331n2 row25a333n3

theorem s25a336u0 : After 25 336 0 24 :=
  after_end 336 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a336u0)

theorem row25a336n1 : Block 25 336 1 :=
  after_row 336 24 (by decide) s25a336u0

theorem s25a337u0 : After 25 337 0 24 :=
  after_end 337 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a337u0)

theorem row25a337n1 : Block 25 337 1 :=
  after_row 337 24 (by decide) s25a337u0

theorem row25a336n2 : Block 25 336 2 :=
  @merge 25 336 1 1 row25a336n1 row25a337n1

theorem s25a338u0 : After 25 338 0 24 :=
  after_end 338 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a338u0)

theorem row25a338n1 : Block 25 338 1 :=
  after_row 338 24 (by decide) s25a338u0

theorem s25a339u0 : After 25 339 0 24 :=
  after_end 339 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a339u0)

theorem row25a339n1 : Block 25 339 1 :=
  after_row 339 24 (by decide) s25a339u0

theorem s25a340u0 : After 25 340 0 24 :=
  after_end 340 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a340u0)

theorem row25a340n1 : Block 25 340 1 :=
  after_row 340 24 (by decide) s25a340u0

theorem row25a339n2 : Block 25 339 2 :=
  @merge 25 339 1 1 row25a339n1 row25a340n1

theorem row25a338n3 : Block 25 338 3 :=
  @merge 25 338 1 2 row25a338n1 row25a339n2

theorem row25a336n5 : Block 25 336 5 :=
  @merge 25 336 2 3 row25a336n2 row25a338n3

theorem row25a331n10 : Block 25 331 10 :=
  @merge 25 331 5 5 row25a331n5 row25a336n5

theorem s25a341u0 : After 25 341 0 24 :=
  after_end 341 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a341u0)

theorem row25a341n1 : Block 25 341 1 :=
  after_row 341 24 (by decide) s25a341u0

theorem s25a342u0 : After 25 342 0 24 :=
  after_end 342 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a342u0)

theorem row25a342n1 : Block 25 342 1 :=
  after_row 342 24 (by decide) s25a342u0

theorem row25a341n2 : Block 25 341 2 :=
  @merge 25 341 1 1 row25a341n1 row25a342n1

theorem s25a343u0 : After 25 343 0 24 :=
  after_end 343 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a343u0)

theorem row25a343n1 : Block 25 343 1 :=
  after_row 343 24 (by decide) s25a343u0

theorem s25a344u0 : After 25 344 0 24 :=
  after_end 344 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a344u0)

theorem row25a344n1 : Block 25 344 1 :=
  after_row 344 24 (by decide) s25a344u0

theorem s25a345u0 : After 25 345 0 24 :=
  after_end 345 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a345u0)

theorem row25a345n1 : Block 25 345 1 :=
  after_row 345 24 (by decide) s25a345u0

theorem row25a344n2 : Block 25 344 2 :=
  @merge 25 344 1 1 row25a344n1 row25a345n1

theorem row25a343n3 : Block 25 343 3 :=
  @merge 25 343 1 2 row25a343n1 row25a344n2

theorem row25a341n5 : Block 25 341 5 :=
  @merge 25 341 2 3 row25a341n2 row25a343n3

theorem s25a346u0 : After 25 346 0 24 :=
  after_end 346 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a346u0)

theorem row25a346n1 : Block 25 346 1 :=
  after_row 346 24 (by decide) s25a346u0

theorem s25a347u0 : After 25 347 0 24 :=
  after_end 347 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a347u0)

theorem row25a347n1 : Block 25 347 1 :=
  after_row 347 24 (by decide) s25a347u0

theorem row25a346n2 : Block 25 346 2 :=
  @merge 25 346 1 1 row25a346n1 row25a347n1

theorem s25a348u0 : After 25 348 0 24 :=
  after_end 348 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a348u0)

theorem row25a348n1 : Block 25 348 1 :=
  after_row 348 24 (by decide) s25a348u0

theorem s25a349u0 : After 25 349 0 24 :=
  after_end 349 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a349u0)

theorem row25a349n1 : Block 25 349 1 :=
  after_row 349 24 (by decide) s25a349u0

theorem s25a350u0 : After 25 350 0 24 :=
  after_end 350 0 24 (by decide) (by decide) (Light.liftFew Light.cs25a350u0)

theorem row25a350n1 : Block 25 350 1 :=
  after_row 350 24 (by decide) s25a350u0

theorem row25a349n2 : Block 25 349 2 :=
  @merge 25 349 1 1 row25a349n1 row25a350n1

theorem row25a348n3 : Block 25 348 3 :=
  @merge 25 348 1 2 row25a348n1 row25a349n2

theorem row25a346n5 : Block 25 346 5 :=
  @merge 25 346 2 3 row25a346n2 row25a348n3

theorem row25a341n10 : Block 25 341 10 :=
  @merge 25 341 5 5 row25a341n5 row25a346n5

theorem row25a331n20 : Block 25 331 20 :=
  @merge 25 331 10 10 row25a331n10 row25a341n10

theorem row25a312n39 : Block 25 312 39 :=
  @merge 25 312 19 20 row25a312n19 row25a331n20

theorem row25a52n130 : Block 25 52 130 :=
  @merge 25 52 65 65 row25a52n65 row25a117n65

theorem row25a247n104 : Block 25 247 104 :=
  @merge 25 247 65 39 row25a247n65 row25a312n39

theorem row25a182n169 : Block 25 182 169 :=
  @merge 25 182 65 104 row25a182n65 row25a247n104

theorem row25a52n299 : Block 25 52 299 :=
  @merge 25 52 130 169 row25a52n130 row25a182n169

theorem s26a54u0 : After 26 54 0 25 :=
  after_end 54 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a54u0)

theorem row26a54n1 : Block 26 54 1 :=
  after_row 54 25 (by decide) s26a54u0

theorem s26a55u0 : After 26 55 0 25 :=
  after_end 55 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a55u0)

theorem row26a55n1 : Block 26 55 1 :=
  after_row 55 25 (by decide) s26a55u0

theorem row26a54n2 : Block 26 54 2 :=
  @merge 26 54 1 1 row26a54n1 row26a55n1

theorem s26a56u0 : After 26 56 0 25 :=
  after_end 56 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a56u0)

theorem row26a56n1 : Block 26 56 1 :=
  after_row 56 25 (by decide) s26a56u0

theorem s26a57u0 : After 26 57 0 25 :=
  after_end 57 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a57u0)

theorem row26a57n1 : Block 26 57 1 :=
  after_row 57 25 (by decide) s26a57u0

theorem s26a58u0 : After 26 58 0 25 :=
  after_end 58 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a58u0)

theorem row26a58n1 : Block 26 58 1 :=
  after_row 58 25 (by decide) s26a58u0

theorem row26a57n2 : Block 26 57 2 :=
  @merge 26 57 1 1 row26a57n1 row26a58n1

theorem row26a56n3 : Block 26 56 3 :=
  @merge 26 56 1 2 row26a56n1 row26a57n2

theorem row26a54n5 : Block 26 54 5 :=
  @merge 26 54 2 3 row26a54n2 row26a56n3

theorem s26a59u0 : After 26 59 0 25 :=
  after_end 59 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a59u0)

theorem row26a59n1 : Block 26 59 1 :=
  after_row 59 25 (by decide) s26a59u0

theorem s26a60u0 : After 26 60 0 25 :=
  after_end 60 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a60u0)

theorem row26a60n1 : Block 26 60 1 :=
  after_row 60 25 (by decide) s26a60u0

theorem s26a61u0 : After 26 61 0 25 :=
  after_end 61 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a61u0)

theorem row26a61n1 : Block 26 61 1 :=
  after_row 61 25 (by decide) s26a61u0

theorem row26a60n2 : Block 26 60 2 :=
  @merge 26 60 1 1 row26a60n1 row26a61n1

theorem row26a59n3 : Block 26 59 3 :=
  @merge 26 59 1 2 row26a59n1 row26a60n2

theorem s26a62u0 : After 26 62 0 25 :=
  after_end 62 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a62u0)

theorem row26a62n1 : Block 26 62 1 :=
  after_row 62 25 (by decide) s26a62u0

theorem s26a63u0 : After 26 63 0 25 :=
  after_end 63 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a63u0)

theorem row26a63n1 : Block 26 63 1 :=
  after_row 63 25 (by decide) s26a63u0

theorem s26a64u0 : After 26 64 0 25 :=
  after_end 64 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a64u0)

theorem row26a64n1 : Block 26 64 1 :=
  after_row 64 25 (by decide) s26a64u0

theorem row26a63n2 : Block 26 63 2 :=
  @merge 26 63 1 1 row26a63n1 row26a64n1

theorem row26a62n3 : Block 26 62 3 :=
  @merge 26 62 1 2 row26a62n1 row26a63n2

theorem row26a59n6 : Block 26 59 6 :=
  @merge 26 59 3 3 row26a59n3 row26a62n3

theorem row26a54n11 : Block 26 54 11 :=
  @merge 26 54 5 6 row26a54n5 row26a59n6

theorem s26a65u0 : After 26 65 0 25 :=
  after_end 65 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a65u0)

theorem row26a65n1 : Block 26 65 1 :=
  after_row 65 25 (by decide) s26a65u0

theorem s26a66u0 : After 26 66 0 25 :=
  after_end 66 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a66u0)

theorem row26a66n1 : Block 26 66 1 :=
  after_row 66 25 (by decide) s26a66u0

theorem row26a65n2 : Block 26 65 2 :=
  @merge 26 65 1 1 row26a65n1 row26a66n1

theorem s26a67u0 : After 26 67 0 25 :=
  after_end 67 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a67u0)

theorem row26a67n1 : Block 26 67 1 :=
  after_row 67 25 (by decide) s26a67u0

theorem s26a68u0 : After 26 68 0 25 :=
  after_end 68 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a68u0)

theorem row26a68n1 : Block 26 68 1 :=
  after_row 68 25 (by decide) s26a68u0

theorem s26a69u0 : After 26 69 0 25 :=
  after_end 69 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a69u0)

theorem row26a69n1 : Block 26 69 1 :=
  after_row 69 25 (by decide) s26a69u0

theorem row26a68n2 : Block 26 68 2 :=
  @merge 26 68 1 1 row26a68n1 row26a69n1

theorem row26a67n3 : Block 26 67 3 :=
  @merge 26 67 1 2 row26a67n1 row26a68n2

theorem row26a65n5 : Block 26 65 5 :=
  @merge 26 65 2 3 row26a65n2 row26a67n3

theorem s26a70u0 : After 26 70 0 25 :=
  after_end 70 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a70u0)

theorem row26a70n1 : Block 26 70 1 :=
  after_row 70 25 (by decide) s26a70u0

theorem s26a71u0 : After 26 71 0 25 :=
  after_end 71 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a71u0)

theorem row26a71n1 : Block 26 71 1 :=
  after_row 71 25 (by decide) s26a71u0

theorem s26a72u0 : After 26 72 0 25 :=
  after_end 72 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a72u0)

theorem row26a72n1 : Block 26 72 1 :=
  after_row 72 25 (by decide) s26a72u0

theorem row26a71n2 : Block 26 71 2 :=
  @merge 26 71 1 1 row26a71n1 row26a72n1

theorem row26a70n3 : Block 26 70 3 :=
  @merge 26 70 1 2 row26a70n1 row26a71n2

theorem s26a73u0 : After 26 73 0 25 :=
  after_end 73 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a73u0)

theorem row26a73n1 : Block 26 73 1 :=
  after_row 73 25 (by decide) s26a73u0

theorem s26a74u0 : After 26 74 0 25 :=
  after_end 74 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a74u0)

theorem row26a74n1 : Block 26 74 1 :=
  after_row 74 25 (by decide) s26a74u0

theorem s26a75u0 : After 26 75 0 25 :=
  after_end 75 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a75u0)

theorem row26a75n1 : Block 26 75 1 :=
  after_row 75 25 (by decide) s26a75u0

theorem row26a74n2 : Block 26 74 2 :=
  @merge 26 74 1 1 row26a74n1 row26a75n1

theorem row26a73n3 : Block 26 73 3 :=
  @merge 26 73 1 2 row26a73n1 row26a74n2

theorem row26a70n6 : Block 26 70 6 :=
  @merge 26 70 3 3 row26a70n3 row26a73n3

theorem row26a65n11 : Block 26 65 11 :=
  @merge 26 65 5 6 row26a65n5 row26a70n6

theorem row26a54n22 : Block 26 54 22 :=
  @merge 26 54 11 11 row26a54n11 row26a65n11

theorem s26a76u0 : After 26 76 0 25 :=
  after_end 76 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a76u0)

theorem row26a76n1 : Block 26 76 1 :=
  after_row 76 25 (by decide) s26a76u0

theorem s26a77u0 : After 26 77 0 25 :=
  after_end 77 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a77u0)

theorem row26a77n1 : Block 26 77 1 :=
  after_row 77 25 (by decide) s26a77u0

theorem row26a76n2 : Block 26 76 2 :=
  @merge 26 76 1 1 row26a76n1 row26a77n1

theorem s26a78u0 : After 26 78 0 25 :=
  after_end 78 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a78u0)

theorem row26a78n1 : Block 26 78 1 :=
  after_row 78 25 (by decide) s26a78u0

theorem s26a79u0 : After 26 79 0 25 :=
  after_end 79 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a79u0)

theorem row26a79n1 : Block 26 79 1 :=
  after_row 79 25 (by decide) s26a79u0

theorem s26a80u0 : After 26 80 0 25 :=
  after_end 80 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a80u0)

theorem row26a80n1 : Block 26 80 1 :=
  after_row 80 25 (by decide) s26a80u0

theorem row26a79n2 : Block 26 79 2 :=
  @merge 26 79 1 1 row26a79n1 row26a80n1

theorem row26a78n3 : Block 26 78 3 :=
  @merge 26 78 1 2 row26a78n1 row26a79n2

theorem row26a76n5 : Block 26 76 5 :=
  @merge 26 76 2 3 row26a76n2 row26a78n3

theorem s26a81u0 : After 26 81 0 25 :=
  after_end 81 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a81u0)

theorem row26a81n1 : Block 26 81 1 :=
  after_row 81 25 (by decide) s26a81u0

theorem s26a82u0 : After 26 82 0 25 :=
  after_end 82 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a82u0)

theorem row26a82n1 : Block 26 82 1 :=
  after_row 82 25 (by decide) s26a82u0

theorem s26a83u0 : After 26 83 0 25 :=
  after_end 83 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a83u0)

theorem row26a83n1 : Block 26 83 1 :=
  after_row 83 25 (by decide) s26a83u0

theorem row26a82n2 : Block 26 82 2 :=
  @merge 26 82 1 1 row26a82n1 row26a83n1

theorem row26a81n3 : Block 26 81 3 :=
  @merge 26 81 1 2 row26a81n1 row26a82n2

theorem s26a84u0 : After 26 84 0 25 :=
  after_end 84 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a84u0)

theorem row26a84n1 : Block 26 84 1 :=
  after_row 84 25 (by decide) s26a84u0

theorem s26a85u0 : After 26 85 0 25 :=
  after_end 85 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a85u0)

theorem row26a85n1 : Block 26 85 1 :=
  after_row 85 25 (by decide) s26a85u0

theorem s26a86u0 : After 26 86 0 25 :=
  after_end 86 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a86u0)

theorem row26a86n1 : Block 26 86 1 :=
  after_row 86 25 (by decide) s26a86u0

theorem row26a85n2 : Block 26 85 2 :=
  @merge 26 85 1 1 row26a85n1 row26a86n1

theorem row26a84n3 : Block 26 84 3 :=
  @merge 26 84 1 2 row26a84n1 row26a85n2

theorem row26a81n6 : Block 26 81 6 :=
  @merge 26 81 3 3 row26a81n3 row26a84n3

theorem row26a76n11 : Block 26 76 11 :=
  @merge 26 76 5 6 row26a76n5 row26a81n6

theorem s26a87u0 : After 26 87 0 25 :=
  after_end 87 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a87u0)

theorem row26a87n1 : Block 26 87 1 :=
  after_row 87 25 (by decide) s26a87u0

theorem s26a88u0 : After 26 88 0 25 :=
  after_end 88 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a88u0)

theorem row26a88n1 : Block 26 88 1 :=
  after_row 88 25 (by decide) s26a88u0

theorem s26a89u0 : After 26 89 0 25 :=
  after_end 89 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a89u0)

theorem row26a89n1 : Block 26 89 1 :=
  after_row 89 25 (by decide) s26a89u0

theorem row26a88n2 : Block 26 88 2 :=
  @merge 26 88 1 1 row26a88n1 row26a89n1

theorem row26a87n3 : Block 26 87 3 :=
  @merge 26 87 1 2 row26a87n1 row26a88n2

theorem s26a90u0 : After 26 90 0 25 :=
  after_end 90 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a90u0)

theorem row26a90n1 : Block 26 90 1 :=
  after_row 90 25 (by decide) s26a90u0

theorem s26a91u0 : After 26 91 0 25 :=
  after_end 91 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a91u0)

theorem row26a91n1 : Block 26 91 1 :=
  after_row 91 25 (by decide) s26a91u0

theorem s26a92u0 : After 26 92 0 25 :=
  after_end 92 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a92u0)

theorem row26a92n1 : Block 26 92 1 :=
  after_row 92 25 (by decide) s26a92u0

theorem row26a91n2 : Block 26 91 2 :=
  @merge 26 91 1 1 row26a91n1 row26a92n1

theorem row26a90n3 : Block 26 90 3 :=
  @merge 26 90 1 2 row26a90n1 row26a91n2

theorem row26a87n6 : Block 26 87 6 :=
  @merge 26 87 3 3 row26a87n3 row26a90n3

theorem s26a93u0 : After 26 93 0 25 :=
  after_end 93 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a93u0)

theorem row26a93n1 : Block 26 93 1 :=
  after_row 93 25 (by decide) s26a93u0

theorem s26a94u0 : After 26 94 0 25 :=
  after_end 94 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a94u0)

theorem row26a94n1 : Block 26 94 1 :=
  after_row 94 25 (by decide) s26a94u0

theorem s26a95u0 : After 26 95 0 25 :=
  after_end 95 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a95u0)

theorem row26a95n1 : Block 26 95 1 :=
  after_row 95 25 (by decide) s26a95u0

theorem row26a94n2 : Block 26 94 2 :=
  @merge 26 94 1 1 row26a94n1 row26a95n1

theorem row26a93n3 : Block 26 93 3 :=
  @merge 26 93 1 2 row26a93n1 row26a94n2

theorem s26a96u0 : After 26 96 0 25 :=
  after_end 96 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a96u0)

theorem row26a96n1 : Block 26 96 1 :=
  after_row 96 25 (by decide) s26a96u0

theorem s26a97u0 : After 26 97 0 25 :=
  after_end 97 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a97u0)

theorem row26a97n1 : Block 26 97 1 :=
  after_row 97 25 (by decide) s26a97u0

theorem s26a98u0 : After 26 98 0 25 :=
  after_end 98 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a98u0)

theorem row26a98n1 : Block 26 98 1 :=
  after_row 98 25 (by decide) s26a98u0

theorem row26a97n2 : Block 26 97 2 :=
  @merge 26 97 1 1 row26a97n1 row26a98n1

theorem row26a96n3 : Block 26 96 3 :=
  @merge 26 96 1 2 row26a96n1 row26a97n2

theorem row26a93n6 : Block 26 93 6 :=
  @merge 26 93 3 3 row26a93n3 row26a96n3

theorem row26a87n12 : Block 26 87 12 :=
  @merge 26 87 6 6 row26a87n6 row26a93n6

theorem row26a76n23 : Block 26 76 23 :=
  @merge 26 76 11 12 row26a76n11 row26a87n12

theorem row26a54n45 : Block 26 54 45 :=
  @merge 26 54 22 23 row26a54n22 row26a76n23

theorem s26a99u0 : After 26 99 0 25 :=
  after_end 99 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a99u0)

theorem row26a99n1 : Block 26 99 1 :=
  after_row 99 25 (by decide) s26a99u0

theorem s26a100u0 : After 26 100 0 25 :=
  after_end 100 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a100u0)

theorem row26a100n1 : Block 26 100 1 :=
  after_row 100 25 (by decide) s26a100u0

theorem row26a99n2 : Block 26 99 2 :=
  @merge 26 99 1 1 row26a99n1 row26a100n1

theorem s26a101u0 : After 26 101 0 25 :=
  after_end 101 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a101u0)

theorem row26a101n1 : Block 26 101 1 :=
  after_row 101 25 (by decide) s26a101u0

theorem s26a102u0 : After 26 102 0 25 :=
  after_end 102 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a102u0)

theorem row26a102n1 : Block 26 102 1 :=
  after_row 102 25 (by decide) s26a102u0

theorem s26a103u0 : After 26 103 0 25 :=
  after_end 103 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a103u0)

theorem row26a103n1 : Block 26 103 1 :=
  after_row 103 25 (by decide) s26a103u0

theorem row26a102n2 : Block 26 102 2 :=
  @merge 26 102 1 1 row26a102n1 row26a103n1

theorem row26a101n3 : Block 26 101 3 :=
  @merge 26 101 1 2 row26a101n1 row26a102n2

theorem row26a99n5 : Block 26 99 5 :=
  @merge 26 99 2 3 row26a99n2 row26a101n3

theorem s26a104u0 : After 26 104 0 25 :=
  after_end 104 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a104u0)

theorem row26a104n1 : Block 26 104 1 :=
  after_row 104 25 (by decide) s26a104u0

theorem s26a105u0 : After 26 105 0 25 :=
  after_end 105 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a105u0)

theorem row26a105n1 : Block 26 105 1 :=
  after_row 105 25 (by decide) s26a105u0

theorem s26a106u0 : After 26 106 0 25 :=
  after_end 106 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a106u0)

theorem row26a106n1 : Block 26 106 1 :=
  after_row 106 25 (by decide) s26a106u0

theorem row26a105n2 : Block 26 105 2 :=
  @merge 26 105 1 1 row26a105n1 row26a106n1

theorem row26a104n3 : Block 26 104 3 :=
  @merge 26 104 1 2 row26a104n1 row26a105n2

theorem s26a107u0 : After 26 107 0 25 :=
  after_end 107 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a107u0)

theorem row26a107n1 : Block 26 107 1 :=
  after_row 107 25 (by decide) s26a107u0

theorem s26a108u0 : After 26 108 0 25 :=
  after_end 108 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a108u0)

theorem row26a108n1 : Block 26 108 1 :=
  after_row 108 25 (by decide) s26a108u0

theorem s26a109u0 : After 26 109 0 25 :=
  after_end 109 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a109u0)

theorem row26a109n1 : Block 26 109 1 :=
  after_row 109 25 (by decide) s26a109u0

theorem row26a108n2 : Block 26 108 2 :=
  @merge 26 108 1 1 row26a108n1 row26a109n1

theorem row26a107n3 : Block 26 107 3 :=
  @merge 26 107 1 2 row26a107n1 row26a108n2

theorem row26a104n6 : Block 26 104 6 :=
  @merge 26 104 3 3 row26a104n3 row26a107n3

theorem row26a99n11 : Block 26 99 11 :=
  @merge 26 99 5 6 row26a99n5 row26a104n6

theorem s26a110u0 : After 26 110 0 25 :=
  after_end 110 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a110u0)

theorem row26a110n1 : Block 26 110 1 :=
  after_row 110 25 (by decide) s26a110u0

theorem s26a111u0 : After 26 111 0 25 :=
  after_end 111 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a111u0)

theorem row26a111n1 : Block 26 111 1 :=
  after_row 111 25 (by decide) s26a111u0

theorem row26a110n2 : Block 26 110 2 :=
  @merge 26 110 1 1 row26a110n1 row26a111n1

theorem s26a112u0 : After 26 112 0 25 :=
  after_end 112 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a112u0)

theorem row26a112n1 : Block 26 112 1 :=
  after_row 112 25 (by decide) s26a112u0

theorem s26a113u0 : After 26 113 0 25 :=
  after_end 113 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a113u0)

theorem row26a113n1 : Block 26 113 1 :=
  after_row 113 25 (by decide) s26a113u0

theorem s26a114u0 : After 26 114 0 25 :=
  after_end 114 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a114u0)

theorem row26a114n1 : Block 26 114 1 :=
  after_row 114 25 (by decide) s26a114u0

theorem row26a113n2 : Block 26 113 2 :=
  @merge 26 113 1 1 row26a113n1 row26a114n1

theorem row26a112n3 : Block 26 112 3 :=
  @merge 26 112 1 2 row26a112n1 row26a113n2

theorem row26a110n5 : Block 26 110 5 :=
  @merge 26 110 2 3 row26a110n2 row26a112n3

theorem s26a115u0 : After 26 115 0 25 :=
  after_end 115 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a115u0)

theorem row26a115n1 : Block 26 115 1 :=
  after_row 115 25 (by decide) s26a115u0

theorem s26a116u0 : After 26 116 0 25 :=
  after_end 116 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a116u0)

theorem row26a116n1 : Block 26 116 1 :=
  after_row 116 25 (by decide) s26a116u0

theorem s26a117u0 : After 26 117 0 25 :=
  after_end 117 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a117u0)

theorem row26a117n1 : Block 26 117 1 :=
  after_row 117 25 (by decide) s26a117u0

theorem row26a116n2 : Block 26 116 2 :=
  @merge 26 116 1 1 row26a116n1 row26a117n1

theorem row26a115n3 : Block 26 115 3 :=
  @merge 26 115 1 2 row26a115n1 row26a116n2

theorem s26a118u0 : After 26 118 0 25 :=
  after_end 118 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a118u0)

theorem row26a118n1 : Block 26 118 1 :=
  after_row 118 25 (by decide) s26a118u0

theorem s26a119u0 : After 26 119 0 25 :=
  after_end 119 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a119u0)

theorem row26a119n1 : Block 26 119 1 :=
  after_row 119 25 (by decide) s26a119u0

theorem s26a120u0 : After 26 120 0 25 :=
  after_end 120 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a120u0)

theorem row26a120n1 : Block 26 120 1 :=
  after_row 120 25 (by decide) s26a120u0

theorem row26a119n2 : Block 26 119 2 :=
  @merge 26 119 1 1 row26a119n1 row26a120n1

theorem row26a118n3 : Block 26 118 3 :=
  @merge 26 118 1 2 row26a118n1 row26a119n2

theorem row26a115n6 : Block 26 115 6 :=
  @merge 26 115 3 3 row26a115n3 row26a118n3

theorem row26a110n11 : Block 26 110 11 :=
  @merge 26 110 5 6 row26a110n5 row26a115n6

theorem row26a99n22 : Block 26 99 22 :=
  @merge 26 99 11 11 row26a99n11 row26a110n11

theorem s26a121u0 : After 26 121 0 25 :=
  after_end 121 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a121u0)

theorem row26a121n1 : Block 26 121 1 :=
  after_row 121 25 (by decide) s26a121u0

theorem s26a122u0 : After 26 122 0 25 :=
  after_end 122 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a122u0)

theorem row26a122n1 : Block 26 122 1 :=
  after_row 122 25 (by decide) s26a122u0

theorem row26a121n2 : Block 26 121 2 :=
  @merge 26 121 1 1 row26a121n1 row26a122n1

theorem s26a123u0 : After 26 123 0 25 :=
  after_end 123 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a123u0)

theorem row26a123n1 : Block 26 123 1 :=
  after_row 123 25 (by decide) s26a123u0

theorem s26a124u0 : After 26 124 0 25 :=
  after_end 124 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a124u0)

theorem row26a124n1 : Block 26 124 1 :=
  after_row 124 25 (by decide) s26a124u0

theorem s26a125u0 : After 26 125 0 25 :=
  after_end 125 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a125u0)

theorem row26a125n1 : Block 26 125 1 :=
  after_row 125 25 (by decide) s26a125u0

theorem row26a124n2 : Block 26 124 2 :=
  @merge 26 124 1 1 row26a124n1 row26a125n1

theorem row26a123n3 : Block 26 123 3 :=
  @merge 26 123 1 2 row26a123n1 row26a124n2

theorem row26a121n5 : Block 26 121 5 :=
  @merge 26 121 2 3 row26a121n2 row26a123n3

theorem s26a126u0 : After 26 126 0 25 :=
  after_end 126 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a126u0)

theorem row26a126n1 : Block 26 126 1 :=
  after_row 126 25 (by decide) s26a126u0

theorem s26a127u0 : After 26 127 0 25 :=
  after_end 127 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a127u0)

theorem row26a127n1 : Block 26 127 1 :=
  after_row 127 25 (by decide) s26a127u0

theorem s26a128u0 : After 26 128 0 25 :=
  after_end 128 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a128u0)

theorem row26a128n1 : Block 26 128 1 :=
  after_row 128 25 (by decide) s26a128u0

theorem row26a127n2 : Block 26 127 2 :=
  @merge 26 127 1 1 row26a127n1 row26a128n1

theorem row26a126n3 : Block 26 126 3 :=
  @merge 26 126 1 2 row26a126n1 row26a127n2

theorem s26a129u0 : After 26 129 0 25 :=
  after_end 129 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a129u0)

theorem row26a129n1 : Block 26 129 1 :=
  after_row 129 25 (by decide) s26a129u0

theorem s26a130u0 : After 26 130 0 25 :=
  after_end 130 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a130u0)

theorem row26a130n1 : Block 26 130 1 :=
  after_row 130 25 (by decide) s26a130u0

theorem s26a131u0 : After 26 131 0 25 :=
  after_end 131 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a131u0)

theorem row26a131n1 : Block 26 131 1 :=
  after_row 131 25 (by decide) s26a131u0

theorem row26a130n2 : Block 26 130 2 :=
  @merge 26 130 1 1 row26a130n1 row26a131n1

theorem row26a129n3 : Block 26 129 3 :=
  @merge 26 129 1 2 row26a129n1 row26a130n2

theorem row26a126n6 : Block 26 126 6 :=
  @merge 26 126 3 3 row26a126n3 row26a129n3

theorem row26a121n11 : Block 26 121 11 :=
  @merge 26 121 5 6 row26a121n5 row26a126n6

theorem s26a132u0 : After 26 132 0 25 :=
  after_end 132 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a132u0)

theorem row26a132n1 : Block 26 132 1 :=
  after_row 132 25 (by decide) s26a132u0

theorem s26a133u0 : After 26 133 0 25 :=
  after_end 133 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a133u0)

theorem row26a133n1 : Block 26 133 1 :=
  after_row 133 25 (by decide) s26a133u0

theorem s26a134u0 : After 26 134 0 25 :=
  after_end 134 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a134u0)

theorem row26a134n1 : Block 26 134 1 :=
  after_row 134 25 (by decide) s26a134u0

theorem row26a133n2 : Block 26 133 2 :=
  @merge 26 133 1 1 row26a133n1 row26a134n1

theorem row26a132n3 : Block 26 132 3 :=
  @merge 26 132 1 2 row26a132n1 row26a133n2

theorem s26a135u0 : After 26 135 0 25 :=
  after_end 135 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a135u0)

theorem row26a135n1 : Block 26 135 1 :=
  after_row 135 25 (by decide) s26a135u0

theorem s26a136u0 : After 26 136 0 25 :=
  after_end 136 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a136u0)

theorem row26a136n1 : Block 26 136 1 :=
  after_row 136 25 (by decide) s26a136u0

theorem s26a137u0 : After 26 137 0 25 :=
  after_end 137 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a137u0)

theorem row26a137n1 : Block 26 137 1 :=
  after_row 137 25 (by decide) s26a137u0

theorem row26a136n2 : Block 26 136 2 :=
  @merge 26 136 1 1 row26a136n1 row26a137n1

theorem row26a135n3 : Block 26 135 3 :=
  @merge 26 135 1 2 row26a135n1 row26a136n2

theorem row26a132n6 : Block 26 132 6 :=
  @merge 26 132 3 3 row26a132n3 row26a135n3

theorem s26a138u0 : After 26 138 0 25 :=
  after_end 138 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a138u0)

theorem row26a138n1 : Block 26 138 1 :=
  after_row 138 25 (by decide) s26a138u0

theorem s26a139u0 : After 26 139 0 25 :=
  after_end 139 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a139u0)

theorem row26a139n1 : Block 26 139 1 :=
  after_row 139 25 (by decide) s26a139u0

theorem s26a140u0 : After 26 140 0 25 :=
  after_end 140 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a140u0)

theorem row26a140n1 : Block 26 140 1 :=
  after_row 140 25 (by decide) s26a140u0

theorem row26a139n2 : Block 26 139 2 :=
  @merge 26 139 1 1 row26a139n1 row26a140n1

theorem row26a138n3 : Block 26 138 3 :=
  @merge 26 138 1 2 row26a138n1 row26a139n2

theorem s26a141u0 : After 26 141 0 25 :=
  after_end 141 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a141u0)

theorem row26a141n1 : Block 26 141 1 :=
  after_row 141 25 (by decide) s26a141u0

theorem s26a142u0 : After 26 142 0 25 :=
  after_end 142 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a142u0)

theorem row26a142n1 : Block 26 142 1 :=
  after_row 142 25 (by decide) s26a142u0

theorem s26a143u0 : After 26 143 0 25 :=
  after_end 143 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a143u0)

theorem row26a143n1 : Block 26 143 1 :=
  after_row 143 25 (by decide) s26a143u0

theorem row26a142n2 : Block 26 142 2 :=
  @merge 26 142 1 1 row26a142n1 row26a143n1

theorem row26a141n3 : Block 26 141 3 :=
  @merge 26 141 1 2 row26a141n1 row26a142n2

theorem row26a138n6 : Block 26 138 6 :=
  @merge 26 138 3 3 row26a138n3 row26a141n3

theorem row26a132n12 : Block 26 132 12 :=
  @merge 26 132 6 6 row26a132n6 row26a138n6

theorem row26a121n23 : Block 26 121 23 :=
  @merge 26 121 11 12 row26a121n11 row26a132n12

theorem row26a99n45 : Block 26 99 45 :=
  @merge 26 99 22 23 row26a99n22 row26a121n23

theorem s26a144u0 : After 26 144 0 25 :=
  after_end 144 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a144u0)

theorem row26a144n1 : Block 26 144 1 :=
  after_row 144 25 (by decide) s26a144u0

theorem s26a145u0 : After 26 145 0 25 :=
  after_end 145 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a145u0)

theorem row26a145n1 : Block 26 145 1 :=
  after_row 145 25 (by decide) s26a145u0

theorem row26a144n2 : Block 26 144 2 :=
  @merge 26 144 1 1 row26a144n1 row26a145n1

theorem s26a146u0 : After 26 146 0 25 :=
  after_end 146 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a146u0)

theorem row26a146n1 : Block 26 146 1 :=
  after_row 146 25 (by decide) s26a146u0

theorem s26a147u0 : After 26 147 0 25 :=
  after_end 147 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a147u0)

theorem row26a147n1 : Block 26 147 1 :=
  after_row 147 25 (by decide) s26a147u0

theorem s26a148u0 : After 26 148 0 25 :=
  after_end 148 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a148u0)

theorem row26a148n1 : Block 26 148 1 :=
  after_row 148 25 (by decide) s26a148u0

theorem row26a147n2 : Block 26 147 2 :=
  @merge 26 147 1 1 row26a147n1 row26a148n1

theorem row26a146n3 : Block 26 146 3 :=
  @merge 26 146 1 2 row26a146n1 row26a147n2

theorem row26a144n5 : Block 26 144 5 :=
  @merge 26 144 2 3 row26a144n2 row26a146n3

theorem s26a149u0 : After 26 149 0 25 :=
  after_end 149 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a149u0)

theorem row26a149n1 : Block 26 149 1 :=
  after_row 149 25 (by decide) s26a149u0

theorem s26a150u0 : After 26 150 0 25 :=
  after_end 150 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a150u0)

theorem row26a150n1 : Block 26 150 1 :=
  after_row 150 25 (by decide) s26a150u0

theorem s26a151u0 : After 26 151 0 25 :=
  after_end 151 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a151u0)

theorem row26a151n1 : Block 26 151 1 :=
  after_row 151 25 (by decide) s26a151u0

theorem row26a150n2 : Block 26 150 2 :=
  @merge 26 150 1 1 row26a150n1 row26a151n1

theorem row26a149n3 : Block 26 149 3 :=
  @merge 26 149 1 2 row26a149n1 row26a150n2

theorem s26a152u0 : After 26 152 0 25 :=
  after_end 152 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a152u0)

theorem row26a152n1 : Block 26 152 1 :=
  after_row 152 25 (by decide) s26a152u0

theorem s26a153u0 : After 26 153 0 25 :=
  after_end 153 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a153u0)

theorem row26a153n1 : Block 26 153 1 :=
  after_row 153 25 (by decide) s26a153u0

theorem s26a154u0 : After 26 154 0 25 :=
  after_end 154 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a154u0)

theorem row26a154n1 : Block 26 154 1 :=
  after_row 154 25 (by decide) s26a154u0

theorem row26a153n2 : Block 26 153 2 :=
  @merge 26 153 1 1 row26a153n1 row26a154n1

theorem row26a152n3 : Block 26 152 3 :=
  @merge 26 152 1 2 row26a152n1 row26a153n2

theorem row26a149n6 : Block 26 149 6 :=
  @merge 26 149 3 3 row26a149n3 row26a152n3

theorem row26a144n11 : Block 26 144 11 :=
  @merge 26 144 5 6 row26a144n5 row26a149n6

theorem s26a155u0 : After 26 155 0 25 :=
  after_end 155 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a155u0)

theorem row26a155n1 : Block 26 155 1 :=
  after_row 155 25 (by decide) s26a155u0

theorem s26a156u0 : After 26 156 0 25 :=
  after_end 156 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a156u0)

theorem row26a156n1 : Block 26 156 1 :=
  after_row 156 25 (by decide) s26a156u0

theorem row26a155n2 : Block 26 155 2 :=
  @merge 26 155 1 1 row26a155n1 row26a156n1

theorem s26a157u0 : After 26 157 0 25 :=
  after_end 157 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a157u0)

theorem row26a157n1 : Block 26 157 1 :=
  after_row 157 25 (by decide) s26a157u0

theorem s26a158u0 : After 26 158 0 25 :=
  after_end 158 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a158u0)

theorem row26a158n1 : Block 26 158 1 :=
  after_row 158 25 (by decide) s26a158u0

theorem s26a159u0 : After 26 159 0 25 :=
  after_end 159 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a159u0)

theorem row26a159n1 : Block 26 159 1 :=
  after_row 159 25 (by decide) s26a159u0

theorem row26a158n2 : Block 26 158 2 :=
  @merge 26 158 1 1 row26a158n1 row26a159n1

theorem row26a157n3 : Block 26 157 3 :=
  @merge 26 157 1 2 row26a157n1 row26a158n2

theorem row26a155n5 : Block 26 155 5 :=
  @merge 26 155 2 3 row26a155n2 row26a157n3

theorem s26a160u0 : After 26 160 0 25 :=
  after_end 160 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a160u0)

theorem row26a160n1 : Block 26 160 1 :=
  after_row 160 25 (by decide) s26a160u0

theorem s26a161u0 : After 26 161 0 25 :=
  after_end 161 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a161u0)

theorem row26a161n1 : Block 26 161 1 :=
  after_row 161 25 (by decide) s26a161u0

theorem s26a162u0 : After 26 162 0 25 :=
  after_end 162 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a162u0)

theorem row26a162n1 : Block 26 162 1 :=
  after_row 162 25 (by decide) s26a162u0

theorem row26a161n2 : Block 26 161 2 :=
  @merge 26 161 1 1 row26a161n1 row26a162n1

theorem row26a160n3 : Block 26 160 3 :=
  @merge 26 160 1 2 row26a160n1 row26a161n2

theorem s26a163u0 : After 26 163 0 25 :=
  after_end 163 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a163u0)

theorem row26a163n1 : Block 26 163 1 :=
  after_row 163 25 (by decide) s26a163u0

theorem s26a164u0 : After 26 164 0 25 :=
  after_end 164 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a164u0)

theorem row26a164n1 : Block 26 164 1 :=
  after_row 164 25 (by decide) s26a164u0

theorem s26a165u0 : After 26 165 0 25 :=
  after_end 165 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a165u0)

theorem row26a165n1 : Block 26 165 1 :=
  after_row 165 25 (by decide) s26a165u0

theorem row26a164n2 : Block 26 164 2 :=
  @merge 26 164 1 1 row26a164n1 row26a165n1

theorem row26a163n3 : Block 26 163 3 :=
  @merge 26 163 1 2 row26a163n1 row26a164n2

theorem row26a160n6 : Block 26 160 6 :=
  @merge 26 160 3 3 row26a160n3 row26a163n3

theorem row26a155n11 : Block 26 155 11 :=
  @merge 26 155 5 6 row26a155n5 row26a160n6

theorem row26a144n22 : Block 26 144 22 :=
  @merge 26 144 11 11 row26a144n11 row26a155n11

theorem s26a166u0 : After 26 166 0 25 :=
  after_end 166 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a166u0)

theorem row26a166n1 : Block 26 166 1 :=
  after_row 166 25 (by decide) s26a166u0

theorem s26a167u0 : After 26 167 0 25 :=
  after_end 167 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a167u0)

theorem row26a167n1 : Block 26 167 1 :=
  after_row 167 25 (by decide) s26a167u0

theorem row26a166n2 : Block 26 166 2 :=
  @merge 26 166 1 1 row26a166n1 row26a167n1

theorem s26a168u0 : After 26 168 0 25 :=
  after_end 168 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a168u0)

theorem row26a168n1 : Block 26 168 1 :=
  after_row 168 25 (by decide) s26a168u0

theorem s26a169u0 : After 26 169 0 25 :=
  after_end 169 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a169u0)

theorem row26a169n1 : Block 26 169 1 :=
  after_row 169 25 (by decide) s26a169u0

theorem s26a170u0 : After 26 170 0 25 :=
  after_end 170 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a170u0)

theorem row26a170n1 : Block 26 170 1 :=
  after_row 170 25 (by decide) s26a170u0

theorem row26a169n2 : Block 26 169 2 :=
  @merge 26 169 1 1 row26a169n1 row26a170n1

theorem row26a168n3 : Block 26 168 3 :=
  @merge 26 168 1 2 row26a168n1 row26a169n2

theorem row26a166n5 : Block 26 166 5 :=
  @merge 26 166 2 3 row26a166n2 row26a168n3

theorem s26a171u0 : After 26 171 0 25 :=
  after_end 171 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a171u0)

theorem row26a171n1 : Block 26 171 1 :=
  after_row 171 25 (by decide) s26a171u0

theorem s26a172u0 : After 26 172 0 25 :=
  after_end 172 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a172u0)

theorem row26a172n1 : Block 26 172 1 :=
  after_row 172 25 (by decide) s26a172u0

theorem s26a173u0 : After 26 173 0 25 :=
  after_end 173 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a173u0)

theorem row26a173n1 : Block 26 173 1 :=
  after_row 173 25 (by decide) s26a173u0

theorem row26a172n2 : Block 26 172 2 :=
  @merge 26 172 1 1 row26a172n1 row26a173n1

theorem row26a171n3 : Block 26 171 3 :=
  @merge 26 171 1 2 row26a171n1 row26a172n2

theorem s26a174u0 : After 26 174 0 25 :=
  after_end 174 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a174u0)

theorem row26a174n1 : Block 26 174 1 :=
  after_row 174 25 (by decide) s26a174u0

theorem s26a175u0 : After 26 175 0 25 :=
  after_end 175 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a175u0)

theorem row26a175n1 : Block 26 175 1 :=
  after_row 175 25 (by decide) s26a175u0

theorem s26a176u0 : After 26 176 0 25 :=
  after_end 176 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a176u0)

theorem row26a176n1 : Block 26 176 1 :=
  after_row 176 25 (by decide) s26a176u0

theorem row26a175n2 : Block 26 175 2 :=
  @merge 26 175 1 1 row26a175n1 row26a176n1

theorem row26a174n3 : Block 26 174 3 :=
  @merge 26 174 1 2 row26a174n1 row26a175n2

theorem row26a171n6 : Block 26 171 6 :=
  @merge 26 171 3 3 row26a171n3 row26a174n3

theorem row26a166n11 : Block 26 166 11 :=
  @merge 26 166 5 6 row26a166n5 row26a171n6

theorem s26a177u0 : After 26 177 0 25 :=
  after_end 177 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a177u0)

theorem row26a177n1 : Block 26 177 1 :=
  after_row 177 25 (by decide) s26a177u0

theorem s26a178u0 : After 26 178 0 25 :=
  after_end 178 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a178u0)

theorem row26a178n1 : Block 26 178 1 :=
  after_row 178 25 (by decide) s26a178u0

theorem s26a179u0 : After 26 179 0 25 :=
  after_end 179 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a179u0)

theorem row26a179n1 : Block 26 179 1 :=
  after_row 179 25 (by decide) s26a179u0

theorem row26a178n2 : Block 26 178 2 :=
  @merge 26 178 1 1 row26a178n1 row26a179n1

theorem row26a177n3 : Block 26 177 3 :=
  @merge 26 177 1 2 row26a177n1 row26a178n2

theorem s26a180u0 : After 26 180 0 25 :=
  after_end 180 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a180u0)

theorem row26a180n1 : Block 26 180 1 :=
  after_row 180 25 (by decide) s26a180u0

theorem s26a181u0 : After 26 181 0 25 :=
  after_end 181 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a181u0)

theorem row26a181n1 : Block 26 181 1 :=
  after_row 181 25 (by decide) s26a181u0

theorem s26a182u0 : After 26 182 0 25 :=
  after_end 182 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a182u0)

theorem row26a182n1 : Block 26 182 1 :=
  after_row 182 25 (by decide) s26a182u0

theorem row26a181n2 : Block 26 181 2 :=
  @merge 26 181 1 1 row26a181n1 row26a182n1

theorem row26a180n3 : Block 26 180 3 :=
  @merge 26 180 1 2 row26a180n1 row26a181n2

theorem row26a177n6 : Block 26 177 6 :=
  @merge 26 177 3 3 row26a177n3 row26a180n3

theorem s26a183u0 : After 26 183 0 25 :=
  after_end 183 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a183u0)

theorem row26a183n1 : Block 26 183 1 :=
  after_row 183 25 (by decide) s26a183u0

theorem s26a184u0 : After 26 184 0 25 :=
  after_end 184 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a184u0)

theorem row26a184n1 : Block 26 184 1 :=
  after_row 184 25 (by decide) s26a184u0

theorem s26a185u0 : After 26 185 0 25 :=
  after_end 185 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a185u0)

theorem row26a185n1 : Block 26 185 1 :=
  after_row 185 25 (by decide) s26a185u0

theorem row26a184n2 : Block 26 184 2 :=
  @merge 26 184 1 1 row26a184n1 row26a185n1

theorem row26a183n3 : Block 26 183 3 :=
  @merge 26 183 1 2 row26a183n1 row26a184n2

theorem s26a186u0 : After 26 186 0 25 :=
  after_end 186 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a186u0)

theorem row26a186n1 : Block 26 186 1 :=
  after_row 186 25 (by decide) s26a186u0

theorem s26a187u0 : After 26 187 0 25 :=
  after_end 187 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a187u0)

theorem row26a187n1 : Block 26 187 1 :=
  after_row 187 25 (by decide) s26a187u0

theorem s26a188u0 : After 26 188 0 25 :=
  after_end 188 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a188u0)

theorem row26a188n1 : Block 26 188 1 :=
  after_row 188 25 (by decide) s26a188u0

theorem row26a187n2 : Block 26 187 2 :=
  @merge 26 187 1 1 row26a187n1 row26a188n1

theorem row26a186n3 : Block 26 186 3 :=
  @merge 26 186 1 2 row26a186n1 row26a187n2

theorem row26a183n6 : Block 26 183 6 :=
  @merge 26 183 3 3 row26a183n3 row26a186n3

theorem row26a177n12 : Block 26 177 12 :=
  @merge 26 177 6 6 row26a177n6 row26a183n6

theorem row26a166n23 : Block 26 166 23 :=
  @merge 26 166 11 12 row26a166n11 row26a177n12

theorem row26a144n45 : Block 26 144 45 :=
  @merge 26 144 22 23 row26a144n22 row26a166n23

theorem s26a189u0 : After 26 189 0 25 :=
  after_end 189 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a189u0)

theorem row26a189n1 : Block 26 189 1 :=
  after_row 189 25 (by decide) s26a189u0

theorem s26a190u0 : After 26 190 0 25 :=
  after_end 190 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a190u0)

theorem row26a190n1 : Block 26 190 1 :=
  after_row 190 25 (by decide) s26a190u0

theorem row26a189n2 : Block 26 189 2 :=
  @merge 26 189 1 1 row26a189n1 row26a190n1

theorem s26a191u0 : After 26 191 0 25 :=
  after_end 191 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a191u0)

theorem row26a191n1 : Block 26 191 1 :=
  after_row 191 25 (by decide) s26a191u0

theorem s26a192u0 : After 26 192 0 25 :=
  after_end 192 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a192u0)

theorem row26a192n1 : Block 26 192 1 :=
  after_row 192 25 (by decide) s26a192u0

theorem s26a193u0 : After 26 193 0 25 :=
  after_end 193 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a193u0)

theorem row26a193n1 : Block 26 193 1 :=
  after_row 193 25 (by decide) s26a193u0

theorem row26a192n2 : Block 26 192 2 :=
  @merge 26 192 1 1 row26a192n1 row26a193n1

theorem row26a191n3 : Block 26 191 3 :=
  @merge 26 191 1 2 row26a191n1 row26a192n2

theorem row26a189n5 : Block 26 189 5 :=
  @merge 26 189 2 3 row26a189n2 row26a191n3

theorem s26a194u0 : After 26 194 0 25 :=
  after_end 194 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a194u0)

theorem row26a194n1 : Block 26 194 1 :=
  after_row 194 25 (by decide) s26a194u0

theorem s26a195u0 : After 26 195 0 25 :=
  after_end 195 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a195u0)

theorem row26a195n1 : Block 26 195 1 :=
  after_row 195 25 (by decide) s26a195u0

theorem s26a196u0 : After 26 196 0 25 :=
  after_end 196 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a196u0)

theorem row26a196n1 : Block 26 196 1 :=
  after_row 196 25 (by decide) s26a196u0

theorem row26a195n2 : Block 26 195 2 :=
  @merge 26 195 1 1 row26a195n1 row26a196n1

theorem row26a194n3 : Block 26 194 3 :=
  @merge 26 194 1 2 row26a194n1 row26a195n2

theorem s26a197u0 : After 26 197 0 25 :=
  after_end 197 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a197u0)

theorem row26a197n1 : Block 26 197 1 :=
  after_row 197 25 (by decide) s26a197u0

theorem s26a198u0 : After 26 198 0 25 :=
  after_end 198 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a198u0)

theorem row26a198n1 : Block 26 198 1 :=
  after_row 198 25 (by decide) s26a198u0

theorem s26a199u0 : After 26 199 0 25 :=
  after_end 199 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a199u0)

theorem row26a199n1 : Block 26 199 1 :=
  after_row 199 25 (by decide) s26a199u0

theorem row26a198n2 : Block 26 198 2 :=
  @merge 26 198 1 1 row26a198n1 row26a199n1

theorem row26a197n3 : Block 26 197 3 :=
  @merge 26 197 1 2 row26a197n1 row26a198n2

theorem row26a194n6 : Block 26 194 6 :=
  @merge 26 194 3 3 row26a194n3 row26a197n3

theorem row26a189n11 : Block 26 189 11 :=
  @merge 26 189 5 6 row26a189n5 row26a194n6

theorem s26a200u0 : After 26 200 0 25 :=
  after_end 200 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a200u0)

theorem row26a200n1 : Block 26 200 1 :=
  after_row 200 25 (by decide) s26a200u0

theorem s26a201u0 : After 26 201 0 25 :=
  after_end 201 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a201u0)

theorem row26a201n1 : Block 26 201 1 :=
  after_row 201 25 (by decide) s26a201u0

theorem row26a200n2 : Block 26 200 2 :=
  @merge 26 200 1 1 row26a200n1 row26a201n1

theorem s26a202u0 : After 26 202 0 25 :=
  after_end 202 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a202u0)

theorem row26a202n1 : Block 26 202 1 :=
  after_row 202 25 (by decide) s26a202u0

theorem s26a203u0 : After 26 203 0 25 :=
  after_end 203 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a203u0)

theorem row26a203n1 : Block 26 203 1 :=
  after_row 203 25 (by decide) s26a203u0

theorem s26a204u0 : After 26 204 0 25 :=
  after_end 204 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a204u0)

theorem row26a204n1 : Block 26 204 1 :=
  after_row 204 25 (by decide) s26a204u0

theorem row26a203n2 : Block 26 203 2 :=
  @merge 26 203 1 1 row26a203n1 row26a204n1

theorem row26a202n3 : Block 26 202 3 :=
  @merge 26 202 1 2 row26a202n1 row26a203n2

theorem row26a200n5 : Block 26 200 5 :=
  @merge 26 200 2 3 row26a200n2 row26a202n3

theorem s26a205u0 : After 26 205 0 25 :=
  after_end 205 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a205u0)

theorem row26a205n1 : Block 26 205 1 :=
  after_row 205 25 (by decide) s26a205u0

theorem s26a206u0 : After 26 206 0 25 :=
  after_end 206 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a206u0)

theorem row26a206n1 : Block 26 206 1 :=
  after_row 206 25 (by decide) s26a206u0

theorem s26a207u0 : After 26 207 0 25 :=
  after_end 207 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a207u0)

theorem row26a207n1 : Block 26 207 1 :=
  after_row 207 25 (by decide) s26a207u0

theorem row26a206n2 : Block 26 206 2 :=
  @merge 26 206 1 1 row26a206n1 row26a207n1

theorem row26a205n3 : Block 26 205 3 :=
  @merge 26 205 1 2 row26a205n1 row26a206n2

theorem s26a208u0 : After 26 208 0 25 :=
  after_end 208 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a208u0)

theorem row26a208n1 : Block 26 208 1 :=
  after_row 208 25 (by decide) s26a208u0

theorem s26a209u0 : After 26 209 0 25 :=
  after_end 209 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a209u0)

theorem row26a209n1 : Block 26 209 1 :=
  after_row 209 25 (by decide) s26a209u0

theorem s26a210u0 : After 26 210 0 25 :=
  after_end 210 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a210u0)

theorem row26a210n1 : Block 26 210 1 :=
  after_row 210 25 (by decide) s26a210u0

theorem row26a209n2 : Block 26 209 2 :=
  @merge 26 209 1 1 row26a209n1 row26a210n1

theorem row26a208n3 : Block 26 208 3 :=
  @merge 26 208 1 2 row26a208n1 row26a209n2

theorem row26a205n6 : Block 26 205 6 :=
  @merge 26 205 3 3 row26a205n3 row26a208n3

theorem row26a200n11 : Block 26 200 11 :=
  @merge 26 200 5 6 row26a200n5 row26a205n6

theorem row26a189n22 : Block 26 189 22 :=
  @merge 26 189 11 11 row26a189n11 row26a200n11

theorem s26a211u0 : After 26 211 0 25 :=
  after_end 211 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a211u0)

theorem row26a211n1 : Block 26 211 1 :=
  after_row 211 25 (by decide) s26a211u0

theorem s26a212u0 : After 26 212 0 25 :=
  after_end 212 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a212u0)

theorem row26a212n1 : Block 26 212 1 :=
  after_row 212 25 (by decide) s26a212u0

theorem row26a211n2 : Block 26 211 2 :=
  @merge 26 211 1 1 row26a211n1 row26a212n1

theorem s26a213u0 : After 26 213 0 25 :=
  after_end 213 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a213u0)

theorem row26a213n1 : Block 26 213 1 :=
  after_row 213 25 (by decide) s26a213u0

theorem s26a214u0 : After 26 214 0 25 :=
  after_end 214 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a214u0)

theorem row26a214n1 : Block 26 214 1 :=
  after_row 214 25 (by decide) s26a214u0

theorem s26a215u0 : After 26 215 0 25 :=
  after_end 215 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a215u0)

theorem row26a215n1 : Block 26 215 1 :=
  after_row 215 25 (by decide) s26a215u0

theorem row26a214n2 : Block 26 214 2 :=
  @merge 26 214 1 1 row26a214n1 row26a215n1

theorem row26a213n3 : Block 26 213 3 :=
  @merge 26 213 1 2 row26a213n1 row26a214n2

theorem row26a211n5 : Block 26 211 5 :=
  @merge 26 211 2 3 row26a211n2 row26a213n3

theorem s26a216u0 : After 26 216 0 25 :=
  after_end 216 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a216u0)

theorem row26a216n1 : Block 26 216 1 :=
  after_row 216 25 (by decide) s26a216u0

theorem s26a217u0 : After 26 217 0 25 :=
  after_end 217 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a217u0)

theorem row26a217n1 : Block 26 217 1 :=
  after_row 217 25 (by decide) s26a217u0

theorem s26a218u0 : After 26 218 0 25 :=
  after_end 218 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a218u0)

theorem row26a218n1 : Block 26 218 1 :=
  after_row 218 25 (by decide) s26a218u0

theorem row26a217n2 : Block 26 217 2 :=
  @merge 26 217 1 1 row26a217n1 row26a218n1

theorem row26a216n3 : Block 26 216 3 :=
  @merge 26 216 1 2 row26a216n1 row26a217n2

theorem s26a219u0 : After 26 219 0 25 :=
  after_end 219 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a219u0)

theorem row26a219n1 : Block 26 219 1 :=
  after_row 219 25 (by decide) s26a219u0

theorem s26a220u0 : After 26 220 0 25 :=
  after_end 220 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a220u0)

theorem row26a220n1 : Block 26 220 1 :=
  after_row 220 25 (by decide) s26a220u0

theorem s26a221u0 : After 26 221 0 25 :=
  after_end 221 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a221u0)

theorem row26a221n1 : Block 26 221 1 :=
  after_row 221 25 (by decide) s26a221u0

theorem row26a220n2 : Block 26 220 2 :=
  @merge 26 220 1 1 row26a220n1 row26a221n1

theorem row26a219n3 : Block 26 219 3 :=
  @merge 26 219 1 2 row26a219n1 row26a220n2

theorem row26a216n6 : Block 26 216 6 :=
  @merge 26 216 3 3 row26a216n3 row26a219n3

theorem row26a211n11 : Block 26 211 11 :=
  @merge 26 211 5 6 row26a211n5 row26a216n6

theorem s26a222u0 : After 26 222 0 25 :=
  after_end 222 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a222u0)

theorem row26a222n1 : Block 26 222 1 :=
  after_row 222 25 (by decide) s26a222u0

theorem s26a223u0 : After 26 223 0 25 :=
  after_end 223 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a223u0)

theorem row26a223n1 : Block 26 223 1 :=
  after_row 223 25 (by decide) s26a223u0

theorem s26a224u0 : After 26 224 0 25 :=
  after_end 224 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a224u0)

theorem row26a224n1 : Block 26 224 1 :=
  after_row 224 25 (by decide) s26a224u0

theorem row26a223n2 : Block 26 223 2 :=
  @merge 26 223 1 1 row26a223n1 row26a224n1

theorem row26a222n3 : Block 26 222 3 :=
  @merge 26 222 1 2 row26a222n1 row26a223n2

theorem s26a225u0 : After 26 225 0 25 :=
  after_end 225 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a225u0)

theorem row26a225n1 : Block 26 225 1 :=
  after_row 225 25 (by decide) s26a225u0

theorem s26a226u0 : After 26 226 0 25 :=
  after_end 226 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a226u0)

theorem row26a226n1 : Block 26 226 1 :=
  after_row 226 25 (by decide) s26a226u0

theorem s26a227u0 : After 26 227 0 25 :=
  after_end 227 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a227u0)

theorem row26a227n1 : Block 26 227 1 :=
  after_row 227 25 (by decide) s26a227u0

theorem row26a226n2 : Block 26 226 2 :=
  @merge 26 226 1 1 row26a226n1 row26a227n1

theorem row26a225n3 : Block 26 225 3 :=
  @merge 26 225 1 2 row26a225n1 row26a226n2

theorem row26a222n6 : Block 26 222 6 :=
  @merge 26 222 3 3 row26a222n3 row26a225n3

theorem s26a228u0 : After 26 228 0 25 :=
  after_end 228 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a228u0)

theorem row26a228n1 : Block 26 228 1 :=
  after_row 228 25 (by decide) s26a228u0

theorem s26a229u0 : After 26 229 0 25 :=
  after_end 229 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a229u0)

theorem row26a229n1 : Block 26 229 1 :=
  after_row 229 25 (by decide) s26a229u0

theorem s26a230u0 : After 26 230 0 25 :=
  after_end 230 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a230u0)

theorem row26a230n1 : Block 26 230 1 :=
  after_row 230 25 (by decide) s26a230u0

theorem row26a229n2 : Block 26 229 2 :=
  @merge 26 229 1 1 row26a229n1 row26a230n1

theorem row26a228n3 : Block 26 228 3 :=
  @merge 26 228 1 2 row26a228n1 row26a229n2

theorem s26a231u0 : After 26 231 0 25 :=
  after_end 231 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a231u0)

theorem row26a231n1 : Block 26 231 1 :=
  after_row 231 25 (by decide) s26a231u0

theorem s26a232u0 : After 26 232 0 25 :=
  after_end 232 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a232u0)

theorem row26a232n1 : Block 26 232 1 :=
  after_row 232 25 (by decide) s26a232u0

theorem s26a233u0 : After 26 233 0 25 :=
  after_end 233 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a233u0)

theorem row26a233n1 : Block 26 233 1 :=
  after_row 233 25 (by decide) s26a233u0

theorem row26a232n2 : Block 26 232 2 :=
  @merge 26 232 1 1 row26a232n1 row26a233n1

theorem row26a231n3 : Block 26 231 3 :=
  @merge 26 231 1 2 row26a231n1 row26a232n2

theorem row26a228n6 : Block 26 228 6 :=
  @merge 26 228 3 3 row26a228n3 row26a231n3

theorem row26a222n12 : Block 26 222 12 :=
  @merge 26 222 6 6 row26a222n6 row26a228n6

theorem row26a211n23 : Block 26 211 23 :=
  @merge 26 211 11 12 row26a211n11 row26a222n12

theorem row26a189n45 : Block 26 189 45 :=
  @merge 26 189 22 23 row26a189n22 row26a211n23

theorem s26a234u0 : After 26 234 0 25 :=
  after_end 234 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a234u0)

theorem row26a234n1 : Block 26 234 1 :=
  after_row 234 25 (by decide) s26a234u0

theorem s26a235u0 : After 26 235 0 25 :=
  after_end 235 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a235u0)

theorem row26a235n1 : Block 26 235 1 :=
  after_row 235 25 (by decide) s26a235u0

theorem row26a234n2 : Block 26 234 2 :=
  @merge 26 234 1 1 row26a234n1 row26a235n1

theorem s26a236u0 : After 26 236 0 25 :=
  after_end 236 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a236u0)

theorem row26a236n1 : Block 26 236 1 :=
  after_row 236 25 (by decide) s26a236u0

theorem s26a237u0 : After 26 237 0 25 :=
  after_end 237 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a237u0)

theorem row26a237n1 : Block 26 237 1 :=
  after_row 237 25 (by decide) s26a237u0

theorem s26a238u0 : After 26 238 0 25 :=
  after_end 238 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a238u0)

theorem row26a238n1 : Block 26 238 1 :=
  after_row 238 25 (by decide) s26a238u0

theorem row26a237n2 : Block 26 237 2 :=
  @merge 26 237 1 1 row26a237n1 row26a238n1

theorem row26a236n3 : Block 26 236 3 :=
  @merge 26 236 1 2 row26a236n1 row26a237n2

theorem row26a234n5 : Block 26 234 5 :=
  @merge 26 234 2 3 row26a234n2 row26a236n3

theorem s26a239u0 : After 26 239 0 25 :=
  after_end 239 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a239u0)

theorem row26a239n1 : Block 26 239 1 :=
  after_row 239 25 (by decide) s26a239u0

theorem s26a240u0 : After 26 240 0 25 :=
  after_end 240 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a240u0)

theorem row26a240n1 : Block 26 240 1 :=
  after_row 240 25 (by decide) s26a240u0

theorem s26a241u0 : After 26 241 0 25 :=
  after_end 241 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a241u0)

theorem row26a241n1 : Block 26 241 1 :=
  after_row 241 25 (by decide) s26a241u0

theorem row26a240n2 : Block 26 240 2 :=
  @merge 26 240 1 1 row26a240n1 row26a241n1

theorem row26a239n3 : Block 26 239 3 :=
  @merge 26 239 1 2 row26a239n1 row26a240n2

theorem s26a242u0 : After 26 242 0 25 :=
  after_end 242 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a242u0)

theorem row26a242n1 : Block 26 242 1 :=
  after_row 242 25 (by decide) s26a242u0

theorem s26a243u0 : After 26 243 0 25 :=
  after_end 243 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a243u0)

theorem row26a243n1 : Block 26 243 1 :=
  after_row 243 25 (by decide) s26a243u0

theorem s26a244u0 : After 26 244 0 25 :=
  after_end 244 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a244u0)

theorem row26a244n1 : Block 26 244 1 :=
  after_row 244 25 (by decide) s26a244u0

theorem row26a243n2 : Block 26 243 2 :=
  @merge 26 243 1 1 row26a243n1 row26a244n1

theorem row26a242n3 : Block 26 242 3 :=
  @merge 26 242 1 2 row26a242n1 row26a243n2

theorem row26a239n6 : Block 26 239 6 :=
  @merge 26 239 3 3 row26a239n3 row26a242n3

theorem row26a234n11 : Block 26 234 11 :=
  @merge 26 234 5 6 row26a234n5 row26a239n6

theorem s26a245u0 : After 26 245 0 25 :=
  after_end 245 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a245u0)

theorem row26a245n1 : Block 26 245 1 :=
  after_row 245 25 (by decide) s26a245u0

theorem s26a246u0 : After 26 246 0 25 :=
  after_end 246 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a246u0)

theorem row26a246n1 : Block 26 246 1 :=
  after_row 246 25 (by decide) s26a246u0

theorem row26a245n2 : Block 26 245 2 :=
  @merge 26 245 1 1 row26a245n1 row26a246n1

theorem s26a247u0 : After 26 247 0 25 :=
  after_end 247 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a247u0)

theorem row26a247n1 : Block 26 247 1 :=
  after_row 247 25 (by decide) s26a247u0

theorem s26a248u0 : After 26 248 0 25 :=
  after_end 248 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a248u0)

theorem row26a248n1 : Block 26 248 1 :=
  after_row 248 25 (by decide) s26a248u0

theorem s26a249u0 : After 26 249 0 25 :=
  after_end 249 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a249u0)

theorem row26a249n1 : Block 26 249 1 :=
  after_row 249 25 (by decide) s26a249u0

theorem row26a248n2 : Block 26 248 2 :=
  @merge 26 248 1 1 row26a248n1 row26a249n1

theorem row26a247n3 : Block 26 247 3 :=
  @merge 26 247 1 2 row26a247n1 row26a248n2

theorem row26a245n5 : Block 26 245 5 :=
  @merge 26 245 2 3 row26a245n2 row26a247n3

theorem s26a250u0 : After 26 250 0 25 :=
  after_end 250 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a250u0)

theorem row26a250n1 : Block 26 250 1 :=
  after_row 250 25 (by decide) s26a250u0

theorem s26a251u0 : After 26 251 0 25 :=
  after_end 251 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a251u0)

theorem row26a251n1 : Block 26 251 1 :=
  after_row 251 25 (by decide) s26a251u0

theorem s26a252u0 : After 26 252 0 25 :=
  after_end 252 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a252u0)

theorem row26a252n1 : Block 26 252 1 :=
  after_row 252 25 (by decide) s26a252u0

theorem row26a251n2 : Block 26 251 2 :=
  @merge 26 251 1 1 row26a251n1 row26a252n1

theorem row26a250n3 : Block 26 250 3 :=
  @merge 26 250 1 2 row26a250n1 row26a251n2

theorem s26a253u0 : After 26 253 0 25 :=
  after_end 253 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a253u0)

theorem row26a253n1 : Block 26 253 1 :=
  after_row 253 25 (by decide) s26a253u0

theorem s26a254u0 : After 26 254 0 25 :=
  after_end 254 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a254u0)

theorem row26a254n1 : Block 26 254 1 :=
  after_row 254 25 (by decide) s26a254u0

theorem s26a255u0 : After 26 255 0 25 :=
  after_end 255 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a255u0)

theorem row26a255n1 : Block 26 255 1 :=
  after_row 255 25 (by decide) s26a255u0

theorem row26a254n2 : Block 26 254 2 :=
  @merge 26 254 1 1 row26a254n1 row26a255n1

theorem row26a253n3 : Block 26 253 3 :=
  @merge 26 253 1 2 row26a253n1 row26a254n2

theorem row26a250n6 : Block 26 250 6 :=
  @merge 26 250 3 3 row26a250n3 row26a253n3

theorem row26a245n11 : Block 26 245 11 :=
  @merge 26 245 5 6 row26a245n5 row26a250n6

theorem row26a234n22 : Block 26 234 22 :=
  @merge 26 234 11 11 row26a234n11 row26a245n11

theorem s26a256u0 : After 26 256 0 25 :=
  after_end 256 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a256u0)

theorem row26a256n1 : Block 26 256 1 :=
  after_row 256 25 (by decide) s26a256u0

theorem s26a257u0 : After 26 257 0 25 :=
  after_end 257 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a257u0)

theorem row26a257n1 : Block 26 257 1 :=
  after_row 257 25 (by decide) s26a257u0

theorem row26a256n2 : Block 26 256 2 :=
  @merge 26 256 1 1 row26a256n1 row26a257n1

theorem s26a258u0 : After 26 258 0 25 :=
  after_end 258 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a258u0)

theorem row26a258n1 : Block 26 258 1 :=
  after_row 258 25 (by decide) s26a258u0

theorem s26a259u0 : After 26 259 0 25 :=
  after_end 259 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a259u0)

theorem row26a259n1 : Block 26 259 1 :=
  after_row 259 25 (by decide) s26a259u0

theorem s26a260u0 : After 26 260 0 25 :=
  after_end 260 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a260u0)

theorem row26a260n1 : Block 26 260 1 :=
  after_row 260 25 (by decide) s26a260u0

theorem row26a259n2 : Block 26 259 2 :=
  @merge 26 259 1 1 row26a259n1 row26a260n1

theorem row26a258n3 : Block 26 258 3 :=
  @merge 26 258 1 2 row26a258n1 row26a259n2

theorem row26a256n5 : Block 26 256 5 :=
  @merge 26 256 2 3 row26a256n2 row26a258n3

theorem s26a261u0 : After 26 261 0 25 :=
  after_end 261 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a261u0)

theorem row26a261n1 : Block 26 261 1 :=
  after_row 261 25 (by decide) s26a261u0

theorem s26a262u0 : After 26 262 0 25 :=
  after_end 262 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a262u0)

theorem row26a262n1 : Block 26 262 1 :=
  after_row 262 25 (by decide) s26a262u0

theorem s26a263u0 : After 26 263 0 25 :=
  after_end 263 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a263u0)

theorem row26a263n1 : Block 26 263 1 :=
  after_row 263 25 (by decide) s26a263u0

theorem row26a262n2 : Block 26 262 2 :=
  @merge 26 262 1 1 row26a262n1 row26a263n1

theorem row26a261n3 : Block 26 261 3 :=
  @merge 26 261 1 2 row26a261n1 row26a262n2

theorem s26a264u0 : After 26 264 0 25 :=
  after_end 264 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a264u0)

theorem row26a264n1 : Block 26 264 1 :=
  after_row 264 25 (by decide) s26a264u0

theorem s26a265u0 : After 26 265 0 25 :=
  after_end 265 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a265u0)

theorem row26a265n1 : Block 26 265 1 :=
  after_row 265 25 (by decide) s26a265u0

theorem s26a266u0 : After 26 266 0 25 :=
  after_end 266 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a266u0)

theorem row26a266n1 : Block 26 266 1 :=
  after_row 266 25 (by decide) s26a266u0

theorem row26a265n2 : Block 26 265 2 :=
  @merge 26 265 1 1 row26a265n1 row26a266n1

theorem row26a264n3 : Block 26 264 3 :=
  @merge 26 264 1 2 row26a264n1 row26a265n2

theorem row26a261n6 : Block 26 261 6 :=
  @merge 26 261 3 3 row26a261n3 row26a264n3

theorem row26a256n11 : Block 26 256 11 :=
  @merge 26 256 5 6 row26a256n5 row26a261n6

theorem s26a267u0 : After 26 267 0 25 :=
  after_end 267 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a267u0)

theorem row26a267n1 : Block 26 267 1 :=
  after_row 267 25 (by decide) s26a267u0

theorem s26a268u0 : After 26 268 0 25 :=
  after_end 268 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a268u0)

theorem row26a268n1 : Block 26 268 1 :=
  after_row 268 25 (by decide) s26a268u0

theorem s26a269u0 : After 26 269 0 25 :=
  after_end 269 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a269u0)

theorem row26a269n1 : Block 26 269 1 :=
  after_row 269 25 (by decide) s26a269u0

theorem row26a268n2 : Block 26 268 2 :=
  @merge 26 268 1 1 row26a268n1 row26a269n1

theorem row26a267n3 : Block 26 267 3 :=
  @merge 26 267 1 2 row26a267n1 row26a268n2

theorem s26a270u0 : After 26 270 0 25 :=
  after_end 270 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a270u0)

theorem row26a270n1 : Block 26 270 1 :=
  after_row 270 25 (by decide) s26a270u0

theorem s26a271u0 : After 26 271 0 25 :=
  after_end 271 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a271u0)

theorem row26a271n1 : Block 26 271 1 :=
  after_row 271 25 (by decide) s26a271u0

theorem s26a272u0 : After 26 272 0 25 :=
  after_end 272 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a272u0)

theorem row26a272n1 : Block 26 272 1 :=
  after_row 272 25 (by decide) s26a272u0

theorem row26a271n2 : Block 26 271 2 :=
  @merge 26 271 1 1 row26a271n1 row26a272n1

theorem row26a270n3 : Block 26 270 3 :=
  @merge 26 270 1 2 row26a270n1 row26a271n2

theorem row26a267n6 : Block 26 267 6 :=
  @merge 26 267 3 3 row26a267n3 row26a270n3

theorem s26a273u0 : After 26 273 0 25 :=
  after_end 273 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a273u0)

theorem row26a273n1 : Block 26 273 1 :=
  after_row 273 25 (by decide) s26a273u0

theorem s26a274u0 : After 26 274 0 25 :=
  after_end 274 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a274u0)

theorem row26a274n1 : Block 26 274 1 :=
  after_row 274 25 (by decide) s26a274u0

theorem s26a275u0 : After 26 275 0 25 :=
  after_end 275 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a275u0)

theorem row26a275n1 : Block 26 275 1 :=
  after_row 275 25 (by decide) s26a275u0

theorem row26a274n2 : Block 26 274 2 :=
  @merge 26 274 1 1 row26a274n1 row26a275n1

theorem row26a273n3 : Block 26 273 3 :=
  @merge 26 273 1 2 row26a273n1 row26a274n2

theorem s26a276u0 : After 26 276 0 25 :=
  after_end 276 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a276u0)

theorem row26a276n1 : Block 26 276 1 :=
  after_row 276 25 (by decide) s26a276u0

theorem s26a277u0 : After 26 277 0 25 :=
  after_end 277 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a277u0)

theorem row26a277n1 : Block 26 277 1 :=
  after_row 277 25 (by decide) s26a277u0

theorem s26a278u0 : After 26 278 0 25 :=
  after_end 278 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a278u0)

theorem row26a278n1 : Block 26 278 1 :=
  after_row 278 25 (by decide) s26a278u0

theorem row26a277n2 : Block 26 277 2 :=
  @merge 26 277 1 1 row26a277n1 row26a278n1

theorem row26a276n3 : Block 26 276 3 :=
  @merge 26 276 1 2 row26a276n1 row26a277n2

theorem row26a273n6 : Block 26 273 6 :=
  @merge 26 273 3 3 row26a273n3 row26a276n3

theorem row26a267n12 : Block 26 267 12 :=
  @merge 26 267 6 6 row26a267n6 row26a273n6

theorem row26a256n23 : Block 26 256 23 :=
  @merge 26 256 11 12 row26a256n11 row26a267n12

theorem row26a234n45 : Block 26 234 45 :=
  @merge 26 234 22 23 row26a234n22 row26a256n23

theorem s26a279u0 : After 26 279 0 25 :=
  after_end 279 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a279u0)

theorem row26a279n1 : Block 26 279 1 :=
  after_row 279 25 (by decide) s26a279u0

theorem s26a280u0 : After 26 280 0 25 :=
  after_end 280 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a280u0)

theorem row26a280n1 : Block 26 280 1 :=
  after_row 280 25 (by decide) s26a280u0

theorem row26a279n2 : Block 26 279 2 :=
  @merge 26 279 1 1 row26a279n1 row26a280n1

theorem s26a281u0 : After 26 281 0 25 :=
  after_end 281 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a281u0)

theorem row26a281n1 : Block 26 281 1 :=
  after_row 281 25 (by decide) s26a281u0

theorem s26a282u0 : After 26 282 0 25 :=
  after_end 282 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a282u0)

theorem row26a282n1 : Block 26 282 1 :=
  after_row 282 25 (by decide) s26a282u0

theorem s26a283u0 : After 26 283 0 25 :=
  after_end 283 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a283u0)

theorem row26a283n1 : Block 26 283 1 :=
  after_row 283 25 (by decide) s26a283u0

theorem row26a282n2 : Block 26 282 2 :=
  @merge 26 282 1 1 row26a282n1 row26a283n1

theorem row26a281n3 : Block 26 281 3 :=
  @merge 26 281 1 2 row26a281n1 row26a282n2

theorem row26a279n5 : Block 26 279 5 :=
  @merge 26 279 2 3 row26a279n2 row26a281n3

theorem s26a284u0 : After 26 284 0 25 :=
  after_end 284 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a284u0)

theorem row26a284n1 : Block 26 284 1 :=
  after_row 284 25 (by decide) s26a284u0

theorem s26a285u0 : After 26 285 0 25 :=
  after_end 285 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a285u0)

theorem row26a285n1 : Block 26 285 1 :=
  after_row 285 25 (by decide) s26a285u0

theorem s26a286u0 : After 26 286 0 25 :=
  after_end 286 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a286u0)

theorem row26a286n1 : Block 26 286 1 :=
  after_row 286 25 (by decide) s26a286u0

theorem row26a285n2 : Block 26 285 2 :=
  @merge 26 285 1 1 row26a285n1 row26a286n1

theorem row26a284n3 : Block 26 284 3 :=
  @merge 26 284 1 2 row26a284n1 row26a285n2

theorem s26a287u0 : After 26 287 0 25 :=
  after_end 287 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a287u0)

theorem row26a287n1 : Block 26 287 1 :=
  after_row 287 25 (by decide) s26a287u0

theorem s26a288u0 : After 26 288 0 25 :=
  after_end 288 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a288u0)

theorem row26a288n1 : Block 26 288 1 :=
  after_row 288 25 (by decide) s26a288u0

theorem s26a289u0 : After 26 289 0 25 :=
  after_end 289 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a289u0)

theorem row26a289n1 : Block 26 289 1 :=
  after_row 289 25 (by decide) s26a289u0

theorem row26a288n2 : Block 26 288 2 :=
  @merge 26 288 1 1 row26a288n1 row26a289n1

theorem row26a287n3 : Block 26 287 3 :=
  @merge 26 287 1 2 row26a287n1 row26a288n2

theorem row26a284n6 : Block 26 284 6 :=
  @merge 26 284 3 3 row26a284n3 row26a287n3

theorem row26a279n11 : Block 26 279 11 :=
  @merge 26 279 5 6 row26a279n5 row26a284n6

theorem s26a290u0 : After 26 290 0 25 :=
  after_end 290 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a290u0)

theorem row26a290n1 : Block 26 290 1 :=
  after_row 290 25 (by decide) s26a290u0

theorem s26a291u0 : After 26 291 0 25 :=
  after_end 291 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a291u0)

theorem row26a291n1 : Block 26 291 1 :=
  after_row 291 25 (by decide) s26a291u0

theorem row26a290n2 : Block 26 290 2 :=
  @merge 26 290 1 1 row26a290n1 row26a291n1

theorem s26a292u0 : After 26 292 0 25 :=
  after_end 292 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a292u0)

theorem row26a292n1 : Block 26 292 1 :=
  after_row 292 25 (by decide) s26a292u0

theorem s26a293u0 : After 26 293 0 25 :=
  after_end 293 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a293u0)

theorem row26a293n1 : Block 26 293 1 :=
  after_row 293 25 (by decide) s26a293u0

theorem s26a294u0 : After 26 294 0 25 :=
  after_end 294 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a294u0)

theorem row26a294n1 : Block 26 294 1 :=
  after_row 294 25 (by decide) s26a294u0

theorem row26a293n2 : Block 26 293 2 :=
  @merge 26 293 1 1 row26a293n1 row26a294n1

theorem row26a292n3 : Block 26 292 3 :=
  @merge 26 292 1 2 row26a292n1 row26a293n2

theorem row26a290n5 : Block 26 290 5 :=
  @merge 26 290 2 3 row26a290n2 row26a292n3

theorem s26a295u0 : After 26 295 0 25 :=
  after_end 295 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a295u0)

theorem row26a295n1 : Block 26 295 1 :=
  after_row 295 25 (by decide) s26a295u0

theorem s26a296u0 : After 26 296 0 25 :=
  after_end 296 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a296u0)

theorem row26a296n1 : Block 26 296 1 :=
  after_row 296 25 (by decide) s26a296u0

theorem s26a297u0 : After 26 297 0 25 :=
  after_end 297 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a297u0)

theorem row26a297n1 : Block 26 297 1 :=
  after_row 297 25 (by decide) s26a297u0

theorem row26a296n2 : Block 26 296 2 :=
  @merge 26 296 1 1 row26a296n1 row26a297n1

theorem row26a295n3 : Block 26 295 3 :=
  @merge 26 295 1 2 row26a295n1 row26a296n2

theorem s26a298u0 : After 26 298 0 25 :=
  after_end 298 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a298u0)

theorem row26a298n1 : Block 26 298 1 :=
  after_row 298 25 (by decide) s26a298u0

theorem s26a299u0 : After 26 299 0 25 :=
  after_end 299 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a299u0)

theorem row26a299n1 : Block 26 299 1 :=
  after_row 299 25 (by decide) s26a299u0

theorem s26a300u0 : After 26 300 0 25 :=
  after_end 300 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a300u0)

theorem row26a300n1 : Block 26 300 1 :=
  after_row 300 25 (by decide) s26a300u0

theorem row26a299n2 : Block 26 299 2 :=
  @merge 26 299 1 1 row26a299n1 row26a300n1

theorem row26a298n3 : Block 26 298 3 :=
  @merge 26 298 1 2 row26a298n1 row26a299n2

theorem row26a295n6 : Block 26 295 6 :=
  @merge 26 295 3 3 row26a295n3 row26a298n3

theorem row26a290n11 : Block 26 290 11 :=
  @merge 26 290 5 6 row26a290n5 row26a295n6

theorem row26a279n22 : Block 26 279 22 :=
  @merge 26 279 11 11 row26a279n11 row26a290n11

theorem s26a301u0 : After 26 301 0 25 :=
  after_end 301 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a301u0)

theorem row26a301n1 : Block 26 301 1 :=
  after_row 301 25 (by decide) s26a301u0

theorem s26a302u0 : After 26 302 0 25 :=
  after_end 302 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a302u0)

theorem row26a302n1 : Block 26 302 1 :=
  after_row 302 25 (by decide) s26a302u0

theorem row26a301n2 : Block 26 301 2 :=
  @merge 26 301 1 1 row26a301n1 row26a302n1

theorem s26a303u0 : After 26 303 0 25 :=
  after_end 303 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a303u0)

theorem row26a303n1 : Block 26 303 1 :=
  after_row 303 25 (by decide) s26a303u0

theorem s26a304u0 : After 26 304 0 25 :=
  after_end 304 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a304u0)

theorem row26a304n1 : Block 26 304 1 :=
  after_row 304 25 (by decide) s26a304u0

theorem s26a305u0 : After 26 305 0 25 :=
  after_end 305 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a305u0)

theorem row26a305n1 : Block 26 305 1 :=
  after_row 305 25 (by decide) s26a305u0

theorem row26a304n2 : Block 26 304 2 :=
  @merge 26 304 1 1 row26a304n1 row26a305n1

theorem row26a303n3 : Block 26 303 3 :=
  @merge 26 303 1 2 row26a303n1 row26a304n2

theorem row26a301n5 : Block 26 301 5 :=
  @merge 26 301 2 3 row26a301n2 row26a303n3

theorem s26a306u0 : After 26 306 0 25 :=
  after_end 306 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a306u0)

theorem row26a306n1 : Block 26 306 1 :=
  after_row 306 25 (by decide) s26a306u0

theorem s26a307u0 : After 26 307 0 25 :=
  after_end 307 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a307u0)

theorem row26a307n1 : Block 26 307 1 :=
  after_row 307 25 (by decide) s26a307u0

theorem s26a308u0 : After 26 308 0 25 :=
  after_end 308 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a308u0)

theorem row26a308n1 : Block 26 308 1 :=
  after_row 308 25 (by decide) s26a308u0

theorem row26a307n2 : Block 26 307 2 :=
  @merge 26 307 1 1 row26a307n1 row26a308n1

theorem row26a306n3 : Block 26 306 3 :=
  @merge 26 306 1 2 row26a306n1 row26a307n2

theorem s26a309u0 : After 26 309 0 25 :=
  after_end 309 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a309u0)

theorem row26a309n1 : Block 26 309 1 :=
  after_row 309 25 (by decide) s26a309u0

theorem s26a310u0 : After 26 310 0 25 :=
  after_end 310 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a310u0)

theorem row26a310n1 : Block 26 310 1 :=
  after_row 310 25 (by decide) s26a310u0

theorem s26a311u0 : After 26 311 0 25 :=
  after_end 311 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a311u0)

theorem row26a311n1 : Block 26 311 1 :=
  after_row 311 25 (by decide) s26a311u0

theorem row26a310n2 : Block 26 310 2 :=
  @merge 26 310 1 1 row26a310n1 row26a311n1

theorem row26a309n3 : Block 26 309 3 :=
  @merge 26 309 1 2 row26a309n1 row26a310n2

theorem row26a306n6 : Block 26 306 6 :=
  @merge 26 306 3 3 row26a306n3 row26a309n3

theorem row26a301n11 : Block 26 301 11 :=
  @merge 26 301 5 6 row26a301n5 row26a306n6

theorem s26a312u0 : After 26 312 0 25 :=
  after_end 312 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a312u0)

theorem row26a312n1 : Block 26 312 1 :=
  after_row 312 25 (by decide) s26a312u0

theorem s26a313u0 : After 26 313 0 25 :=
  after_end 313 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a313u0)

theorem row26a313n1 : Block 26 313 1 :=
  after_row 313 25 (by decide) s26a313u0

theorem s26a314u0 : After 26 314 0 25 :=
  after_end 314 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a314u0)

theorem row26a314n1 : Block 26 314 1 :=
  after_row 314 25 (by decide) s26a314u0

theorem row26a313n2 : Block 26 313 2 :=
  @merge 26 313 1 1 row26a313n1 row26a314n1

theorem row26a312n3 : Block 26 312 3 :=
  @merge 26 312 1 2 row26a312n1 row26a313n2

theorem s26a315u0 : After 26 315 0 25 :=
  after_end 315 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a315u0)

theorem row26a315n1 : Block 26 315 1 :=
  after_row 315 25 (by decide) s26a315u0

theorem s26a316u0 : After 26 316 0 25 :=
  after_end 316 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a316u0)

theorem row26a316n1 : Block 26 316 1 :=
  after_row 316 25 (by decide) s26a316u0

theorem s26a317u0 : After 26 317 0 25 :=
  after_end 317 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a317u0)

theorem row26a317n1 : Block 26 317 1 :=
  after_row 317 25 (by decide) s26a317u0

theorem row26a316n2 : Block 26 316 2 :=
  @merge 26 316 1 1 row26a316n1 row26a317n1

theorem row26a315n3 : Block 26 315 3 :=
  @merge 26 315 1 2 row26a315n1 row26a316n2

theorem row26a312n6 : Block 26 312 6 :=
  @merge 26 312 3 3 row26a312n3 row26a315n3

theorem s26a318u0 : After 26 318 0 25 :=
  after_end 318 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a318u0)

theorem row26a318n1 : Block 26 318 1 :=
  after_row 318 25 (by decide) s26a318u0

theorem s26a319u0 : After 26 319 0 25 :=
  after_end 319 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a319u0)

theorem row26a319n1 : Block 26 319 1 :=
  after_row 319 25 (by decide) s26a319u0

theorem s26a320u0 : After 26 320 0 25 :=
  after_end 320 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a320u0)

theorem row26a320n1 : Block 26 320 1 :=
  after_row 320 25 (by decide) s26a320u0

theorem row26a319n2 : Block 26 319 2 :=
  @merge 26 319 1 1 row26a319n1 row26a320n1

theorem row26a318n3 : Block 26 318 3 :=
  @merge 26 318 1 2 row26a318n1 row26a319n2

theorem s26a321u0 : After 26 321 0 25 :=
  after_end 321 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a321u0)

theorem row26a321n1 : Block 26 321 1 :=
  after_row 321 25 (by decide) s26a321u0

theorem s26a322u0 : After 26 322 0 25 :=
  after_end 322 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a322u0)

theorem row26a322n1 : Block 26 322 1 :=
  after_row 322 25 (by decide) s26a322u0

theorem s26a323u0 : After 26 323 0 25 :=
  after_end 323 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a323u0)

theorem row26a323n1 : Block 26 323 1 :=
  after_row 323 25 (by decide) s26a323u0

theorem row26a322n2 : Block 26 322 2 :=
  @merge 26 322 1 1 row26a322n1 row26a323n1

theorem row26a321n3 : Block 26 321 3 :=
  @merge 26 321 1 2 row26a321n1 row26a322n2

theorem row26a318n6 : Block 26 318 6 :=
  @merge 26 318 3 3 row26a318n3 row26a321n3

theorem row26a312n12 : Block 26 312 12 :=
  @merge 26 312 6 6 row26a312n6 row26a318n6

theorem row26a301n23 : Block 26 301 23 :=
  @merge 26 301 11 12 row26a301n11 row26a312n12

theorem row26a279n45 : Block 26 279 45 :=
  @merge 26 279 22 23 row26a279n22 row26a301n23

theorem s26a324u0 : After 26 324 0 25 :=
  after_end 324 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a324u0)

theorem row26a324n1 : Block 26 324 1 :=
  after_row 324 25 (by decide) s26a324u0

theorem s26a325u0 : After 26 325 0 25 :=
  after_end 325 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a325u0)

theorem row26a325n1 : Block 26 325 1 :=
  after_row 325 25 (by decide) s26a325u0

theorem row26a324n2 : Block 26 324 2 :=
  @merge 26 324 1 1 row26a324n1 row26a325n1

theorem s26a326u0 : After 26 326 0 25 :=
  after_end 326 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a326u0)

theorem row26a326n1 : Block 26 326 1 :=
  after_row 326 25 (by decide) s26a326u0

theorem s26a327u0 : After 26 327 0 25 :=
  after_end 327 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a327u0)

theorem row26a327n1 : Block 26 327 1 :=
  after_row 327 25 (by decide) s26a327u0

theorem s26a328u0 : After 26 328 0 25 :=
  after_end 328 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a328u0)

theorem row26a328n1 : Block 26 328 1 :=
  after_row 328 25 (by decide) s26a328u0

theorem row26a327n2 : Block 26 327 2 :=
  @merge 26 327 1 1 row26a327n1 row26a328n1

theorem row26a326n3 : Block 26 326 3 :=
  @merge 26 326 1 2 row26a326n1 row26a327n2

theorem row26a324n5 : Block 26 324 5 :=
  @merge 26 324 2 3 row26a324n2 row26a326n3

theorem s26a329u0 : After 26 329 0 25 :=
  after_end 329 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a329u0)

theorem row26a329n1 : Block 26 329 1 :=
  after_row 329 25 (by decide) s26a329u0

theorem s26a330u0 : After 26 330 0 25 :=
  after_end 330 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a330u0)

theorem row26a330n1 : Block 26 330 1 :=
  after_row 330 25 (by decide) s26a330u0

theorem row26a329n2 : Block 26 329 2 :=
  @merge 26 329 1 1 row26a329n1 row26a330n1

theorem s26a331u0 : After 26 331 0 25 :=
  after_end 331 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a331u0)

theorem row26a331n1 : Block 26 331 1 :=
  after_row 331 25 (by decide) s26a331u0

theorem s26a332u0 : After 26 332 0 25 :=
  after_end 332 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a332u0)

theorem row26a332n1 : Block 26 332 1 :=
  after_row 332 25 (by decide) s26a332u0

theorem s26a333u0 : After 26 333 0 25 :=
  after_end 333 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a333u0)

theorem row26a333n1 : Block 26 333 1 :=
  after_row 333 25 (by decide) s26a333u0

theorem row26a332n2 : Block 26 332 2 :=
  @merge 26 332 1 1 row26a332n1 row26a333n1

theorem row26a331n3 : Block 26 331 3 :=
  @merge 26 331 1 2 row26a331n1 row26a332n2

theorem row26a329n5 : Block 26 329 5 :=
  @merge 26 329 2 3 row26a329n2 row26a331n3

theorem row26a324n10 : Block 26 324 10 :=
  @merge 26 324 5 5 row26a324n5 row26a329n5

theorem s26a334u0 : After 26 334 0 25 :=
  after_end 334 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a334u0)

theorem row26a334n1 : Block 26 334 1 :=
  after_row 334 25 (by decide) s26a334u0

theorem s26a335u0 : After 26 335 0 25 :=
  after_end 335 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a335u0)

theorem row26a335n1 : Block 26 335 1 :=
  after_row 335 25 (by decide) s26a335u0

theorem row26a334n2 : Block 26 334 2 :=
  @merge 26 334 1 1 row26a334n1 row26a335n1

theorem s26a336u0 : After 26 336 0 25 :=
  after_end 336 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a336u0)

theorem row26a336n1 : Block 26 336 1 :=
  after_row 336 25 (by decide) s26a336u0

theorem s26a337u0 : After 26 337 0 25 :=
  after_end 337 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a337u0)

theorem row26a337n1 : Block 26 337 1 :=
  after_row 337 25 (by decide) s26a337u0

theorem s26a338u0 : After 26 338 0 25 :=
  after_end 338 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a338u0)

theorem row26a338n1 : Block 26 338 1 :=
  after_row 338 25 (by decide) s26a338u0

theorem row26a337n2 : Block 26 337 2 :=
  @merge 26 337 1 1 row26a337n1 row26a338n1

theorem row26a336n3 : Block 26 336 3 :=
  @merge 26 336 1 2 row26a336n1 row26a337n2

theorem row26a334n5 : Block 26 334 5 :=
  @merge 26 334 2 3 row26a334n2 row26a336n3

theorem s26a339u0 : After 26 339 0 25 :=
  after_end 339 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a339u0)

theorem row26a339n1 : Block 26 339 1 :=
  after_row 339 25 (by decide) s26a339u0

theorem s26a340u0 : After 26 340 0 25 :=
  after_end 340 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a340u0)

theorem row26a340n1 : Block 26 340 1 :=
  after_row 340 25 (by decide) s26a340u0

theorem row26a339n2 : Block 26 339 2 :=
  @merge 26 339 1 1 row26a339n1 row26a340n1

theorem s26a341u0 : After 26 341 0 25 :=
  after_end 341 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a341u0)

theorem row26a341n1 : Block 26 341 1 :=
  after_row 341 25 (by decide) s26a341u0

theorem s26a342u0 : After 26 342 0 25 :=
  after_end 342 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a342u0)

theorem row26a342n1 : Block 26 342 1 :=
  after_row 342 25 (by decide) s26a342u0

theorem s26a343u0 : After 26 343 0 25 :=
  after_end 343 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a343u0)

theorem row26a343n1 : Block 26 343 1 :=
  after_row 343 25 (by decide) s26a343u0

theorem row26a342n2 : Block 26 342 2 :=
  @merge 26 342 1 1 row26a342n1 row26a343n1

theorem row26a341n3 : Block 26 341 3 :=
  @merge 26 341 1 2 row26a341n1 row26a342n2

theorem row26a339n5 : Block 26 339 5 :=
  @merge 26 339 2 3 row26a339n2 row26a341n3

theorem row26a334n10 : Block 26 334 10 :=
  @merge 26 334 5 5 row26a334n5 row26a339n5

theorem row26a324n20 : Block 26 324 20 :=
  @merge 26 324 10 10 row26a324n10 row26a334n10

theorem s26a344u0 : After 26 344 0 25 :=
  after_end 344 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a344u0)

theorem row26a344n1 : Block 26 344 1 :=
  after_row 344 25 (by decide) s26a344u0

theorem s26a345u0 : After 26 345 0 25 :=
  after_end 345 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a345u0)

theorem row26a345n1 : Block 26 345 1 :=
  after_row 345 25 (by decide) s26a345u0

theorem row26a344n2 : Block 26 344 2 :=
  @merge 26 344 1 1 row26a344n1 row26a345n1

theorem s26a346u0 : After 26 346 0 25 :=
  after_end 346 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a346u0)

theorem row26a346n1 : Block 26 346 1 :=
  after_row 346 25 (by decide) s26a346u0

theorem s26a347u0 : After 26 347 0 25 :=
  after_end 347 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a347u0)

theorem row26a347n1 : Block 26 347 1 :=
  after_row 347 25 (by decide) s26a347u0

theorem s26a348u0 : After 26 348 0 25 :=
  after_end 348 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a348u0)

theorem row26a348n1 : Block 26 348 1 :=
  after_row 348 25 (by decide) s26a348u0

theorem row26a347n2 : Block 26 347 2 :=
  @merge 26 347 1 1 row26a347n1 row26a348n1

theorem row26a346n3 : Block 26 346 3 :=
  @merge 26 346 1 2 row26a346n1 row26a347n2

theorem row26a344n5 : Block 26 344 5 :=
  @merge 26 344 2 3 row26a344n2 row26a346n3

theorem s26a349u0 : After 26 349 0 25 :=
  after_end 349 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a349u0)

theorem row26a349n1 : Block 26 349 1 :=
  after_row 349 25 (by decide) s26a349u0

theorem s26a350u0 : After 26 350 0 25 :=
  after_end 350 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a350u0)

theorem row26a350n1 : Block 26 350 1 :=
  after_row 350 25 (by decide) s26a350u0

theorem row26a349n2 : Block 26 349 2 :=
  @merge 26 349 1 1 row26a349n1 row26a350n1

theorem s26a351u0 : After 26 351 0 25 :=
  after_end 351 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a351u0)

theorem row26a351n1 : Block 26 351 1 :=
  after_row 351 25 (by decide) s26a351u0

theorem s26a352u0 : After 26 352 0 25 :=
  after_end 352 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a352u0)

theorem row26a352n1 : Block 26 352 1 :=
  after_row 352 25 (by decide) s26a352u0

theorem s26a353u0 : After 26 353 0 25 :=
  after_end 353 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a353u0)

theorem row26a353n1 : Block 26 353 1 :=
  after_row 353 25 (by decide) s26a353u0

theorem row26a352n2 : Block 26 352 2 :=
  @merge 26 352 1 1 row26a352n1 row26a353n1

theorem row26a351n3 : Block 26 351 3 :=
  @merge 26 351 1 2 row26a351n1 row26a352n2

theorem row26a349n5 : Block 26 349 5 :=
  @merge 26 349 2 3 row26a349n2 row26a351n3

theorem row26a344n10 : Block 26 344 10 :=
  @merge 26 344 5 5 row26a344n5 row26a349n5

theorem s26a354u0 : After 26 354 0 25 :=
  after_end 354 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a354u0)

theorem row26a354n1 : Block 26 354 1 :=
  after_row 354 25 (by decide) s26a354u0

theorem s26a355u0 : After 26 355 0 25 :=
  after_end 355 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a355u0)

theorem row26a355n1 : Block 26 355 1 :=
  after_row 355 25 (by decide) s26a355u0

theorem row26a354n2 : Block 26 354 2 :=
  @merge 26 354 1 1 row26a354n1 row26a355n1

theorem s26a356u0 : After 26 356 0 25 :=
  after_end 356 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a356u0)

theorem row26a356n1 : Block 26 356 1 :=
  after_row 356 25 (by decide) s26a356u0

theorem s26a357u0 : After 26 357 0 25 :=
  after_end 357 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a357u0)

theorem row26a357n1 : Block 26 357 1 :=
  after_row 357 25 (by decide) s26a357u0

theorem s26a358u0 : After 26 358 0 25 :=
  after_end 358 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a358u0)

theorem row26a358n1 : Block 26 358 1 :=
  after_row 358 25 (by decide) s26a358u0

theorem row26a357n2 : Block 26 357 2 :=
  @merge 26 357 1 1 row26a357n1 row26a358n1

theorem row26a356n3 : Block 26 356 3 :=
  @merge 26 356 1 2 row26a356n1 row26a357n2

theorem row26a354n5 : Block 26 354 5 :=
  @merge 26 354 2 3 row26a354n2 row26a356n3

theorem s26a359u0 : After 26 359 0 25 :=
  after_end 359 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a359u0)

theorem row26a359n1 : Block 26 359 1 :=
  after_row 359 25 (by decide) s26a359u0

theorem s26a360u0 : After 26 360 0 25 :=
  after_end 360 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a360u0)

theorem row26a360n1 : Block 26 360 1 :=
  after_row 360 25 (by decide) s26a360u0

theorem s26a361u0 : After 26 361 0 25 :=
  after_end 361 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a361u0)

theorem row26a361n1 : Block 26 361 1 :=
  after_row 361 25 (by decide) s26a361u0

theorem row26a360n2 : Block 26 360 2 :=
  @merge 26 360 1 1 row26a360n1 row26a361n1

theorem row26a359n3 : Block 26 359 3 :=
  @merge 26 359 1 2 row26a359n1 row26a360n2

theorem s26a362u0 : After 26 362 0 25 :=
  after_end 362 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a362u0)

theorem row26a362n1 : Block 26 362 1 :=
  after_row 362 25 (by decide) s26a362u0

theorem s26a363u0 : After 26 363 0 25 :=
  after_end 363 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a363u0)

theorem row26a363n1 : Block 26 363 1 :=
  after_row 363 25 (by decide) s26a363u0

theorem s26a364u0 : After 26 364 0 25 :=
  after_end 364 0 25 (by decide) (by decide) (Light.liftFew Light.cs26a364u0)

theorem row26a364n1 : Block 26 364 1 :=
  after_row 364 25 (by decide) s26a364u0

theorem row26a363n2 : Block 26 363 2 :=
  @merge 26 363 1 1 row26a363n1 row26a364n1

theorem row26a362n3 : Block 26 362 3 :=
  @merge 26 362 1 2 row26a362n1 row26a363n2

theorem row26a359n6 : Block 26 359 6 :=
  @merge 26 359 3 3 row26a359n3 row26a362n3

theorem row26a354n11 : Block 26 354 11 :=
  @merge 26 354 5 6 row26a354n5 row26a359n6

theorem row26a344n21 : Block 26 344 21 :=
  @merge 26 344 10 11 row26a344n10 row26a354n11

theorem row26a324n41 : Block 26 324 41 :=
  @merge 26 324 20 21 row26a324n20 row26a344n21

theorem row26a99n90 : Block 26 99 90 :=
  @merge 26 99 45 45 row26a99n45 row26a144n45

theorem row26a54n135 : Block 26 54 135 :=
  @merge 26 54 45 90 row26a54n45 row26a99n90

theorem row26a189n90 : Block 26 189 90 :=
  @merge 26 189 45 45 row26a189n45 row26a234n45

theorem row26a279n86 : Block 26 279 86 :=
  @merge 26 279 45 41 row26a279n45 row26a324n41

theorem row26a189n176 : Block 26 189 176 :=
  @merge 26 189 90 86 row26a189n90 row26a279n86

theorem row26a54n311 : Block 26 54 311 :=
  @merge 26 54 135 176 row26a54n135 row26a189n176

theorem s27a56u0 : After 27 56 0 26 :=
  after_end 56 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a56u0)

theorem row27a56n1 : Block 27 56 1 :=
  after_row 56 26 (by decide) s27a56u0

theorem s27a57u0 : After 27 57 0 26 :=
  after_end 57 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a57u0)

theorem row27a57n1 : Block 27 57 1 :=
  after_row 57 26 (by decide) s27a57u0

theorem row27a56n2 : Block 27 56 2 :=
  @merge 27 56 1 1 row27a56n1 row27a57n1

theorem s27a58u0 : After 27 58 0 26 :=
  after_end 58 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a58u0)

theorem row27a58n1 : Block 27 58 1 :=
  after_row 58 26 (by decide) s27a58u0

theorem s27a59u0 : After 27 59 0 26 :=
  after_end 59 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a59u0)

theorem row27a59n1 : Block 27 59 1 :=
  after_row 59 26 (by decide) s27a59u0

theorem s27a60u0 : After 27 60 0 26 :=
  after_end 60 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a60u0)

theorem row27a60n1 : Block 27 60 1 :=
  after_row 60 26 (by decide) s27a60u0

theorem row27a59n2 : Block 27 59 2 :=
  @merge 27 59 1 1 row27a59n1 row27a60n1

theorem row27a58n3 : Block 27 58 3 :=
  @merge 27 58 1 2 row27a58n1 row27a59n2

theorem row27a56n5 : Block 27 56 5 :=
  @merge 27 56 2 3 row27a56n2 row27a58n3

theorem s27a61u0 : After 27 61 0 26 :=
  after_end 61 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a61u0)

theorem row27a61n1 : Block 27 61 1 :=
  after_row 61 26 (by decide) s27a61u0

theorem s27a62u0 : After 27 62 0 26 :=
  after_end 62 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a62u0)

theorem row27a62n1 : Block 27 62 1 :=
  after_row 62 26 (by decide) s27a62u0

theorem s27a63u0 : After 27 63 0 26 :=
  after_end 63 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a63u0)

theorem row27a63n1 : Block 27 63 1 :=
  after_row 63 26 (by decide) s27a63u0

theorem row27a62n2 : Block 27 62 2 :=
  @merge 27 62 1 1 row27a62n1 row27a63n1

theorem row27a61n3 : Block 27 61 3 :=
  @merge 27 61 1 2 row27a61n1 row27a62n2

theorem s27a64u0 : After 27 64 0 26 :=
  after_end 64 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a64u0)

theorem row27a64n1 : Block 27 64 1 :=
  after_row 64 26 (by decide) s27a64u0

theorem s27a65u0 : After 27 65 0 26 :=
  after_end 65 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a65u0)

theorem row27a65n1 : Block 27 65 1 :=
  after_row 65 26 (by decide) s27a65u0

theorem s27a66u0 : After 27 66 0 26 :=
  after_end 66 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a66u0)

theorem row27a66n1 : Block 27 66 1 :=
  after_row 66 26 (by decide) s27a66u0

theorem row27a65n2 : Block 27 65 2 :=
  @merge 27 65 1 1 row27a65n1 row27a66n1

theorem row27a64n3 : Block 27 64 3 :=
  @merge 27 64 1 2 row27a64n1 row27a65n2

theorem row27a61n6 : Block 27 61 6 :=
  @merge 27 61 3 3 row27a61n3 row27a64n3

theorem row27a56n11 : Block 27 56 11 :=
  @merge 27 56 5 6 row27a56n5 row27a61n6

theorem s27a67u0 : After 27 67 0 26 :=
  after_end 67 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a67u0)

theorem row27a67n1 : Block 27 67 1 :=
  after_row 67 26 (by decide) s27a67u0

theorem s27a68u0 : After 27 68 0 26 :=
  after_end 68 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a68u0)

theorem row27a68n1 : Block 27 68 1 :=
  after_row 68 26 (by decide) s27a68u0

theorem row27a67n2 : Block 27 67 2 :=
  @merge 27 67 1 1 row27a67n1 row27a68n1

theorem s27a69u0 : After 27 69 0 26 :=
  after_end 69 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a69u0)

theorem row27a69n1 : Block 27 69 1 :=
  after_row 69 26 (by decide) s27a69u0

theorem s27a70u0 : After 27 70 0 26 :=
  after_end 70 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a70u0)

theorem row27a70n1 : Block 27 70 1 :=
  after_row 70 26 (by decide) s27a70u0

theorem s27a71u0 : After 27 71 0 26 :=
  after_end 71 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a71u0)

theorem row27a71n1 : Block 27 71 1 :=
  after_row 71 26 (by decide) s27a71u0

theorem row27a70n2 : Block 27 70 2 :=
  @merge 27 70 1 1 row27a70n1 row27a71n1

theorem row27a69n3 : Block 27 69 3 :=
  @merge 27 69 1 2 row27a69n1 row27a70n2

theorem row27a67n5 : Block 27 67 5 :=
  @merge 27 67 2 3 row27a67n2 row27a69n3

theorem s27a72u0 : After 27 72 0 26 :=
  after_end 72 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a72u0)

theorem row27a72n1 : Block 27 72 1 :=
  after_row 72 26 (by decide) s27a72u0

theorem s27a73u0 : After 27 73 0 26 :=
  after_end 73 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a73u0)

theorem row27a73n1 : Block 27 73 1 :=
  after_row 73 26 (by decide) s27a73u0

theorem s27a74u0 : After 27 74 0 26 :=
  after_end 74 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a74u0)

theorem row27a74n1 : Block 27 74 1 :=
  after_row 74 26 (by decide) s27a74u0

theorem row27a73n2 : Block 27 73 2 :=
  @merge 27 73 1 1 row27a73n1 row27a74n1

theorem row27a72n3 : Block 27 72 3 :=
  @merge 27 72 1 2 row27a72n1 row27a73n2

theorem s27a75u0 : After 27 75 0 26 :=
  after_end 75 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a75u0)

theorem row27a75n1 : Block 27 75 1 :=
  after_row 75 26 (by decide) s27a75u0

theorem s27a76u0 : After 27 76 0 26 :=
  after_end 76 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a76u0)

theorem row27a76n1 : Block 27 76 1 :=
  after_row 76 26 (by decide) s27a76u0

theorem s27a77u0 : After 27 77 0 26 :=
  after_end 77 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a77u0)

theorem row27a77n1 : Block 27 77 1 :=
  after_row 77 26 (by decide) s27a77u0

theorem row27a76n2 : Block 27 76 2 :=
  @merge 27 76 1 1 row27a76n1 row27a77n1

theorem row27a75n3 : Block 27 75 3 :=
  @merge 27 75 1 2 row27a75n1 row27a76n2

theorem row27a72n6 : Block 27 72 6 :=
  @merge 27 72 3 3 row27a72n3 row27a75n3

theorem row27a67n11 : Block 27 67 11 :=
  @merge 27 67 5 6 row27a67n5 row27a72n6

theorem row27a56n22 : Block 27 56 22 :=
  @merge 27 56 11 11 row27a56n11 row27a67n11

theorem s27a78u0 : After 27 78 0 26 :=
  after_end 78 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a78u0)

theorem row27a78n1 : Block 27 78 1 :=
  after_row 78 26 (by decide) s27a78u0

theorem s27a79u0 : After 27 79 0 26 :=
  after_end 79 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a79u0)

theorem row27a79n1 : Block 27 79 1 :=
  after_row 79 26 (by decide) s27a79u0

theorem row27a78n2 : Block 27 78 2 :=
  @merge 27 78 1 1 row27a78n1 row27a79n1

theorem s27a80u0 : After 27 80 0 26 :=
  after_end 80 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a80u0)

theorem row27a80n1 : Block 27 80 1 :=
  after_row 80 26 (by decide) s27a80u0

theorem s27a81u0 : After 27 81 0 26 :=
  after_end 81 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a81u0)

theorem row27a81n1 : Block 27 81 1 :=
  after_row 81 26 (by decide) s27a81u0

theorem s27a82u0 : After 27 82 0 26 :=
  after_end 82 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a82u0)

theorem row27a82n1 : Block 27 82 1 :=
  after_row 82 26 (by decide) s27a82u0

theorem row27a81n2 : Block 27 81 2 :=
  @merge 27 81 1 1 row27a81n1 row27a82n1

theorem row27a80n3 : Block 27 80 3 :=
  @merge 27 80 1 2 row27a80n1 row27a81n2

theorem row27a78n5 : Block 27 78 5 :=
  @merge 27 78 2 3 row27a78n2 row27a80n3

theorem s27a83u0 : After 27 83 0 26 :=
  after_end 83 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a83u0)

theorem row27a83n1 : Block 27 83 1 :=
  after_row 83 26 (by decide) s27a83u0

theorem s27a84u0 : After 27 84 0 26 :=
  after_end 84 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a84u0)

theorem row27a84n1 : Block 27 84 1 :=
  after_row 84 26 (by decide) s27a84u0

theorem s27a85u0 : After 27 85 0 26 :=
  after_end 85 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a85u0)

theorem row27a85n1 : Block 27 85 1 :=
  after_row 85 26 (by decide) s27a85u0

theorem row27a84n2 : Block 27 84 2 :=
  @merge 27 84 1 1 row27a84n1 row27a85n1

theorem row27a83n3 : Block 27 83 3 :=
  @merge 27 83 1 2 row27a83n1 row27a84n2

theorem s27a86u0 : After 27 86 0 26 :=
  after_end 86 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a86u0)

theorem row27a86n1 : Block 27 86 1 :=
  after_row 86 26 (by decide) s27a86u0

theorem s27a87u0 : After 27 87 0 26 :=
  after_end 87 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a87u0)

theorem row27a87n1 : Block 27 87 1 :=
  after_row 87 26 (by decide) s27a87u0

theorem s27a88u0 : After 27 88 0 26 :=
  after_end 88 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a88u0)

theorem row27a88n1 : Block 27 88 1 :=
  after_row 88 26 (by decide) s27a88u0

theorem row27a87n2 : Block 27 87 2 :=
  @merge 27 87 1 1 row27a87n1 row27a88n1

theorem row27a86n3 : Block 27 86 3 :=
  @merge 27 86 1 2 row27a86n1 row27a87n2

theorem row27a83n6 : Block 27 83 6 :=
  @merge 27 83 3 3 row27a83n3 row27a86n3

theorem row27a78n11 : Block 27 78 11 :=
  @merge 27 78 5 6 row27a78n5 row27a83n6

theorem s27a89u0 : After 27 89 0 26 :=
  after_end 89 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a89u0)

theorem row27a89n1 : Block 27 89 1 :=
  after_row 89 26 (by decide) s27a89u0

theorem s27a90u0 : After 27 90 0 26 :=
  after_end 90 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a90u0)

theorem row27a90n1 : Block 27 90 1 :=
  after_row 90 26 (by decide) s27a90u0

theorem s27a91u0 : After 27 91 0 26 :=
  after_end 91 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a91u0)

theorem row27a91n1 : Block 27 91 1 :=
  after_row 91 26 (by decide) s27a91u0

theorem row27a90n2 : Block 27 90 2 :=
  @merge 27 90 1 1 row27a90n1 row27a91n1

theorem row27a89n3 : Block 27 89 3 :=
  @merge 27 89 1 2 row27a89n1 row27a90n2

theorem s27a92u0 : After 27 92 0 26 :=
  after_end 92 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a92u0)

theorem row27a92n1 : Block 27 92 1 :=
  after_row 92 26 (by decide) s27a92u0

theorem s27a93u0 : After 27 93 0 26 :=
  after_end 93 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a93u0)

theorem row27a93n1 : Block 27 93 1 :=
  after_row 93 26 (by decide) s27a93u0

theorem s27a94u0 : After 27 94 0 26 :=
  after_end 94 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a94u0)

theorem row27a94n1 : Block 27 94 1 :=
  after_row 94 26 (by decide) s27a94u0

theorem row27a93n2 : Block 27 93 2 :=
  @merge 27 93 1 1 row27a93n1 row27a94n1

theorem row27a92n3 : Block 27 92 3 :=
  @merge 27 92 1 2 row27a92n1 row27a93n2

theorem row27a89n6 : Block 27 89 6 :=
  @merge 27 89 3 3 row27a89n3 row27a92n3

theorem s27a95u0 : After 27 95 0 26 :=
  after_end 95 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a95u0)

theorem row27a95n1 : Block 27 95 1 :=
  after_row 95 26 (by decide) s27a95u0

theorem s27a96u0 : After 27 96 0 26 :=
  after_end 96 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a96u0)

theorem row27a96n1 : Block 27 96 1 :=
  after_row 96 26 (by decide) s27a96u0

theorem s27a97u0 : After 27 97 0 26 :=
  after_end 97 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a97u0)

theorem row27a97n1 : Block 27 97 1 :=
  after_row 97 26 (by decide) s27a97u0

theorem row27a96n2 : Block 27 96 2 :=
  @merge 27 96 1 1 row27a96n1 row27a97n1

theorem row27a95n3 : Block 27 95 3 :=
  @merge 27 95 1 2 row27a95n1 row27a96n2

theorem s27a98u0 : After 27 98 0 26 :=
  after_end 98 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a98u0)

theorem row27a98n1 : Block 27 98 1 :=
  after_row 98 26 (by decide) s27a98u0

theorem s27a99u0 : After 27 99 0 26 :=
  after_end 99 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a99u0)

theorem row27a99n1 : Block 27 99 1 :=
  after_row 99 26 (by decide) s27a99u0

theorem s27a100u0 : After 27 100 0 26 :=
  after_end 100 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a100u0)

theorem row27a100n1 : Block 27 100 1 :=
  after_row 100 26 (by decide) s27a100u0

theorem row27a99n2 : Block 27 99 2 :=
  @merge 27 99 1 1 row27a99n1 row27a100n1

theorem row27a98n3 : Block 27 98 3 :=
  @merge 27 98 1 2 row27a98n1 row27a99n2

theorem row27a95n6 : Block 27 95 6 :=
  @merge 27 95 3 3 row27a95n3 row27a98n3

theorem row27a89n12 : Block 27 89 12 :=
  @merge 27 89 6 6 row27a89n6 row27a95n6

theorem row27a78n23 : Block 27 78 23 :=
  @merge 27 78 11 12 row27a78n11 row27a89n12

theorem row27a56n45 : Block 27 56 45 :=
  @merge 27 56 22 23 row27a56n22 row27a78n23

theorem s27a101u0 : After 27 101 0 26 :=
  after_end 101 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a101u0)

theorem row27a101n1 : Block 27 101 1 :=
  after_row 101 26 (by decide) s27a101u0

theorem s27a102u0 : After 27 102 0 26 :=
  after_end 102 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a102u0)

theorem row27a102n1 : Block 27 102 1 :=
  after_row 102 26 (by decide) s27a102u0

theorem row27a101n2 : Block 27 101 2 :=
  @merge 27 101 1 1 row27a101n1 row27a102n1

theorem s27a103u0 : After 27 103 0 26 :=
  after_end 103 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a103u0)

theorem row27a103n1 : Block 27 103 1 :=
  after_row 103 26 (by decide) s27a103u0

theorem s27a104u0 : After 27 104 0 26 :=
  after_end 104 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a104u0)

theorem row27a104n1 : Block 27 104 1 :=
  after_row 104 26 (by decide) s27a104u0

theorem s27a105u0 : After 27 105 0 26 :=
  after_end 105 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a105u0)

theorem row27a105n1 : Block 27 105 1 :=
  after_row 105 26 (by decide) s27a105u0

theorem row27a104n2 : Block 27 104 2 :=
  @merge 27 104 1 1 row27a104n1 row27a105n1

theorem row27a103n3 : Block 27 103 3 :=
  @merge 27 103 1 2 row27a103n1 row27a104n2

theorem row27a101n5 : Block 27 101 5 :=
  @merge 27 101 2 3 row27a101n2 row27a103n3

theorem s27a106u0 : After 27 106 0 26 :=
  after_end 106 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a106u0)

theorem row27a106n1 : Block 27 106 1 :=
  after_row 106 26 (by decide) s27a106u0

theorem s27a107u0 : After 27 107 0 26 :=
  after_end 107 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a107u0)

theorem row27a107n1 : Block 27 107 1 :=
  after_row 107 26 (by decide) s27a107u0

theorem s27a108u0 : After 27 108 0 26 :=
  after_end 108 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a108u0)

theorem row27a108n1 : Block 27 108 1 :=
  after_row 108 26 (by decide) s27a108u0

theorem row27a107n2 : Block 27 107 2 :=
  @merge 27 107 1 1 row27a107n1 row27a108n1

theorem row27a106n3 : Block 27 106 3 :=
  @merge 27 106 1 2 row27a106n1 row27a107n2

theorem s27a109u0 : After 27 109 0 26 :=
  after_end 109 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a109u0)

theorem row27a109n1 : Block 27 109 1 :=
  after_row 109 26 (by decide) s27a109u0

theorem s27a110u0 : After 27 110 0 26 :=
  after_end 110 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a110u0)

theorem row27a110n1 : Block 27 110 1 :=
  after_row 110 26 (by decide) s27a110u0

theorem s27a111u0 : After 27 111 0 26 :=
  after_end 111 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a111u0)

theorem row27a111n1 : Block 27 111 1 :=
  after_row 111 26 (by decide) s27a111u0

theorem row27a110n2 : Block 27 110 2 :=
  @merge 27 110 1 1 row27a110n1 row27a111n1

theorem row27a109n3 : Block 27 109 3 :=
  @merge 27 109 1 2 row27a109n1 row27a110n2

theorem row27a106n6 : Block 27 106 6 :=
  @merge 27 106 3 3 row27a106n3 row27a109n3

theorem row27a101n11 : Block 27 101 11 :=
  @merge 27 101 5 6 row27a101n5 row27a106n6

theorem s27a112u0 : After 27 112 0 26 :=
  after_end 112 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a112u0)

theorem row27a112n1 : Block 27 112 1 :=
  after_row 112 26 (by decide) s27a112u0

theorem s27a113u0 : After 27 113 0 26 :=
  after_end 113 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a113u0)

theorem row27a113n1 : Block 27 113 1 :=
  after_row 113 26 (by decide) s27a113u0

theorem row27a112n2 : Block 27 112 2 :=
  @merge 27 112 1 1 row27a112n1 row27a113n1

theorem s27a114u0 : After 27 114 0 26 :=
  after_end 114 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a114u0)

theorem row27a114n1 : Block 27 114 1 :=
  after_row 114 26 (by decide) s27a114u0

theorem s27a115u0 : After 27 115 0 26 :=
  after_end 115 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a115u0)

theorem row27a115n1 : Block 27 115 1 :=
  after_row 115 26 (by decide) s27a115u0

theorem s27a116u0 : After 27 116 0 26 :=
  after_end 116 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a116u0)

theorem row27a116n1 : Block 27 116 1 :=
  after_row 116 26 (by decide) s27a116u0

theorem row27a115n2 : Block 27 115 2 :=
  @merge 27 115 1 1 row27a115n1 row27a116n1

theorem row27a114n3 : Block 27 114 3 :=
  @merge 27 114 1 2 row27a114n1 row27a115n2

theorem row27a112n5 : Block 27 112 5 :=
  @merge 27 112 2 3 row27a112n2 row27a114n3

theorem s27a117u0 : After 27 117 0 26 :=
  after_end 117 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a117u0)

theorem row27a117n1 : Block 27 117 1 :=
  after_row 117 26 (by decide) s27a117u0

theorem s27a118u0 : After 27 118 0 26 :=
  after_end 118 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a118u0)

theorem row27a118n1 : Block 27 118 1 :=
  after_row 118 26 (by decide) s27a118u0

theorem s27a119u0 : After 27 119 0 26 :=
  after_end 119 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a119u0)

theorem row27a119n1 : Block 27 119 1 :=
  after_row 119 26 (by decide) s27a119u0

theorem row27a118n2 : Block 27 118 2 :=
  @merge 27 118 1 1 row27a118n1 row27a119n1

theorem row27a117n3 : Block 27 117 3 :=
  @merge 27 117 1 2 row27a117n1 row27a118n2

theorem s27a120u0 : After 27 120 0 26 :=
  after_end 120 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a120u0)

theorem row27a120n1 : Block 27 120 1 :=
  after_row 120 26 (by decide) s27a120u0

theorem s27a121u0 : After 27 121 0 26 :=
  after_end 121 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a121u0)

theorem row27a121n1 : Block 27 121 1 :=
  after_row 121 26 (by decide) s27a121u0

theorem s27a122u0 : After 27 122 0 26 :=
  after_end 122 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a122u0)

theorem row27a122n1 : Block 27 122 1 :=
  after_row 122 26 (by decide) s27a122u0

theorem row27a121n2 : Block 27 121 2 :=
  @merge 27 121 1 1 row27a121n1 row27a122n1

theorem row27a120n3 : Block 27 120 3 :=
  @merge 27 120 1 2 row27a120n1 row27a121n2

theorem row27a117n6 : Block 27 117 6 :=
  @merge 27 117 3 3 row27a117n3 row27a120n3

theorem row27a112n11 : Block 27 112 11 :=
  @merge 27 112 5 6 row27a112n5 row27a117n6

theorem row27a101n22 : Block 27 101 22 :=
  @merge 27 101 11 11 row27a101n11 row27a112n11

theorem s27a123u0 : After 27 123 0 26 :=
  after_end 123 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a123u0)

theorem row27a123n1 : Block 27 123 1 :=
  after_row 123 26 (by decide) s27a123u0

theorem s27a124u0 : After 27 124 0 26 :=
  after_end 124 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a124u0)

theorem row27a124n1 : Block 27 124 1 :=
  after_row 124 26 (by decide) s27a124u0

theorem row27a123n2 : Block 27 123 2 :=
  @merge 27 123 1 1 row27a123n1 row27a124n1

theorem s27a125u0 : After 27 125 0 26 :=
  after_end 125 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a125u0)

theorem row27a125n1 : Block 27 125 1 :=
  after_row 125 26 (by decide) s27a125u0

theorem s27a126u0 : After 27 126 0 26 :=
  after_end 126 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a126u0)

theorem row27a126n1 : Block 27 126 1 :=
  after_row 126 26 (by decide) s27a126u0

theorem s27a127u0 : After 27 127 0 26 :=
  after_end 127 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a127u0)

theorem row27a127n1 : Block 27 127 1 :=
  after_row 127 26 (by decide) s27a127u0

theorem row27a126n2 : Block 27 126 2 :=
  @merge 27 126 1 1 row27a126n1 row27a127n1

theorem row27a125n3 : Block 27 125 3 :=
  @merge 27 125 1 2 row27a125n1 row27a126n2

theorem row27a123n5 : Block 27 123 5 :=
  @merge 27 123 2 3 row27a123n2 row27a125n3

theorem s27a128u0 : After 27 128 0 26 :=
  after_end 128 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a128u0)

theorem row27a128n1 : Block 27 128 1 :=
  after_row 128 26 (by decide) s27a128u0

theorem s27a129u0 : After 27 129 0 26 :=
  after_end 129 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a129u0)

theorem row27a129n1 : Block 27 129 1 :=
  after_row 129 26 (by decide) s27a129u0

theorem s27a130u0 : After 27 130 0 26 :=
  after_end 130 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a130u0)

theorem row27a130n1 : Block 27 130 1 :=
  after_row 130 26 (by decide) s27a130u0

theorem row27a129n2 : Block 27 129 2 :=
  @merge 27 129 1 1 row27a129n1 row27a130n1

theorem row27a128n3 : Block 27 128 3 :=
  @merge 27 128 1 2 row27a128n1 row27a129n2

theorem s27a131u0 : After 27 131 0 26 :=
  after_end 131 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a131u0)

theorem row27a131n1 : Block 27 131 1 :=
  after_row 131 26 (by decide) s27a131u0

theorem s27a132u0 : After 27 132 0 26 :=
  after_end 132 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a132u0)

theorem row27a132n1 : Block 27 132 1 :=
  after_row 132 26 (by decide) s27a132u0

theorem s27a133u0 : After 27 133 0 26 :=
  after_end 133 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a133u0)

theorem row27a133n1 : Block 27 133 1 :=
  after_row 133 26 (by decide) s27a133u0

theorem row27a132n2 : Block 27 132 2 :=
  @merge 27 132 1 1 row27a132n1 row27a133n1

theorem row27a131n3 : Block 27 131 3 :=
  @merge 27 131 1 2 row27a131n1 row27a132n2

theorem row27a128n6 : Block 27 128 6 :=
  @merge 27 128 3 3 row27a128n3 row27a131n3

theorem row27a123n11 : Block 27 123 11 :=
  @merge 27 123 5 6 row27a123n5 row27a128n6

theorem s27a134u0 : After 27 134 0 26 :=
  after_end 134 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a134u0)

theorem row27a134n1 : Block 27 134 1 :=
  after_row 134 26 (by decide) s27a134u0

theorem s27a135u0 : After 27 135 0 26 :=
  after_end 135 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a135u0)

theorem row27a135n1 : Block 27 135 1 :=
  after_row 135 26 (by decide) s27a135u0

theorem s27a136u0 : After 27 136 0 26 :=
  after_end 136 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a136u0)

theorem row27a136n1 : Block 27 136 1 :=
  after_row 136 26 (by decide) s27a136u0

theorem row27a135n2 : Block 27 135 2 :=
  @merge 27 135 1 1 row27a135n1 row27a136n1

theorem row27a134n3 : Block 27 134 3 :=
  @merge 27 134 1 2 row27a134n1 row27a135n2

theorem s27a137u0 : After 27 137 0 26 :=
  after_end 137 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a137u0)

theorem row27a137n1 : Block 27 137 1 :=
  after_row 137 26 (by decide) s27a137u0

theorem s27a138u0 : After 27 138 0 26 :=
  after_end 138 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a138u0)

theorem row27a138n1 : Block 27 138 1 :=
  after_row 138 26 (by decide) s27a138u0

theorem s27a139u0 : After 27 139 0 26 :=
  after_end 139 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a139u0)

theorem row27a139n1 : Block 27 139 1 :=
  after_row 139 26 (by decide) s27a139u0

theorem row27a138n2 : Block 27 138 2 :=
  @merge 27 138 1 1 row27a138n1 row27a139n1

theorem row27a137n3 : Block 27 137 3 :=
  @merge 27 137 1 2 row27a137n1 row27a138n2

theorem row27a134n6 : Block 27 134 6 :=
  @merge 27 134 3 3 row27a134n3 row27a137n3

theorem s27a140u0 : After 27 140 0 26 :=
  after_end 140 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a140u0)

theorem row27a140n1 : Block 27 140 1 :=
  after_row 140 26 (by decide) s27a140u0

theorem s27a141u0 : After 27 141 0 26 :=
  after_end 141 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a141u0)

theorem row27a141n1 : Block 27 141 1 :=
  after_row 141 26 (by decide) s27a141u0

theorem s27a142u0 : After 27 142 0 26 :=
  after_end 142 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a142u0)

theorem row27a142n1 : Block 27 142 1 :=
  after_row 142 26 (by decide) s27a142u0

theorem row27a141n2 : Block 27 141 2 :=
  @merge 27 141 1 1 row27a141n1 row27a142n1

theorem row27a140n3 : Block 27 140 3 :=
  @merge 27 140 1 2 row27a140n1 row27a141n2

theorem s27a143u0 : After 27 143 0 26 :=
  after_end 143 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a143u0)

theorem row27a143n1 : Block 27 143 1 :=
  after_row 143 26 (by decide) s27a143u0

theorem s27a144u0 : After 27 144 0 26 :=
  after_end 144 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a144u0)

theorem row27a144n1 : Block 27 144 1 :=
  after_row 144 26 (by decide) s27a144u0

theorem s27a145u0 : After 27 145 0 26 :=
  after_end 145 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a145u0)

theorem row27a145n1 : Block 27 145 1 :=
  after_row 145 26 (by decide) s27a145u0

theorem row27a144n2 : Block 27 144 2 :=
  @merge 27 144 1 1 row27a144n1 row27a145n1

theorem row27a143n3 : Block 27 143 3 :=
  @merge 27 143 1 2 row27a143n1 row27a144n2

theorem row27a140n6 : Block 27 140 6 :=
  @merge 27 140 3 3 row27a140n3 row27a143n3

theorem row27a134n12 : Block 27 134 12 :=
  @merge 27 134 6 6 row27a134n6 row27a140n6

theorem row27a123n23 : Block 27 123 23 :=
  @merge 27 123 11 12 row27a123n11 row27a134n12

theorem row27a101n45 : Block 27 101 45 :=
  @merge 27 101 22 23 row27a101n22 row27a123n23

theorem s27a146u0 : After 27 146 0 26 :=
  after_end 146 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a146u0)

theorem row27a146n1 : Block 27 146 1 :=
  after_row 146 26 (by decide) s27a146u0

theorem s27a147u0 : After 27 147 0 26 :=
  after_end 147 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a147u0)

theorem row27a147n1 : Block 27 147 1 :=
  after_row 147 26 (by decide) s27a147u0

theorem row27a146n2 : Block 27 146 2 :=
  @merge 27 146 1 1 row27a146n1 row27a147n1

theorem s27a148u0 : After 27 148 0 26 :=
  after_end 148 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a148u0)

theorem row27a148n1 : Block 27 148 1 :=
  after_row 148 26 (by decide) s27a148u0

theorem s27a149u0 : After 27 149 0 26 :=
  after_end 149 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a149u0)

theorem row27a149n1 : Block 27 149 1 :=
  after_row 149 26 (by decide) s27a149u0

theorem s27a150u0 : After 27 150 0 26 :=
  after_end 150 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a150u0)

theorem row27a150n1 : Block 27 150 1 :=
  after_row 150 26 (by decide) s27a150u0

theorem row27a149n2 : Block 27 149 2 :=
  @merge 27 149 1 1 row27a149n1 row27a150n1

theorem row27a148n3 : Block 27 148 3 :=
  @merge 27 148 1 2 row27a148n1 row27a149n2

theorem row27a146n5 : Block 27 146 5 :=
  @merge 27 146 2 3 row27a146n2 row27a148n3

theorem s27a151u0 : After 27 151 0 26 :=
  after_end 151 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a151u0)

theorem row27a151n1 : Block 27 151 1 :=
  after_row 151 26 (by decide) s27a151u0

theorem s27a152u0 : After 27 152 0 26 :=
  after_end 152 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a152u0)

theorem row27a152n1 : Block 27 152 1 :=
  after_row 152 26 (by decide) s27a152u0

theorem s27a153u0 : After 27 153 0 26 :=
  after_end 153 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a153u0)

theorem row27a153n1 : Block 27 153 1 :=
  after_row 153 26 (by decide) s27a153u0

theorem row27a152n2 : Block 27 152 2 :=
  @merge 27 152 1 1 row27a152n1 row27a153n1

theorem row27a151n3 : Block 27 151 3 :=
  @merge 27 151 1 2 row27a151n1 row27a152n2

theorem s27a154u0 : After 27 154 0 26 :=
  after_end 154 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a154u0)

theorem row27a154n1 : Block 27 154 1 :=
  after_row 154 26 (by decide) s27a154u0

theorem s27a155u0 : After 27 155 0 26 :=
  after_end 155 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a155u0)

theorem row27a155n1 : Block 27 155 1 :=
  after_row 155 26 (by decide) s27a155u0

theorem s27a156u0 : After 27 156 0 26 :=
  after_end 156 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a156u0)

theorem row27a156n1 : Block 27 156 1 :=
  after_row 156 26 (by decide) s27a156u0

theorem row27a155n2 : Block 27 155 2 :=
  @merge 27 155 1 1 row27a155n1 row27a156n1

theorem row27a154n3 : Block 27 154 3 :=
  @merge 27 154 1 2 row27a154n1 row27a155n2

theorem row27a151n6 : Block 27 151 6 :=
  @merge 27 151 3 3 row27a151n3 row27a154n3

theorem row27a146n11 : Block 27 146 11 :=
  @merge 27 146 5 6 row27a146n5 row27a151n6

theorem s27a157u0 : After 27 157 0 26 :=
  after_end 157 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a157u0)

theorem row27a157n1 : Block 27 157 1 :=
  after_row 157 26 (by decide) s27a157u0

theorem s27a158u0 : After 27 158 0 26 :=
  after_end 158 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a158u0)

theorem row27a158n1 : Block 27 158 1 :=
  after_row 158 26 (by decide) s27a158u0

theorem row27a157n2 : Block 27 157 2 :=
  @merge 27 157 1 1 row27a157n1 row27a158n1

theorem s27a159u0 : After 27 159 0 26 :=
  after_end 159 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a159u0)

theorem row27a159n1 : Block 27 159 1 :=
  after_row 159 26 (by decide) s27a159u0

theorem s27a160u0 : After 27 160 0 26 :=
  after_end 160 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a160u0)

theorem row27a160n1 : Block 27 160 1 :=
  after_row 160 26 (by decide) s27a160u0

theorem s27a161u0 : After 27 161 0 26 :=
  after_end 161 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a161u0)

theorem row27a161n1 : Block 27 161 1 :=
  after_row 161 26 (by decide) s27a161u0

theorem row27a160n2 : Block 27 160 2 :=
  @merge 27 160 1 1 row27a160n1 row27a161n1

theorem row27a159n3 : Block 27 159 3 :=
  @merge 27 159 1 2 row27a159n1 row27a160n2

theorem row27a157n5 : Block 27 157 5 :=
  @merge 27 157 2 3 row27a157n2 row27a159n3

theorem s27a162u0 : After 27 162 0 26 :=
  after_end 162 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a162u0)

theorem row27a162n1 : Block 27 162 1 :=
  after_row 162 26 (by decide) s27a162u0

theorem s27a163u0 : After 27 163 0 26 :=
  after_end 163 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a163u0)

theorem row27a163n1 : Block 27 163 1 :=
  after_row 163 26 (by decide) s27a163u0

theorem s27a164u0 : After 27 164 0 26 :=
  after_end 164 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a164u0)

theorem row27a164n1 : Block 27 164 1 :=
  after_row 164 26 (by decide) s27a164u0

theorem row27a163n2 : Block 27 163 2 :=
  @merge 27 163 1 1 row27a163n1 row27a164n1

theorem row27a162n3 : Block 27 162 3 :=
  @merge 27 162 1 2 row27a162n1 row27a163n2

theorem s27a165u0 : After 27 165 0 26 :=
  after_end 165 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a165u0)

theorem row27a165n1 : Block 27 165 1 :=
  after_row 165 26 (by decide) s27a165u0

theorem s27a166u0 : After 27 166 0 26 :=
  after_end 166 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a166u0)

theorem row27a166n1 : Block 27 166 1 :=
  after_row 166 26 (by decide) s27a166u0

theorem s27a167u0 : After 27 167 0 26 :=
  after_end 167 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a167u0)

theorem row27a167n1 : Block 27 167 1 :=
  after_row 167 26 (by decide) s27a167u0

theorem row27a166n2 : Block 27 166 2 :=
  @merge 27 166 1 1 row27a166n1 row27a167n1

theorem row27a165n3 : Block 27 165 3 :=
  @merge 27 165 1 2 row27a165n1 row27a166n2

theorem row27a162n6 : Block 27 162 6 :=
  @merge 27 162 3 3 row27a162n3 row27a165n3

theorem row27a157n11 : Block 27 157 11 :=
  @merge 27 157 5 6 row27a157n5 row27a162n6

theorem row27a146n22 : Block 27 146 22 :=
  @merge 27 146 11 11 row27a146n11 row27a157n11

theorem s27a168u0 : After 27 168 0 26 :=
  after_end 168 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a168u0)

theorem row27a168n1 : Block 27 168 1 :=
  after_row 168 26 (by decide) s27a168u0

theorem s27a169u0 : After 27 169 0 26 :=
  after_end 169 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a169u0)

theorem row27a169n1 : Block 27 169 1 :=
  after_row 169 26 (by decide) s27a169u0

theorem row27a168n2 : Block 27 168 2 :=
  @merge 27 168 1 1 row27a168n1 row27a169n1

theorem s27a170u0 : After 27 170 0 26 :=
  after_end 170 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a170u0)

theorem row27a170n1 : Block 27 170 1 :=
  after_row 170 26 (by decide) s27a170u0

theorem s27a171u0 : After 27 171 0 26 :=
  after_end 171 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a171u0)

theorem row27a171n1 : Block 27 171 1 :=
  after_row 171 26 (by decide) s27a171u0

theorem s27a172u0 : After 27 172 0 26 :=
  after_end 172 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a172u0)

theorem row27a172n1 : Block 27 172 1 :=
  after_row 172 26 (by decide) s27a172u0

theorem row27a171n2 : Block 27 171 2 :=
  @merge 27 171 1 1 row27a171n1 row27a172n1

theorem row27a170n3 : Block 27 170 3 :=
  @merge 27 170 1 2 row27a170n1 row27a171n2

theorem row27a168n5 : Block 27 168 5 :=
  @merge 27 168 2 3 row27a168n2 row27a170n3

theorem s27a173u0 : After 27 173 0 26 :=
  after_end 173 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a173u0)

theorem row27a173n1 : Block 27 173 1 :=
  after_row 173 26 (by decide) s27a173u0

theorem s27a174u0 : After 27 174 0 26 :=
  after_end 174 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a174u0)

theorem row27a174n1 : Block 27 174 1 :=
  after_row 174 26 (by decide) s27a174u0

theorem s27a175u0 : After 27 175 0 26 :=
  after_end 175 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a175u0)

theorem row27a175n1 : Block 27 175 1 :=
  after_row 175 26 (by decide) s27a175u0

theorem row27a174n2 : Block 27 174 2 :=
  @merge 27 174 1 1 row27a174n1 row27a175n1

theorem row27a173n3 : Block 27 173 3 :=
  @merge 27 173 1 2 row27a173n1 row27a174n2

theorem s27a176u0 : After 27 176 0 26 :=
  after_end 176 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a176u0)

theorem row27a176n1 : Block 27 176 1 :=
  after_row 176 26 (by decide) s27a176u0

theorem s27a177u0 : After 27 177 0 26 :=
  after_end 177 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a177u0)

theorem row27a177n1 : Block 27 177 1 :=
  after_row 177 26 (by decide) s27a177u0

theorem s27a178u0 : After 27 178 0 26 :=
  after_end 178 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a178u0)

theorem row27a178n1 : Block 27 178 1 :=
  after_row 178 26 (by decide) s27a178u0

theorem row27a177n2 : Block 27 177 2 :=
  @merge 27 177 1 1 row27a177n1 row27a178n1

theorem row27a176n3 : Block 27 176 3 :=
  @merge 27 176 1 2 row27a176n1 row27a177n2

theorem row27a173n6 : Block 27 173 6 :=
  @merge 27 173 3 3 row27a173n3 row27a176n3

theorem row27a168n11 : Block 27 168 11 :=
  @merge 27 168 5 6 row27a168n5 row27a173n6

theorem s27a179u0 : After 27 179 0 26 :=
  after_end 179 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a179u0)

theorem row27a179n1 : Block 27 179 1 :=
  after_row 179 26 (by decide) s27a179u0

theorem s27a180u0 : After 27 180 0 26 :=
  after_end 180 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a180u0)

theorem row27a180n1 : Block 27 180 1 :=
  after_row 180 26 (by decide) s27a180u0

theorem s27a181u0 : After 27 181 0 26 :=
  after_end 181 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a181u0)

theorem row27a181n1 : Block 27 181 1 :=
  after_row 181 26 (by decide) s27a181u0

theorem row27a180n2 : Block 27 180 2 :=
  @merge 27 180 1 1 row27a180n1 row27a181n1

theorem row27a179n3 : Block 27 179 3 :=
  @merge 27 179 1 2 row27a179n1 row27a180n2

theorem s27a182u0 : After 27 182 0 26 :=
  after_end 182 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a182u0)

theorem row27a182n1 : Block 27 182 1 :=
  after_row 182 26 (by decide) s27a182u0

theorem s27a183u0 : After 27 183 0 26 :=
  after_end 183 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a183u0)

theorem row27a183n1 : Block 27 183 1 :=
  after_row 183 26 (by decide) s27a183u0

theorem s27a184u0 : After 27 184 0 26 :=
  after_end 184 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a184u0)

theorem row27a184n1 : Block 27 184 1 :=
  after_row 184 26 (by decide) s27a184u0

theorem row27a183n2 : Block 27 183 2 :=
  @merge 27 183 1 1 row27a183n1 row27a184n1

theorem row27a182n3 : Block 27 182 3 :=
  @merge 27 182 1 2 row27a182n1 row27a183n2

theorem row27a179n6 : Block 27 179 6 :=
  @merge 27 179 3 3 row27a179n3 row27a182n3

theorem s27a185u0 : After 27 185 0 26 :=
  after_end 185 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a185u0)

theorem row27a185n1 : Block 27 185 1 :=
  after_row 185 26 (by decide) s27a185u0

theorem s27a186u0 : After 27 186 0 26 :=
  after_end 186 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a186u0)

theorem row27a186n1 : Block 27 186 1 :=
  after_row 186 26 (by decide) s27a186u0

theorem s27a187u0 : After 27 187 0 26 :=
  after_end 187 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a187u0)

theorem row27a187n1 : Block 27 187 1 :=
  after_row 187 26 (by decide) s27a187u0

theorem row27a186n2 : Block 27 186 2 :=
  @merge 27 186 1 1 row27a186n1 row27a187n1

theorem row27a185n3 : Block 27 185 3 :=
  @merge 27 185 1 2 row27a185n1 row27a186n2

theorem s27a188u0 : After 27 188 0 26 :=
  after_end 188 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a188u0)

theorem row27a188n1 : Block 27 188 1 :=
  after_row 188 26 (by decide) s27a188u0

theorem s27a189u0 : After 27 189 0 26 :=
  after_end 189 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a189u0)

theorem row27a189n1 : Block 27 189 1 :=
  after_row 189 26 (by decide) s27a189u0

theorem s27a190u0 : After 27 190 0 26 :=
  after_end 190 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a190u0)

theorem row27a190n1 : Block 27 190 1 :=
  after_row 190 26 (by decide) s27a190u0

theorem row27a189n2 : Block 27 189 2 :=
  @merge 27 189 1 1 row27a189n1 row27a190n1

theorem row27a188n3 : Block 27 188 3 :=
  @merge 27 188 1 2 row27a188n1 row27a189n2

theorem row27a185n6 : Block 27 185 6 :=
  @merge 27 185 3 3 row27a185n3 row27a188n3

theorem row27a179n12 : Block 27 179 12 :=
  @merge 27 179 6 6 row27a179n6 row27a185n6

theorem row27a168n23 : Block 27 168 23 :=
  @merge 27 168 11 12 row27a168n11 row27a179n12

theorem row27a146n45 : Block 27 146 45 :=
  @merge 27 146 22 23 row27a146n22 row27a168n23

theorem s27a191u0 : After 27 191 0 26 :=
  after_end 191 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a191u0)

theorem row27a191n1 : Block 27 191 1 :=
  after_row 191 26 (by decide) s27a191u0

theorem s27a192u0 : After 27 192 0 26 :=
  after_end 192 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a192u0)

theorem row27a192n1 : Block 27 192 1 :=
  after_row 192 26 (by decide) s27a192u0

theorem row27a191n2 : Block 27 191 2 :=
  @merge 27 191 1 1 row27a191n1 row27a192n1

theorem s27a193u0 : After 27 193 0 26 :=
  after_end 193 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a193u0)

theorem row27a193n1 : Block 27 193 1 :=
  after_row 193 26 (by decide) s27a193u0

theorem s27a194u0 : After 27 194 0 26 :=
  after_end 194 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a194u0)

theorem row27a194n1 : Block 27 194 1 :=
  after_row 194 26 (by decide) s27a194u0

theorem s27a195u0 : After 27 195 0 26 :=
  after_end 195 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a195u0)

theorem row27a195n1 : Block 27 195 1 :=
  after_row 195 26 (by decide) s27a195u0

theorem row27a194n2 : Block 27 194 2 :=
  @merge 27 194 1 1 row27a194n1 row27a195n1

theorem row27a193n3 : Block 27 193 3 :=
  @merge 27 193 1 2 row27a193n1 row27a194n2

theorem row27a191n5 : Block 27 191 5 :=
  @merge 27 191 2 3 row27a191n2 row27a193n3

theorem s27a196u0 : After 27 196 0 26 :=
  after_end 196 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a196u0)

theorem row27a196n1 : Block 27 196 1 :=
  after_row 196 26 (by decide) s27a196u0

theorem s27a197u0 : After 27 197 0 26 :=
  after_end 197 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a197u0)

theorem row27a197n1 : Block 27 197 1 :=
  after_row 197 26 (by decide) s27a197u0

theorem s27a198u0 : After 27 198 0 26 :=
  after_end 198 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a198u0)

theorem row27a198n1 : Block 27 198 1 :=
  after_row 198 26 (by decide) s27a198u0

theorem row27a197n2 : Block 27 197 2 :=
  @merge 27 197 1 1 row27a197n1 row27a198n1

theorem row27a196n3 : Block 27 196 3 :=
  @merge 27 196 1 2 row27a196n1 row27a197n2

theorem s27a199u0 : After 27 199 0 26 :=
  after_end 199 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a199u0)

theorem row27a199n1 : Block 27 199 1 :=
  after_row 199 26 (by decide) s27a199u0

theorem s27a200u0 : After 27 200 0 26 :=
  after_end 200 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a200u0)

theorem row27a200n1 : Block 27 200 1 :=
  after_row 200 26 (by decide) s27a200u0

theorem s27a201u0 : After 27 201 0 26 :=
  after_end 201 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a201u0)

theorem row27a201n1 : Block 27 201 1 :=
  after_row 201 26 (by decide) s27a201u0

theorem row27a200n2 : Block 27 200 2 :=
  @merge 27 200 1 1 row27a200n1 row27a201n1

theorem row27a199n3 : Block 27 199 3 :=
  @merge 27 199 1 2 row27a199n1 row27a200n2

theorem row27a196n6 : Block 27 196 6 :=
  @merge 27 196 3 3 row27a196n3 row27a199n3

theorem row27a191n11 : Block 27 191 11 :=
  @merge 27 191 5 6 row27a191n5 row27a196n6

theorem s27a202u0 : After 27 202 0 26 :=
  after_end 202 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a202u0)

theorem row27a202n1 : Block 27 202 1 :=
  after_row 202 26 (by decide) s27a202u0

theorem s27a203u0 : After 27 203 0 26 :=
  after_end 203 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a203u0)

theorem row27a203n1 : Block 27 203 1 :=
  after_row 203 26 (by decide) s27a203u0

theorem row27a202n2 : Block 27 202 2 :=
  @merge 27 202 1 1 row27a202n1 row27a203n1

theorem s27a204u0 : After 27 204 0 26 :=
  after_end 204 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a204u0)

theorem row27a204n1 : Block 27 204 1 :=
  after_row 204 26 (by decide) s27a204u0

theorem s27a205u0 : After 27 205 0 26 :=
  after_end 205 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a205u0)

theorem row27a205n1 : Block 27 205 1 :=
  after_row 205 26 (by decide) s27a205u0

theorem s27a206u0 : After 27 206 0 26 :=
  after_end 206 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a206u0)

theorem row27a206n1 : Block 27 206 1 :=
  after_row 206 26 (by decide) s27a206u0

theorem row27a205n2 : Block 27 205 2 :=
  @merge 27 205 1 1 row27a205n1 row27a206n1

theorem row27a204n3 : Block 27 204 3 :=
  @merge 27 204 1 2 row27a204n1 row27a205n2

theorem row27a202n5 : Block 27 202 5 :=
  @merge 27 202 2 3 row27a202n2 row27a204n3

theorem s27a207u0 : After 27 207 0 26 :=
  after_end 207 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a207u0)

theorem row27a207n1 : Block 27 207 1 :=
  after_row 207 26 (by decide) s27a207u0

theorem s27a208u0 : After 27 208 0 26 :=
  after_end 208 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a208u0)

theorem row27a208n1 : Block 27 208 1 :=
  after_row 208 26 (by decide) s27a208u0

theorem s27a209u0 : After 27 209 0 26 :=
  after_end 209 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a209u0)

theorem row27a209n1 : Block 27 209 1 :=
  after_row 209 26 (by decide) s27a209u0

theorem row27a208n2 : Block 27 208 2 :=
  @merge 27 208 1 1 row27a208n1 row27a209n1

theorem row27a207n3 : Block 27 207 3 :=
  @merge 27 207 1 2 row27a207n1 row27a208n2

theorem s27a210u0 : After 27 210 0 26 :=
  after_end 210 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a210u0)

theorem row27a210n1 : Block 27 210 1 :=
  after_row 210 26 (by decide) s27a210u0

theorem s27a211u0 : After 27 211 0 26 :=
  after_end 211 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a211u0)

theorem row27a211n1 : Block 27 211 1 :=
  after_row 211 26 (by decide) s27a211u0

theorem s27a212u0 : After 27 212 0 26 :=
  after_end 212 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a212u0)

theorem row27a212n1 : Block 27 212 1 :=
  after_row 212 26 (by decide) s27a212u0

theorem row27a211n2 : Block 27 211 2 :=
  @merge 27 211 1 1 row27a211n1 row27a212n1

theorem row27a210n3 : Block 27 210 3 :=
  @merge 27 210 1 2 row27a210n1 row27a211n2

theorem row27a207n6 : Block 27 207 6 :=
  @merge 27 207 3 3 row27a207n3 row27a210n3

theorem row27a202n11 : Block 27 202 11 :=
  @merge 27 202 5 6 row27a202n5 row27a207n6

theorem row27a191n22 : Block 27 191 22 :=
  @merge 27 191 11 11 row27a191n11 row27a202n11

theorem s27a213u0 : After 27 213 0 26 :=
  after_end 213 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a213u0)

theorem row27a213n1 : Block 27 213 1 :=
  after_row 213 26 (by decide) s27a213u0

theorem s27a214u0 : After 27 214 0 26 :=
  after_end 214 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a214u0)

theorem row27a214n1 : Block 27 214 1 :=
  after_row 214 26 (by decide) s27a214u0

theorem row27a213n2 : Block 27 213 2 :=
  @merge 27 213 1 1 row27a213n1 row27a214n1

theorem s27a215u0 : After 27 215 0 26 :=
  after_end 215 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a215u0)

theorem row27a215n1 : Block 27 215 1 :=
  after_row 215 26 (by decide) s27a215u0

theorem s27a216u0 : After 27 216 0 26 :=
  after_end 216 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a216u0)

theorem row27a216n1 : Block 27 216 1 :=
  after_row 216 26 (by decide) s27a216u0

theorem s27a217u0 : After 27 217 0 26 :=
  after_end 217 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a217u0)

theorem row27a217n1 : Block 27 217 1 :=
  after_row 217 26 (by decide) s27a217u0

theorem row27a216n2 : Block 27 216 2 :=
  @merge 27 216 1 1 row27a216n1 row27a217n1

theorem row27a215n3 : Block 27 215 3 :=
  @merge 27 215 1 2 row27a215n1 row27a216n2

theorem row27a213n5 : Block 27 213 5 :=
  @merge 27 213 2 3 row27a213n2 row27a215n3

theorem s27a218u0 : After 27 218 0 26 :=
  after_end 218 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a218u0)

theorem row27a218n1 : Block 27 218 1 :=
  after_row 218 26 (by decide) s27a218u0

theorem s27a219u0 : After 27 219 0 26 :=
  after_end 219 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a219u0)

theorem row27a219n1 : Block 27 219 1 :=
  after_row 219 26 (by decide) s27a219u0

theorem s27a220u0 : After 27 220 0 26 :=
  after_end 220 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a220u0)

theorem row27a220n1 : Block 27 220 1 :=
  after_row 220 26 (by decide) s27a220u0

theorem row27a219n2 : Block 27 219 2 :=
  @merge 27 219 1 1 row27a219n1 row27a220n1

theorem row27a218n3 : Block 27 218 3 :=
  @merge 27 218 1 2 row27a218n1 row27a219n2

theorem s27a221u0 : After 27 221 0 26 :=
  after_end 221 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a221u0)

theorem row27a221n1 : Block 27 221 1 :=
  after_row 221 26 (by decide) s27a221u0

theorem s27a222u0 : After 27 222 0 26 :=
  after_end 222 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a222u0)

theorem row27a222n1 : Block 27 222 1 :=
  after_row 222 26 (by decide) s27a222u0

theorem s27a223u0 : After 27 223 0 26 :=
  after_end 223 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a223u0)

theorem row27a223n1 : Block 27 223 1 :=
  after_row 223 26 (by decide) s27a223u0

theorem row27a222n2 : Block 27 222 2 :=
  @merge 27 222 1 1 row27a222n1 row27a223n1

theorem row27a221n3 : Block 27 221 3 :=
  @merge 27 221 1 2 row27a221n1 row27a222n2

theorem row27a218n6 : Block 27 218 6 :=
  @merge 27 218 3 3 row27a218n3 row27a221n3

theorem row27a213n11 : Block 27 213 11 :=
  @merge 27 213 5 6 row27a213n5 row27a218n6

theorem s27a224u0 : After 27 224 0 26 :=
  after_end 224 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a224u0)

theorem row27a224n1 : Block 27 224 1 :=
  after_row 224 26 (by decide) s27a224u0

theorem s27a225u0 : After 27 225 0 26 :=
  after_end 225 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a225u0)

theorem row27a225n1 : Block 27 225 1 :=
  after_row 225 26 (by decide) s27a225u0

theorem s27a226u0 : After 27 226 0 26 :=
  after_end 226 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a226u0)

theorem row27a226n1 : Block 27 226 1 :=
  after_row 226 26 (by decide) s27a226u0

theorem row27a225n2 : Block 27 225 2 :=
  @merge 27 225 1 1 row27a225n1 row27a226n1

theorem row27a224n3 : Block 27 224 3 :=
  @merge 27 224 1 2 row27a224n1 row27a225n2

theorem s27a227u0 : After 27 227 0 26 :=
  after_end 227 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a227u0)

theorem row27a227n1 : Block 27 227 1 :=
  after_row 227 26 (by decide) s27a227u0

theorem s27a228u0 : After 27 228 0 26 :=
  after_end 228 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a228u0)

theorem row27a228n1 : Block 27 228 1 :=
  after_row 228 26 (by decide) s27a228u0

theorem s27a229u0 : After 27 229 0 26 :=
  after_end 229 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a229u0)

theorem row27a229n1 : Block 27 229 1 :=
  after_row 229 26 (by decide) s27a229u0

theorem row27a228n2 : Block 27 228 2 :=
  @merge 27 228 1 1 row27a228n1 row27a229n1

theorem row27a227n3 : Block 27 227 3 :=
  @merge 27 227 1 2 row27a227n1 row27a228n2

theorem row27a224n6 : Block 27 224 6 :=
  @merge 27 224 3 3 row27a224n3 row27a227n3

theorem s27a230u0 : After 27 230 0 26 :=
  after_end 230 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a230u0)

theorem row27a230n1 : Block 27 230 1 :=
  after_row 230 26 (by decide) s27a230u0

theorem s27a231u0 : After 27 231 0 26 :=
  after_end 231 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a231u0)

theorem row27a231n1 : Block 27 231 1 :=
  after_row 231 26 (by decide) s27a231u0

theorem s27a232u0 : After 27 232 0 26 :=
  after_end 232 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a232u0)

theorem row27a232n1 : Block 27 232 1 :=
  after_row 232 26 (by decide) s27a232u0

theorem row27a231n2 : Block 27 231 2 :=
  @merge 27 231 1 1 row27a231n1 row27a232n1

theorem row27a230n3 : Block 27 230 3 :=
  @merge 27 230 1 2 row27a230n1 row27a231n2

theorem s27a233u0 : After 27 233 0 26 :=
  after_end 233 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a233u0)

theorem row27a233n1 : Block 27 233 1 :=
  after_row 233 26 (by decide) s27a233u0

theorem s27a234u0 : After 27 234 0 26 :=
  after_end 234 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a234u0)

theorem row27a234n1 : Block 27 234 1 :=
  after_row 234 26 (by decide) s27a234u0

theorem s27a235u0 : After 27 235 0 26 :=
  after_end 235 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a235u0)

theorem row27a235n1 : Block 27 235 1 :=
  after_row 235 26 (by decide) s27a235u0

theorem row27a234n2 : Block 27 234 2 :=
  @merge 27 234 1 1 row27a234n1 row27a235n1

theorem row27a233n3 : Block 27 233 3 :=
  @merge 27 233 1 2 row27a233n1 row27a234n2

theorem row27a230n6 : Block 27 230 6 :=
  @merge 27 230 3 3 row27a230n3 row27a233n3

theorem row27a224n12 : Block 27 224 12 :=
  @merge 27 224 6 6 row27a224n6 row27a230n6

theorem row27a213n23 : Block 27 213 23 :=
  @merge 27 213 11 12 row27a213n11 row27a224n12

theorem row27a191n45 : Block 27 191 45 :=
  @merge 27 191 22 23 row27a191n22 row27a213n23

theorem s27a236u0 : After 27 236 0 26 :=
  after_end 236 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a236u0)

theorem row27a236n1 : Block 27 236 1 :=
  after_row 236 26 (by decide) s27a236u0

theorem s27a237u0 : After 27 237 0 26 :=
  after_end 237 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a237u0)

theorem row27a237n1 : Block 27 237 1 :=
  after_row 237 26 (by decide) s27a237u0

theorem row27a236n2 : Block 27 236 2 :=
  @merge 27 236 1 1 row27a236n1 row27a237n1

theorem s27a238u0 : After 27 238 0 26 :=
  after_end 238 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a238u0)

theorem row27a238n1 : Block 27 238 1 :=
  after_row 238 26 (by decide) s27a238u0

theorem s27a239u0 : After 27 239 0 26 :=
  after_end 239 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a239u0)

theorem row27a239n1 : Block 27 239 1 :=
  after_row 239 26 (by decide) s27a239u0

theorem s27a240u0 : After 27 240 0 26 :=
  after_end 240 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a240u0)

theorem row27a240n1 : Block 27 240 1 :=
  after_row 240 26 (by decide) s27a240u0

theorem row27a239n2 : Block 27 239 2 :=
  @merge 27 239 1 1 row27a239n1 row27a240n1

theorem row27a238n3 : Block 27 238 3 :=
  @merge 27 238 1 2 row27a238n1 row27a239n2

theorem row27a236n5 : Block 27 236 5 :=
  @merge 27 236 2 3 row27a236n2 row27a238n3

theorem s27a241u0 : After 27 241 0 26 :=
  after_end 241 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a241u0)

theorem row27a241n1 : Block 27 241 1 :=
  after_row 241 26 (by decide) s27a241u0

theorem s27a242u0 : After 27 242 0 26 :=
  after_end 242 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a242u0)

theorem row27a242n1 : Block 27 242 1 :=
  after_row 242 26 (by decide) s27a242u0

theorem s27a243u0 : After 27 243 0 26 :=
  after_end 243 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a243u0)

theorem row27a243n1 : Block 27 243 1 :=
  after_row 243 26 (by decide) s27a243u0

theorem row27a242n2 : Block 27 242 2 :=
  @merge 27 242 1 1 row27a242n1 row27a243n1

theorem row27a241n3 : Block 27 241 3 :=
  @merge 27 241 1 2 row27a241n1 row27a242n2

theorem s27a244u0 : After 27 244 0 26 :=
  after_end 244 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a244u0)

theorem row27a244n1 : Block 27 244 1 :=
  after_row 244 26 (by decide) s27a244u0

theorem s27a245u0 : After 27 245 0 26 :=
  after_end 245 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a245u0)

theorem row27a245n1 : Block 27 245 1 :=
  after_row 245 26 (by decide) s27a245u0

theorem s27a246u0 : After 27 246 0 26 :=
  after_end 246 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a246u0)

theorem row27a246n1 : Block 27 246 1 :=
  after_row 246 26 (by decide) s27a246u0

theorem row27a245n2 : Block 27 245 2 :=
  @merge 27 245 1 1 row27a245n1 row27a246n1

theorem row27a244n3 : Block 27 244 3 :=
  @merge 27 244 1 2 row27a244n1 row27a245n2

theorem row27a241n6 : Block 27 241 6 :=
  @merge 27 241 3 3 row27a241n3 row27a244n3

theorem row27a236n11 : Block 27 236 11 :=
  @merge 27 236 5 6 row27a236n5 row27a241n6

theorem s27a247u0 : After 27 247 0 26 :=
  after_end 247 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a247u0)

theorem row27a247n1 : Block 27 247 1 :=
  after_row 247 26 (by decide) s27a247u0

theorem s27a248u0 : After 27 248 0 26 :=
  after_end 248 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a248u0)

theorem row27a248n1 : Block 27 248 1 :=
  after_row 248 26 (by decide) s27a248u0

theorem row27a247n2 : Block 27 247 2 :=
  @merge 27 247 1 1 row27a247n1 row27a248n1

theorem s27a249u0 : After 27 249 0 26 :=
  after_end 249 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a249u0)

theorem row27a249n1 : Block 27 249 1 :=
  after_row 249 26 (by decide) s27a249u0

theorem s27a250u0 : After 27 250 0 26 :=
  after_end 250 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a250u0)

theorem row27a250n1 : Block 27 250 1 :=
  after_row 250 26 (by decide) s27a250u0

theorem s27a251u0 : After 27 251 0 26 :=
  after_end 251 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a251u0)

theorem row27a251n1 : Block 27 251 1 :=
  after_row 251 26 (by decide) s27a251u0

theorem row27a250n2 : Block 27 250 2 :=
  @merge 27 250 1 1 row27a250n1 row27a251n1

theorem row27a249n3 : Block 27 249 3 :=
  @merge 27 249 1 2 row27a249n1 row27a250n2

theorem row27a247n5 : Block 27 247 5 :=
  @merge 27 247 2 3 row27a247n2 row27a249n3

theorem s27a252u0 : After 27 252 0 26 :=
  after_end 252 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a252u0)

theorem row27a252n1 : Block 27 252 1 :=
  after_row 252 26 (by decide) s27a252u0

theorem s27a253u0 : After 27 253 0 26 :=
  after_end 253 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a253u0)

theorem row27a253n1 : Block 27 253 1 :=
  after_row 253 26 (by decide) s27a253u0

theorem s27a254u0 : After 27 254 0 26 :=
  after_end 254 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a254u0)

theorem row27a254n1 : Block 27 254 1 :=
  after_row 254 26 (by decide) s27a254u0

theorem row27a253n2 : Block 27 253 2 :=
  @merge 27 253 1 1 row27a253n1 row27a254n1

theorem row27a252n3 : Block 27 252 3 :=
  @merge 27 252 1 2 row27a252n1 row27a253n2

theorem s27a255u0 : After 27 255 0 26 :=
  after_end 255 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a255u0)

theorem row27a255n1 : Block 27 255 1 :=
  after_row 255 26 (by decide) s27a255u0

theorem s27a256u0 : After 27 256 0 26 :=
  after_end 256 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a256u0)

theorem row27a256n1 : Block 27 256 1 :=
  after_row 256 26 (by decide) s27a256u0

theorem s27a257u0 : After 27 257 0 26 :=
  after_end 257 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a257u0)

theorem row27a257n1 : Block 27 257 1 :=
  after_row 257 26 (by decide) s27a257u0

theorem row27a256n2 : Block 27 256 2 :=
  @merge 27 256 1 1 row27a256n1 row27a257n1

theorem row27a255n3 : Block 27 255 3 :=
  @merge 27 255 1 2 row27a255n1 row27a256n2

theorem row27a252n6 : Block 27 252 6 :=
  @merge 27 252 3 3 row27a252n3 row27a255n3

theorem row27a247n11 : Block 27 247 11 :=
  @merge 27 247 5 6 row27a247n5 row27a252n6

theorem row27a236n22 : Block 27 236 22 :=
  @merge 27 236 11 11 row27a236n11 row27a247n11

theorem s27a258u0 : After 27 258 0 26 :=
  after_end 258 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a258u0)

theorem row27a258n1 : Block 27 258 1 :=
  after_row 258 26 (by decide) s27a258u0

theorem s27a259u0 : After 27 259 0 26 :=
  after_end 259 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a259u0)

theorem row27a259n1 : Block 27 259 1 :=
  after_row 259 26 (by decide) s27a259u0

theorem row27a258n2 : Block 27 258 2 :=
  @merge 27 258 1 1 row27a258n1 row27a259n1

theorem s27a260u0 : After 27 260 0 26 :=
  after_end 260 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a260u0)

theorem row27a260n1 : Block 27 260 1 :=
  after_row 260 26 (by decide) s27a260u0

theorem s27a261u0 : After 27 261 0 26 :=
  after_end 261 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a261u0)

theorem row27a261n1 : Block 27 261 1 :=
  after_row 261 26 (by decide) s27a261u0

theorem s27a262u0 : After 27 262 0 26 :=
  after_end 262 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a262u0)

theorem row27a262n1 : Block 27 262 1 :=
  after_row 262 26 (by decide) s27a262u0

theorem row27a261n2 : Block 27 261 2 :=
  @merge 27 261 1 1 row27a261n1 row27a262n1

theorem row27a260n3 : Block 27 260 3 :=
  @merge 27 260 1 2 row27a260n1 row27a261n2

theorem row27a258n5 : Block 27 258 5 :=
  @merge 27 258 2 3 row27a258n2 row27a260n3

theorem s27a263u0 : After 27 263 0 26 :=
  after_end 263 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a263u0)

theorem row27a263n1 : Block 27 263 1 :=
  after_row 263 26 (by decide) s27a263u0

theorem s27a264u0 : After 27 264 0 26 :=
  after_end 264 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a264u0)

theorem row27a264n1 : Block 27 264 1 :=
  after_row 264 26 (by decide) s27a264u0

theorem s27a265u0 : After 27 265 0 26 :=
  after_end 265 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a265u0)

theorem row27a265n1 : Block 27 265 1 :=
  after_row 265 26 (by decide) s27a265u0

theorem row27a264n2 : Block 27 264 2 :=
  @merge 27 264 1 1 row27a264n1 row27a265n1

theorem row27a263n3 : Block 27 263 3 :=
  @merge 27 263 1 2 row27a263n1 row27a264n2

theorem s27a266u0 : After 27 266 0 26 :=
  after_end 266 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a266u0)

theorem row27a266n1 : Block 27 266 1 :=
  after_row 266 26 (by decide) s27a266u0

theorem s27a267u0 : After 27 267 0 26 :=
  after_end 267 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a267u0)

theorem row27a267n1 : Block 27 267 1 :=
  after_row 267 26 (by decide) s27a267u0

theorem s27a268u0 : After 27 268 0 26 :=
  after_end 268 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a268u0)

theorem row27a268n1 : Block 27 268 1 :=
  after_row 268 26 (by decide) s27a268u0

theorem row27a267n2 : Block 27 267 2 :=
  @merge 27 267 1 1 row27a267n1 row27a268n1

theorem row27a266n3 : Block 27 266 3 :=
  @merge 27 266 1 2 row27a266n1 row27a267n2

theorem row27a263n6 : Block 27 263 6 :=
  @merge 27 263 3 3 row27a263n3 row27a266n3

theorem row27a258n11 : Block 27 258 11 :=
  @merge 27 258 5 6 row27a258n5 row27a263n6

theorem s27a269u0 : After 27 269 0 26 :=
  after_end 269 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a269u0)

theorem row27a269n1 : Block 27 269 1 :=
  after_row 269 26 (by decide) s27a269u0

theorem s27a270u0 : After 27 270 0 26 :=
  after_end 270 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a270u0)

theorem row27a270n1 : Block 27 270 1 :=
  after_row 270 26 (by decide) s27a270u0

theorem s27a271u0 : After 27 271 0 26 :=
  after_end 271 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a271u0)

theorem row27a271n1 : Block 27 271 1 :=
  after_row 271 26 (by decide) s27a271u0

theorem row27a270n2 : Block 27 270 2 :=
  @merge 27 270 1 1 row27a270n1 row27a271n1

theorem row27a269n3 : Block 27 269 3 :=
  @merge 27 269 1 2 row27a269n1 row27a270n2

theorem s27a272u0 : After 27 272 0 26 :=
  after_end 272 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a272u0)

theorem row27a272n1 : Block 27 272 1 :=
  after_row 272 26 (by decide) s27a272u0

theorem s27a273u0 : After 27 273 0 26 :=
  after_end 273 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a273u0)

theorem row27a273n1 : Block 27 273 1 :=
  after_row 273 26 (by decide) s27a273u0

theorem s27a274u0 : After 27 274 0 26 :=
  after_end 274 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a274u0)

theorem row27a274n1 : Block 27 274 1 :=
  after_row 274 26 (by decide) s27a274u0

theorem row27a273n2 : Block 27 273 2 :=
  @merge 27 273 1 1 row27a273n1 row27a274n1

theorem row27a272n3 : Block 27 272 3 :=
  @merge 27 272 1 2 row27a272n1 row27a273n2

theorem row27a269n6 : Block 27 269 6 :=
  @merge 27 269 3 3 row27a269n3 row27a272n3

theorem s27a275u0 : After 27 275 0 26 :=
  after_end 275 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a275u0)

theorem row27a275n1 : Block 27 275 1 :=
  after_row 275 26 (by decide) s27a275u0

theorem s27a276u0 : After 27 276 0 26 :=
  after_end 276 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a276u0)

theorem row27a276n1 : Block 27 276 1 :=
  after_row 276 26 (by decide) s27a276u0

theorem s27a277u0 : After 27 277 0 26 :=
  after_end 277 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a277u0)

theorem row27a277n1 : Block 27 277 1 :=
  after_row 277 26 (by decide) s27a277u0

theorem row27a276n2 : Block 27 276 2 :=
  @merge 27 276 1 1 row27a276n1 row27a277n1

theorem row27a275n3 : Block 27 275 3 :=
  @merge 27 275 1 2 row27a275n1 row27a276n2

theorem s27a278u0 : After 27 278 0 26 :=
  after_end 278 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a278u0)

theorem row27a278n1 : Block 27 278 1 :=
  after_row 278 26 (by decide) s27a278u0

theorem s27a279u0 : After 27 279 0 26 :=
  after_end 279 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a279u0)

theorem row27a279n1 : Block 27 279 1 :=
  after_row 279 26 (by decide) s27a279u0

theorem s27a280u0 : After 27 280 0 26 :=
  after_end 280 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a280u0)

theorem row27a280n1 : Block 27 280 1 :=
  after_row 280 26 (by decide) s27a280u0

theorem row27a279n2 : Block 27 279 2 :=
  @merge 27 279 1 1 row27a279n1 row27a280n1

theorem row27a278n3 : Block 27 278 3 :=
  @merge 27 278 1 2 row27a278n1 row27a279n2

theorem row27a275n6 : Block 27 275 6 :=
  @merge 27 275 3 3 row27a275n3 row27a278n3

theorem row27a269n12 : Block 27 269 12 :=
  @merge 27 269 6 6 row27a269n6 row27a275n6

theorem row27a258n23 : Block 27 258 23 :=
  @merge 27 258 11 12 row27a258n11 row27a269n12

theorem row27a236n45 : Block 27 236 45 :=
  @merge 27 236 22 23 row27a236n22 row27a258n23

theorem s27a281u0 : After 27 281 0 26 :=
  after_end 281 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a281u0)

theorem row27a281n1 : Block 27 281 1 :=
  after_row 281 26 (by decide) s27a281u0

theorem s27a282u0 : After 27 282 0 26 :=
  after_end 282 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a282u0)

theorem row27a282n1 : Block 27 282 1 :=
  after_row 282 26 (by decide) s27a282u0

theorem row27a281n2 : Block 27 281 2 :=
  @merge 27 281 1 1 row27a281n1 row27a282n1

theorem s27a283u0 : After 27 283 0 26 :=
  after_end 283 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a283u0)

theorem row27a283n1 : Block 27 283 1 :=
  after_row 283 26 (by decide) s27a283u0

theorem s27a284u0 : After 27 284 0 26 :=
  after_end 284 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a284u0)

theorem row27a284n1 : Block 27 284 1 :=
  after_row 284 26 (by decide) s27a284u0

theorem s27a285u0 : After 27 285 0 26 :=
  after_end 285 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a285u0)

theorem row27a285n1 : Block 27 285 1 :=
  after_row 285 26 (by decide) s27a285u0

theorem row27a284n2 : Block 27 284 2 :=
  @merge 27 284 1 1 row27a284n1 row27a285n1

theorem row27a283n3 : Block 27 283 3 :=
  @merge 27 283 1 2 row27a283n1 row27a284n2

theorem row27a281n5 : Block 27 281 5 :=
  @merge 27 281 2 3 row27a281n2 row27a283n3

theorem s27a286u0 : After 27 286 0 26 :=
  after_end 286 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a286u0)

theorem row27a286n1 : Block 27 286 1 :=
  after_row 286 26 (by decide) s27a286u0

theorem s27a287u0 : After 27 287 0 26 :=
  after_end 287 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a287u0)

theorem row27a287n1 : Block 27 287 1 :=
  after_row 287 26 (by decide) s27a287u0

theorem s27a288u0 : After 27 288 0 26 :=
  after_end 288 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a288u0)

theorem row27a288n1 : Block 27 288 1 :=
  after_row 288 26 (by decide) s27a288u0

theorem row27a287n2 : Block 27 287 2 :=
  @merge 27 287 1 1 row27a287n1 row27a288n1

theorem row27a286n3 : Block 27 286 3 :=
  @merge 27 286 1 2 row27a286n1 row27a287n2

theorem s27a289u0 : After 27 289 0 26 :=
  after_end 289 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a289u0)

theorem row27a289n1 : Block 27 289 1 :=
  after_row 289 26 (by decide) s27a289u0

theorem s27a290u0 : After 27 290 0 26 :=
  after_end 290 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a290u0)

theorem row27a290n1 : Block 27 290 1 :=
  after_row 290 26 (by decide) s27a290u0

theorem s27a291u0 : After 27 291 0 26 :=
  after_end 291 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a291u0)

theorem row27a291n1 : Block 27 291 1 :=
  after_row 291 26 (by decide) s27a291u0

theorem row27a290n2 : Block 27 290 2 :=
  @merge 27 290 1 1 row27a290n1 row27a291n1

theorem row27a289n3 : Block 27 289 3 :=
  @merge 27 289 1 2 row27a289n1 row27a290n2

theorem row27a286n6 : Block 27 286 6 :=
  @merge 27 286 3 3 row27a286n3 row27a289n3

theorem row27a281n11 : Block 27 281 11 :=
  @merge 27 281 5 6 row27a281n5 row27a286n6

theorem s27a292u0 : After 27 292 0 26 :=
  after_end 292 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a292u0)

theorem row27a292n1 : Block 27 292 1 :=
  after_row 292 26 (by decide) s27a292u0

theorem s27a293u0 : After 27 293 0 26 :=
  after_end 293 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a293u0)

theorem row27a293n1 : Block 27 293 1 :=
  after_row 293 26 (by decide) s27a293u0

theorem row27a292n2 : Block 27 292 2 :=
  @merge 27 292 1 1 row27a292n1 row27a293n1

theorem s27a294u0 : After 27 294 0 26 :=
  after_end 294 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a294u0)

theorem row27a294n1 : Block 27 294 1 :=
  after_row 294 26 (by decide) s27a294u0

theorem s27a295u0 : After 27 295 0 26 :=
  after_end 295 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a295u0)

theorem row27a295n1 : Block 27 295 1 :=
  after_row 295 26 (by decide) s27a295u0

theorem s27a296u0 : After 27 296 0 26 :=
  after_end 296 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a296u0)

theorem row27a296n1 : Block 27 296 1 :=
  after_row 296 26 (by decide) s27a296u0

theorem row27a295n2 : Block 27 295 2 :=
  @merge 27 295 1 1 row27a295n1 row27a296n1

theorem row27a294n3 : Block 27 294 3 :=
  @merge 27 294 1 2 row27a294n1 row27a295n2

theorem row27a292n5 : Block 27 292 5 :=
  @merge 27 292 2 3 row27a292n2 row27a294n3

theorem s27a297u0 : After 27 297 0 26 :=
  after_end 297 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a297u0)

theorem row27a297n1 : Block 27 297 1 :=
  after_row 297 26 (by decide) s27a297u0

theorem s27a298u0 : After 27 298 0 26 :=
  after_end 298 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a298u0)

theorem row27a298n1 : Block 27 298 1 :=
  after_row 298 26 (by decide) s27a298u0

theorem s27a299u0 : After 27 299 0 26 :=
  after_end 299 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a299u0)

theorem row27a299n1 : Block 27 299 1 :=
  after_row 299 26 (by decide) s27a299u0

theorem row27a298n2 : Block 27 298 2 :=
  @merge 27 298 1 1 row27a298n1 row27a299n1

theorem row27a297n3 : Block 27 297 3 :=
  @merge 27 297 1 2 row27a297n1 row27a298n2

theorem s27a300u0 : After 27 300 0 26 :=
  after_end 300 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a300u0)

theorem row27a300n1 : Block 27 300 1 :=
  after_row 300 26 (by decide) s27a300u0

theorem s27a301u0 : After 27 301 0 26 :=
  after_end 301 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a301u0)

theorem row27a301n1 : Block 27 301 1 :=
  after_row 301 26 (by decide) s27a301u0

theorem s27a302u0 : After 27 302 0 26 :=
  after_end 302 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a302u0)

theorem row27a302n1 : Block 27 302 1 :=
  after_row 302 26 (by decide) s27a302u0

theorem row27a301n2 : Block 27 301 2 :=
  @merge 27 301 1 1 row27a301n1 row27a302n1

theorem row27a300n3 : Block 27 300 3 :=
  @merge 27 300 1 2 row27a300n1 row27a301n2

theorem row27a297n6 : Block 27 297 6 :=
  @merge 27 297 3 3 row27a297n3 row27a300n3

theorem row27a292n11 : Block 27 292 11 :=
  @merge 27 292 5 6 row27a292n5 row27a297n6

theorem row27a281n22 : Block 27 281 22 :=
  @merge 27 281 11 11 row27a281n11 row27a292n11

theorem s27a303u0 : After 27 303 0 26 :=
  after_end 303 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a303u0)

theorem row27a303n1 : Block 27 303 1 :=
  after_row 303 26 (by decide) s27a303u0

theorem s27a304u0 : After 27 304 0 26 :=
  after_end 304 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a304u0)

theorem row27a304n1 : Block 27 304 1 :=
  after_row 304 26 (by decide) s27a304u0

theorem row27a303n2 : Block 27 303 2 :=
  @merge 27 303 1 1 row27a303n1 row27a304n1

theorem s27a305u0 : After 27 305 0 26 :=
  after_end 305 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a305u0)

theorem row27a305n1 : Block 27 305 1 :=
  after_row 305 26 (by decide) s27a305u0

theorem s27a306u0 : After 27 306 0 26 :=
  after_end 306 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a306u0)

theorem row27a306n1 : Block 27 306 1 :=
  after_row 306 26 (by decide) s27a306u0

theorem s27a307u0 : After 27 307 0 26 :=
  after_end 307 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a307u0)

theorem row27a307n1 : Block 27 307 1 :=
  after_row 307 26 (by decide) s27a307u0

theorem row27a306n2 : Block 27 306 2 :=
  @merge 27 306 1 1 row27a306n1 row27a307n1

theorem row27a305n3 : Block 27 305 3 :=
  @merge 27 305 1 2 row27a305n1 row27a306n2

theorem row27a303n5 : Block 27 303 5 :=
  @merge 27 303 2 3 row27a303n2 row27a305n3

theorem s27a308u0 : After 27 308 0 26 :=
  after_end 308 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a308u0)

theorem row27a308n1 : Block 27 308 1 :=
  after_row 308 26 (by decide) s27a308u0

theorem s27a309u0 : After 27 309 0 26 :=
  after_end 309 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a309u0)

theorem row27a309n1 : Block 27 309 1 :=
  after_row 309 26 (by decide) s27a309u0

theorem s27a310u0 : After 27 310 0 26 :=
  after_end 310 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a310u0)

theorem row27a310n1 : Block 27 310 1 :=
  after_row 310 26 (by decide) s27a310u0

theorem row27a309n2 : Block 27 309 2 :=
  @merge 27 309 1 1 row27a309n1 row27a310n1

theorem row27a308n3 : Block 27 308 3 :=
  @merge 27 308 1 2 row27a308n1 row27a309n2

theorem s27a311u0 : After 27 311 0 26 :=
  after_end 311 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a311u0)

theorem row27a311n1 : Block 27 311 1 :=
  after_row 311 26 (by decide) s27a311u0

theorem s27a312u0 : After 27 312 0 26 :=
  after_end 312 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a312u0)

theorem row27a312n1 : Block 27 312 1 :=
  after_row 312 26 (by decide) s27a312u0

theorem s27a313u0 : After 27 313 0 26 :=
  after_end 313 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a313u0)

theorem row27a313n1 : Block 27 313 1 :=
  after_row 313 26 (by decide) s27a313u0

theorem row27a312n2 : Block 27 312 2 :=
  @merge 27 312 1 1 row27a312n1 row27a313n1

theorem row27a311n3 : Block 27 311 3 :=
  @merge 27 311 1 2 row27a311n1 row27a312n2

theorem row27a308n6 : Block 27 308 6 :=
  @merge 27 308 3 3 row27a308n3 row27a311n3

theorem row27a303n11 : Block 27 303 11 :=
  @merge 27 303 5 6 row27a303n5 row27a308n6

theorem s27a314u0 : After 27 314 0 26 :=
  after_end 314 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a314u0)

theorem row27a314n1 : Block 27 314 1 :=
  after_row 314 26 (by decide) s27a314u0

theorem s27a315u0 : After 27 315 0 26 :=
  after_end 315 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a315u0)

theorem row27a315n1 : Block 27 315 1 :=
  after_row 315 26 (by decide) s27a315u0

theorem s27a316u0 : After 27 316 0 26 :=
  after_end 316 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a316u0)

theorem row27a316n1 : Block 27 316 1 :=
  after_row 316 26 (by decide) s27a316u0

theorem row27a315n2 : Block 27 315 2 :=
  @merge 27 315 1 1 row27a315n1 row27a316n1

theorem row27a314n3 : Block 27 314 3 :=
  @merge 27 314 1 2 row27a314n1 row27a315n2

theorem s27a317u0 : After 27 317 0 26 :=
  after_end 317 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a317u0)

theorem row27a317n1 : Block 27 317 1 :=
  after_row 317 26 (by decide) s27a317u0

theorem s27a318u0 : After 27 318 0 26 :=
  after_end 318 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a318u0)

theorem row27a318n1 : Block 27 318 1 :=
  after_row 318 26 (by decide) s27a318u0

theorem s27a319u0 : After 27 319 0 26 :=
  after_end 319 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a319u0)

theorem row27a319n1 : Block 27 319 1 :=
  after_row 319 26 (by decide) s27a319u0

theorem row27a318n2 : Block 27 318 2 :=
  @merge 27 318 1 1 row27a318n1 row27a319n1

theorem row27a317n3 : Block 27 317 3 :=
  @merge 27 317 1 2 row27a317n1 row27a318n2

theorem row27a314n6 : Block 27 314 6 :=
  @merge 27 314 3 3 row27a314n3 row27a317n3

theorem s27a320u0 : After 27 320 0 26 :=
  after_end 320 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a320u0)

theorem row27a320n1 : Block 27 320 1 :=
  after_row 320 26 (by decide) s27a320u0

theorem s27a321u0 : After 27 321 0 26 :=
  after_end 321 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a321u0)

theorem row27a321n1 : Block 27 321 1 :=
  after_row 321 26 (by decide) s27a321u0

theorem s27a322u0 : After 27 322 0 26 :=
  after_end 322 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a322u0)

theorem row27a322n1 : Block 27 322 1 :=
  after_row 322 26 (by decide) s27a322u0

theorem row27a321n2 : Block 27 321 2 :=
  @merge 27 321 1 1 row27a321n1 row27a322n1

theorem row27a320n3 : Block 27 320 3 :=
  @merge 27 320 1 2 row27a320n1 row27a321n2

theorem s27a323u0 : After 27 323 0 26 :=
  after_end 323 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a323u0)

theorem row27a323n1 : Block 27 323 1 :=
  after_row 323 26 (by decide) s27a323u0

theorem s27a324u0 : After 27 324 0 26 :=
  after_end 324 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a324u0)

theorem row27a324n1 : Block 27 324 1 :=
  after_row 324 26 (by decide) s27a324u0

theorem s27a325u0 : After 27 325 0 26 :=
  after_end 325 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a325u0)

theorem row27a325n1 : Block 27 325 1 :=
  after_row 325 26 (by decide) s27a325u0

theorem row27a324n2 : Block 27 324 2 :=
  @merge 27 324 1 1 row27a324n1 row27a325n1

theorem row27a323n3 : Block 27 323 3 :=
  @merge 27 323 1 2 row27a323n1 row27a324n2

theorem row27a320n6 : Block 27 320 6 :=
  @merge 27 320 3 3 row27a320n3 row27a323n3

theorem row27a314n12 : Block 27 314 12 :=
  @merge 27 314 6 6 row27a314n6 row27a320n6

theorem row27a303n23 : Block 27 303 23 :=
  @merge 27 303 11 12 row27a303n11 row27a314n12

theorem row27a281n45 : Block 27 281 45 :=
  @merge 27 281 22 23 row27a281n22 row27a303n23

theorem s27a326u0 : After 27 326 0 26 :=
  after_end 326 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a326u0)

theorem row27a326n1 : Block 27 326 1 :=
  after_row 326 26 (by decide) s27a326u0

theorem s27a327u0 : After 27 327 0 26 :=
  after_end 327 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a327u0)

theorem row27a327n1 : Block 27 327 1 :=
  after_row 327 26 (by decide) s27a327u0

theorem row27a326n2 : Block 27 326 2 :=
  @merge 27 326 1 1 row27a326n1 row27a327n1

theorem s27a328u0 : After 27 328 0 26 :=
  after_end 328 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a328u0)

theorem row27a328n1 : Block 27 328 1 :=
  after_row 328 26 (by decide) s27a328u0

theorem s27a329u0 : After 27 329 0 26 :=
  after_end 329 0 26 (by decide) (by decide) (Light.liftFew Light.cs27a329u0)

theorem row27a329n1 : Block 27 329 1 :=
  after_row 329 26 (by decide) s27a329u0

theorem s27a330u9 : After 27 330 9 17 :=
  after_end 330 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a330u9)

theorem s27a330u0 : After 27 330 0 26 :=
  after_step 330 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a330u0) s27a330u9

theorem row27a330n1 : Block 27 330 1 :=
  after_row 330 26 (by decide) s27a330u0

theorem row27a329n2 : Block 27 329 2 :=
  @merge 27 329 1 1 row27a329n1 row27a330n1

theorem row27a328n3 : Block 27 328 3 :=
  @merge 27 328 1 2 row27a328n1 row27a329n2

theorem row27a326n5 : Block 27 326 5 :=
  @merge 27 326 2 3 row27a326n2 row27a328n3

theorem s27a331u9 : After 27 331 9 17 :=
  after_end 331 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a331u9)

theorem s27a331u0 : After 27 331 0 26 :=
  after_step 331 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a331u0) s27a331u9

theorem row27a331n1 : Block 27 331 1 :=
  after_row 331 26 (by decide) s27a331u0

theorem s27a332u9 : After 27 332 9 17 :=
  after_end 332 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a332u9)

theorem s27a332u0 : After 27 332 0 26 :=
  after_step 332 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a332u0) s27a332u9

theorem row27a332n1 : Block 27 332 1 :=
  after_row 332 26 (by decide) s27a332u0

theorem s27a333u9 : After 27 333 9 17 :=
  after_end 333 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a333u9)

theorem s27a333u0 : After 27 333 0 26 :=
  after_step 333 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a333u0) s27a333u9

theorem row27a333n1 : Block 27 333 1 :=
  after_row 333 26 (by decide) s27a333u0

theorem row27a332n2 : Block 27 332 2 :=
  @merge 27 332 1 1 row27a332n1 row27a333n1

theorem row27a331n3 : Block 27 331 3 :=
  @merge 27 331 1 2 row27a331n1 row27a332n2

theorem s27a334u9 : After 27 334 9 17 :=
  after_end 334 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a334u9)

theorem s27a334u0 : After 27 334 0 26 :=
  after_step 334 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a334u0) s27a334u9

theorem row27a334n1 : Block 27 334 1 :=
  after_row 334 26 (by decide) s27a334u0

theorem s27a335u9 : After 27 335 9 17 :=
  after_end 335 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a335u9)

theorem s27a335u0 : After 27 335 0 26 :=
  after_step 335 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a335u0) s27a335u9

theorem row27a335n1 : Block 27 335 1 :=
  after_row 335 26 (by decide) s27a335u0

theorem s27a336u9 : After 27 336 9 17 :=
  after_end 336 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a336u9)

theorem s27a336u0 : After 27 336 0 26 :=
  after_step 336 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a336u0) s27a336u9

theorem row27a336n1 : Block 27 336 1 :=
  after_row 336 26 (by decide) s27a336u0

theorem row27a335n2 : Block 27 335 2 :=
  @merge 27 335 1 1 row27a335n1 row27a336n1

theorem row27a334n3 : Block 27 334 3 :=
  @merge 27 334 1 2 row27a334n1 row27a335n2

theorem row27a331n6 : Block 27 331 6 :=
  @merge 27 331 3 3 row27a331n3 row27a334n3

theorem row27a326n11 : Block 27 326 11 :=
  @merge 27 326 5 6 row27a326n5 row27a331n6

theorem s27a337u9 : After 27 337 9 17 :=
  after_end 337 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a337u9)

theorem s27a337u0 : After 27 337 0 26 :=
  after_step 337 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a337u0) s27a337u9

theorem row27a337n1 : Block 27 337 1 :=
  after_row 337 26 (by decide) s27a337u0

theorem s27a338u9 : After 27 338 9 17 :=
  after_end 338 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a338u9)

theorem s27a338u0 : After 27 338 0 26 :=
  after_step 338 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a338u0) s27a338u9

theorem row27a338n1 : Block 27 338 1 :=
  after_row 338 26 (by decide) s27a338u0

theorem row27a337n2 : Block 27 337 2 :=
  @merge 27 337 1 1 row27a337n1 row27a338n1

theorem s27a339u9 : After 27 339 9 17 :=
  after_end 339 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a339u9)

theorem s27a339u0 : After 27 339 0 26 :=
  after_step 339 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a339u0) s27a339u9

theorem row27a339n1 : Block 27 339 1 :=
  after_row 339 26 (by decide) s27a339u0

theorem s27a340u9 : After 27 340 9 17 :=
  after_end 340 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a340u9)

theorem s27a340u0 : After 27 340 0 26 :=
  after_step 340 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a340u0) s27a340u9

theorem row27a340n1 : Block 27 340 1 :=
  after_row 340 26 (by decide) s27a340u0

theorem s27a341u9 : After 27 341 9 17 :=
  after_end 341 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a341u9)

theorem s27a341u0 : After 27 341 0 26 :=
  after_step 341 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a341u0) s27a341u9

theorem row27a341n1 : Block 27 341 1 :=
  after_row 341 26 (by decide) s27a341u0

theorem row27a340n2 : Block 27 340 2 :=
  @merge 27 340 1 1 row27a340n1 row27a341n1

theorem row27a339n3 : Block 27 339 3 :=
  @merge 27 339 1 2 row27a339n1 row27a340n2

theorem row27a337n5 : Block 27 337 5 :=
  @merge 27 337 2 3 row27a337n2 row27a339n3

theorem s27a342u9 : After 27 342 9 17 :=
  after_end 342 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a342u9)

theorem s27a342u0 : After 27 342 0 26 :=
  after_step 342 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a342u0) s27a342u9

theorem row27a342n1 : Block 27 342 1 :=
  after_row 342 26 (by decide) s27a342u0

theorem s27a343u9 : After 27 343 9 17 :=
  after_end 343 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a343u9)

theorem s27a343u0 : After 27 343 0 26 :=
  after_step 343 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a343u0) s27a343u9

theorem row27a343n1 : Block 27 343 1 :=
  after_row 343 26 (by decide) s27a343u0

theorem s27a344u9 : After 27 344 9 17 :=
  after_end 344 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a344u9)

theorem s27a344u0 : After 27 344 0 26 :=
  after_step 344 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a344u0) s27a344u9

theorem row27a344n1 : Block 27 344 1 :=
  after_row 344 26 (by decide) s27a344u0

theorem row27a343n2 : Block 27 343 2 :=
  @merge 27 343 1 1 row27a343n1 row27a344n1

theorem row27a342n3 : Block 27 342 3 :=
  @merge 27 342 1 2 row27a342n1 row27a343n2

theorem s27a345u9 : After 27 345 9 17 :=
  after_end 345 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a345u9)

theorem s27a345u0 : After 27 345 0 26 :=
  after_step 345 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a345u0) s27a345u9

theorem row27a345n1 : Block 27 345 1 :=
  after_row 345 26 (by decide) s27a345u0

theorem s27a346u9 : After 27 346 9 17 :=
  after_end 346 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a346u9)

theorem s27a346u0 : After 27 346 0 26 :=
  after_step 346 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a346u0) s27a346u9

theorem row27a346n1 : Block 27 346 1 :=
  after_row 346 26 (by decide) s27a346u0

theorem s27a347u9 : After 27 347 9 17 :=
  after_end 347 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a347u9)

theorem s27a347u0 : After 27 347 0 26 :=
  after_step 347 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a347u0) s27a347u9

theorem row27a347n1 : Block 27 347 1 :=
  after_row 347 26 (by decide) s27a347u0

theorem row27a346n2 : Block 27 346 2 :=
  @merge 27 346 1 1 row27a346n1 row27a347n1

theorem row27a345n3 : Block 27 345 3 :=
  @merge 27 345 1 2 row27a345n1 row27a346n2

theorem row27a342n6 : Block 27 342 6 :=
  @merge 27 342 3 3 row27a342n3 row27a345n3

theorem row27a337n11 : Block 27 337 11 :=
  @merge 27 337 5 6 row27a337n5 row27a342n6

theorem row27a326n22 : Block 27 326 22 :=
  @merge 27 326 11 11 row27a326n11 row27a337n11

theorem s27a348u9 : After 27 348 9 17 :=
  after_end 348 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a348u9)

theorem s27a348u0 : After 27 348 0 26 :=
  after_step 348 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a348u0) s27a348u9

theorem row27a348n1 : Block 27 348 1 :=
  after_row 348 26 (by decide) s27a348u0

theorem s27a349u9 : After 27 349 9 17 :=
  after_end 349 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a349u9)

theorem s27a349u0 : After 27 349 0 26 :=
  after_step 349 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a349u0) s27a349u9

theorem row27a349n1 : Block 27 349 1 :=
  after_row 349 26 (by decide) s27a349u0

theorem row27a348n2 : Block 27 348 2 :=
  @merge 27 348 1 1 row27a348n1 row27a349n1

theorem s27a350u9 : After 27 350 9 17 :=
  after_end 350 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a350u9)

theorem s27a350u0 : After 27 350 0 26 :=
  after_step 350 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a350u0) s27a350u9

theorem row27a350n1 : Block 27 350 1 :=
  after_row 350 26 (by decide) s27a350u0

theorem s27a351u9 : After 27 351 9 17 :=
  after_end 351 9 17 (by decide) (by decide) (Light.liftFew Light.cs27a351u9)

theorem s27a351u0 : After 27 351 0 26 :=
  after_step 351 0 17 8 (by decide) (by decide) (Light.liftEarly Light.cs27a351u0) s27a351u9

theorem row27a351n1 : Block 27 351 1 :=
  after_row 351 26 (by decide) s27a351u0

theorem s27a352u8 : After 27 352 8 18 :=
  after_end 352 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a352u8)

theorem s27a352u0 : After 27 352 0 26 :=
  after_step 352 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a352u0) s27a352u8

theorem row27a352n1 : Block 27 352 1 :=
  after_row 352 26 (by decide) s27a352u0

theorem row27a351n2 : Block 27 351 2 :=
  @merge 27 351 1 1 row27a351n1 row27a352n1

theorem row27a350n3 : Block 27 350 3 :=
  @merge 27 350 1 2 row27a350n1 row27a351n2

theorem row27a348n5 : Block 27 348 5 :=
  @merge 27 348 2 3 row27a348n2 row27a350n3

theorem s27a353u8 : After 27 353 8 18 :=
  after_end 353 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a353u8)

theorem s27a353u0 : After 27 353 0 26 :=
  after_step 353 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a353u0) s27a353u8

theorem row27a353n1 : Block 27 353 1 :=
  after_row 353 26 (by decide) s27a353u0

theorem s27a354u8 : After 27 354 8 18 :=
  after_end 354 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a354u8)

theorem s27a354u0 : After 27 354 0 26 :=
  after_step 354 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a354u0) s27a354u8

theorem row27a354n1 : Block 27 354 1 :=
  after_row 354 26 (by decide) s27a354u0

theorem s27a355u8 : After 27 355 8 18 :=
  after_end 355 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a355u8)

theorem s27a355u0 : After 27 355 0 26 :=
  after_step 355 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a355u0) s27a355u8

theorem row27a355n1 : Block 27 355 1 :=
  after_row 355 26 (by decide) s27a355u0

theorem row27a354n2 : Block 27 354 2 :=
  @merge 27 354 1 1 row27a354n1 row27a355n1

theorem row27a353n3 : Block 27 353 3 :=
  @merge 27 353 1 2 row27a353n1 row27a354n2

theorem s27a356u8 : After 27 356 8 18 :=
  after_end 356 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a356u8)

theorem s27a356u0 : After 27 356 0 26 :=
  after_step 356 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a356u0) s27a356u8

theorem row27a356n1 : Block 27 356 1 :=
  after_row 356 26 (by decide) s27a356u0

theorem s27a357u8 : After 27 357 8 18 :=
  after_end 357 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a357u8)

theorem s27a357u0 : After 27 357 0 26 :=
  after_step 357 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a357u0) s27a357u8

theorem row27a357n1 : Block 27 357 1 :=
  after_row 357 26 (by decide) s27a357u0

theorem s27a358u8 : After 27 358 8 18 :=
  after_end 358 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a358u8)

theorem s27a358u0 : After 27 358 0 26 :=
  after_step 358 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a358u0) s27a358u8

theorem row27a358n1 : Block 27 358 1 :=
  after_row 358 26 (by decide) s27a358u0

theorem row27a357n2 : Block 27 357 2 :=
  @merge 27 357 1 1 row27a357n1 row27a358n1

theorem row27a356n3 : Block 27 356 3 :=
  @merge 27 356 1 2 row27a356n1 row27a357n2

theorem row27a353n6 : Block 27 353 6 :=
  @merge 27 353 3 3 row27a353n3 row27a356n3

theorem row27a348n11 : Block 27 348 11 :=
  @merge 27 348 5 6 row27a348n5 row27a353n6

theorem s27a359u8 : After 27 359 8 18 :=
  after_end 359 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a359u8)

theorem s27a359u0 : After 27 359 0 26 :=
  after_step 359 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a359u0) s27a359u8

theorem row27a359n1 : Block 27 359 1 :=
  after_row 359 26 (by decide) s27a359u0

theorem s27a360u8 : After 27 360 8 18 :=
  after_end 360 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a360u8)

theorem s27a360u0 : After 27 360 0 26 :=
  after_step 360 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a360u0) s27a360u8

theorem row27a360n1 : Block 27 360 1 :=
  after_row 360 26 (by decide) s27a360u0

theorem s27a361u8 : After 27 361 8 18 :=
  after_end 361 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a361u8)

theorem s27a361u0 : After 27 361 0 26 :=
  after_step 361 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a361u0) s27a361u8

theorem row27a361n1 : Block 27 361 1 :=
  after_row 361 26 (by decide) s27a361u0

theorem row27a360n2 : Block 27 360 2 :=
  @merge 27 360 1 1 row27a360n1 row27a361n1

theorem row27a359n3 : Block 27 359 3 :=
  @merge 27 359 1 2 row27a359n1 row27a360n2

theorem s27a362u8 : After 27 362 8 18 :=
  after_end 362 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a362u8)

theorem s27a362u0 : After 27 362 0 26 :=
  after_step 362 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a362u0) s27a362u8

theorem row27a362n1 : Block 27 362 1 :=
  after_row 362 26 (by decide) s27a362u0

theorem s27a363u8 : After 27 363 8 18 :=
  after_end 363 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a363u8)

theorem s27a363u0 : After 27 363 0 26 :=
  after_step 363 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a363u0) s27a363u8

theorem row27a363n1 : Block 27 363 1 :=
  after_row 363 26 (by decide) s27a363u0

theorem s27a364u8 : After 27 364 8 18 :=
  after_end 364 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a364u8)

theorem s27a364u0 : After 27 364 0 26 :=
  after_step 364 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a364u0) s27a364u8

theorem row27a364n1 : Block 27 364 1 :=
  after_row 364 26 (by decide) s27a364u0

theorem row27a363n2 : Block 27 363 2 :=
  @merge 27 363 1 1 row27a363n1 row27a364n1

theorem row27a362n3 : Block 27 362 3 :=
  @merge 27 362 1 2 row27a362n1 row27a363n2

theorem row27a359n6 : Block 27 359 6 :=
  @merge 27 359 3 3 row27a359n3 row27a362n3

theorem s27a365u8 : After 27 365 8 18 :=
  after_end 365 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a365u8)

theorem s27a365u0 : After 27 365 0 26 :=
  after_step 365 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a365u0) s27a365u8

theorem row27a365n1 : Block 27 365 1 :=
  after_row 365 26 (by decide) s27a365u0

theorem s27a366u8 : After 27 366 8 18 :=
  after_end 366 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a366u8)

theorem s27a366u0 : After 27 366 0 26 :=
  after_step 366 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a366u0) s27a366u8

theorem row27a366n1 : Block 27 366 1 :=
  after_row 366 26 (by decide) s27a366u0

theorem s27a367u8 : After 27 367 8 18 :=
  after_end 367 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a367u8)

theorem s27a367u0 : After 27 367 0 26 :=
  after_step 367 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a367u0) s27a367u8

theorem row27a367n1 : Block 27 367 1 :=
  after_row 367 26 (by decide) s27a367u0

theorem row27a366n2 : Block 27 366 2 :=
  @merge 27 366 1 1 row27a366n1 row27a367n1

theorem row27a365n3 : Block 27 365 3 :=
  @merge 27 365 1 2 row27a365n1 row27a366n2

theorem s27a368u8 : After 27 368 8 18 :=
  after_end 368 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a368u8)

theorem s27a368u0 : After 27 368 0 26 :=
  after_step 368 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a368u0) s27a368u8

theorem row27a368n1 : Block 27 368 1 :=
  after_row 368 26 (by decide) s27a368u0

theorem s27a369u8 : After 27 369 8 18 :=
  after_end 369 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a369u8)

theorem s27a369u0 : After 27 369 0 26 :=
  after_step 369 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a369u0) s27a369u8

theorem row27a369n1 : Block 27 369 1 :=
  after_row 369 26 (by decide) s27a369u0

theorem s27a370u8 : After 27 370 8 18 :=
  after_end 370 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a370u8)

theorem s27a370u0 : After 27 370 0 26 :=
  after_step 370 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a370u0) s27a370u8

theorem row27a370n1 : Block 27 370 1 :=
  after_row 370 26 (by decide) s27a370u0

theorem row27a369n2 : Block 27 369 2 :=
  @merge 27 369 1 1 row27a369n1 row27a370n1

theorem row27a368n3 : Block 27 368 3 :=
  @merge 27 368 1 2 row27a368n1 row27a369n2

theorem row27a365n6 : Block 27 365 6 :=
  @merge 27 365 3 3 row27a365n3 row27a368n3

theorem row27a359n12 : Block 27 359 12 :=
  @merge 27 359 6 6 row27a359n6 row27a365n6

theorem row27a348n23 : Block 27 348 23 :=
  @merge 27 348 11 12 row27a348n11 row27a359n12

theorem row27a326n45 : Block 27 326 45 :=
  @merge 27 326 22 23 row27a326n22 row27a348n23

theorem s27a371u8 : After 27 371 8 18 :=
  after_end 371 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a371u8)

theorem s27a371u0 : After 27 371 0 26 :=
  after_step 371 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a371u0) s27a371u8

theorem row27a371n1 : Block 27 371 1 :=
  after_row 371 26 (by decide) s27a371u0

theorem s27a372u8 : After 27 372 8 18 :=
  after_end 372 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a372u8)

theorem s27a372u0 : After 27 372 0 26 :=
  after_step 372 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a372u0) s27a372u8

theorem row27a372n1 : Block 27 372 1 :=
  after_row 372 26 (by decide) s27a372u0

theorem row27a371n2 : Block 27 371 2 :=
  @merge 27 371 1 1 row27a371n1 row27a372n1

theorem s27a373u8 : After 27 373 8 18 :=
  after_end 373 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a373u8)

theorem s27a373u0 : After 27 373 0 26 :=
  after_step 373 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a373u0) s27a373u8

theorem row27a373n1 : Block 27 373 1 :=
  after_row 373 26 (by decide) s27a373u0

theorem s27a374u8 : After 27 374 8 18 :=
  after_end 374 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a374u8)

theorem s27a374u0 : After 27 374 0 26 :=
  after_step 374 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a374u0) s27a374u8

theorem row27a374n1 : Block 27 374 1 :=
  after_row 374 26 (by decide) s27a374u0

theorem row27a373n2 : Block 27 373 2 :=
  @merge 27 373 1 1 row27a373n1 row27a374n1

theorem row27a371n4 : Block 27 371 4 :=
  @merge 27 371 2 2 row27a371n2 row27a373n2

theorem s27a375u8 : After 27 375 8 18 :=
  after_end 375 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a375u8)

theorem s27a375u0 : After 27 375 0 26 :=
  after_step 375 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a375u0) s27a375u8

theorem row27a375n1 : Block 27 375 1 :=
  after_row 375 26 (by decide) s27a375u0

theorem s27a376u8 : After 27 376 8 18 :=
  after_end 376 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a376u8)

theorem s27a376u0 : After 27 376 0 26 :=
  after_step 376 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a376u0) s27a376u8

theorem row27a376n1 : Block 27 376 1 :=
  after_row 376 26 (by decide) s27a376u0

theorem row27a375n2 : Block 27 375 2 :=
  @merge 27 375 1 1 row27a375n1 row27a376n1

theorem s27a377u8 : After 27 377 8 18 :=
  after_end 377 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a377u8)

theorem s27a377u0 : After 27 377 0 26 :=
  after_step 377 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a377u0) s27a377u8

theorem row27a377n1 : Block 27 377 1 :=
  after_row 377 26 (by decide) s27a377u0

theorem s27a378u8 : After 27 378 8 18 :=
  after_end 378 8 18 (by decide) (by decide) (Light.liftFew Light.cs27a378u8)

theorem s27a378u0 : After 27 378 0 26 :=
  after_step 378 0 18 7 (by decide) (by decide) (Light.liftEarly Light.cs27a378u0) s27a378u8

theorem row27a378n1 : Block 27 378 1 :=
  after_row 378 26 (by decide) s27a378u0

theorem row27a377n2 : Block 27 377 2 :=
  @merge 27 377 1 1 row27a377n1 row27a378n1

theorem row27a375n4 : Block 27 375 4 :=
  @merge 27 375 2 2 row27a375n2 row27a377n2

theorem row27a371n8 : Block 27 371 8 :=
  @merge 27 371 4 4 row27a371n4 row27a375n4

theorem row27a56n90 : Block 27 56 90 :=
  @merge 27 56 45 45 row27a56n45 row27a101n45

theorem row27a146n90 : Block 27 146 90 :=
  @merge 27 146 45 45 row27a146n45 row27a191n45

theorem row27a56n180 : Block 27 56 180 :=
  @merge 27 56 90 90 row27a56n90 row27a146n90

theorem row27a236n90 : Block 27 236 90 :=
  @merge 27 236 45 45 row27a236n45 row27a281n45

theorem row27a326n53 : Block 27 326 53 :=
  @merge 27 326 45 8 row27a326n45 row27a371n8

theorem row27a236n143 : Block 27 236 143 :=
  @merge 27 236 90 53 row27a236n90 row27a326n53

theorem row27a56n323 : Block 27 56 323 :=
  @merge 27 56 180 143 row27a56n180 row27a236n143

end PathPeriods.SearchBatch
