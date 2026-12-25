module

public import PathPeriods.LightProof
public import PathPeriods.DataM28A58N45
public import PathPeriods.DataM28A103N45
public import PathPeriods.DataM28A148N45
public import PathPeriods.DataM28A193N45
public import PathPeriods.DataM28A238N45
public import PathPeriods.DataM28A283N45
public import PathPeriods.DataM28A328N45
public import PathPeriods.DataM28A373N20
public import PathPeriods.DataM29A60N45
public import PathPeriods.DataM29A105N45
public import PathPeriods.DataM29A150N45
public import PathPeriods.DataM29A195N45
public import PathPeriods.DataM29A240N45
public import PathPeriods.DataM29A285N45
public import PathPeriods.DataM29A330N45
public import PathPeriods.DataM29A375N32

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s28a58u0 : After 28 58 0 27 :=
  after_end 58 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a58u0)

theorem row28a58n1 : Block 28 58 1 :=
  after_row 58 27 (by decide) s28a58u0

theorem s28a59u0 : After 28 59 0 27 :=
  after_end 59 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a59u0)

theorem row28a59n1 : Block 28 59 1 :=
  after_row 59 27 (by decide) s28a59u0

theorem row28a58n2 : Block 28 58 2 :=
  @merge 28 58 1 1 row28a58n1 row28a59n1

theorem s28a60u0 : After 28 60 0 27 :=
  after_end 60 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a60u0)

theorem row28a60n1 : Block 28 60 1 :=
  after_row 60 27 (by decide) s28a60u0

theorem s28a61u0 : After 28 61 0 27 :=
  after_end 61 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a61u0)

theorem row28a61n1 : Block 28 61 1 :=
  after_row 61 27 (by decide) s28a61u0

theorem s28a62u0 : After 28 62 0 27 :=
  after_end 62 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a62u0)

theorem row28a62n1 : Block 28 62 1 :=
  after_row 62 27 (by decide) s28a62u0

theorem row28a61n2 : Block 28 61 2 :=
  @merge 28 61 1 1 row28a61n1 row28a62n1

theorem row28a60n3 : Block 28 60 3 :=
  @merge 28 60 1 2 row28a60n1 row28a61n2

theorem row28a58n5 : Block 28 58 5 :=
  @merge 28 58 2 3 row28a58n2 row28a60n3

theorem s28a63u0 : After 28 63 0 27 :=
  after_end 63 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a63u0)

theorem row28a63n1 : Block 28 63 1 :=
  after_row 63 27 (by decide) s28a63u0

theorem s28a64u0 : After 28 64 0 27 :=
  after_end 64 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a64u0)

theorem row28a64n1 : Block 28 64 1 :=
  after_row 64 27 (by decide) s28a64u0

theorem s28a65u0 : After 28 65 0 27 :=
  after_end 65 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a65u0)

theorem row28a65n1 : Block 28 65 1 :=
  after_row 65 27 (by decide) s28a65u0

theorem row28a64n2 : Block 28 64 2 :=
  @merge 28 64 1 1 row28a64n1 row28a65n1

theorem row28a63n3 : Block 28 63 3 :=
  @merge 28 63 1 2 row28a63n1 row28a64n2

theorem s28a66u0 : After 28 66 0 27 :=
  after_end 66 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a66u0)

theorem row28a66n1 : Block 28 66 1 :=
  after_row 66 27 (by decide) s28a66u0

theorem s28a67u0 : After 28 67 0 27 :=
  after_end 67 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a67u0)

theorem row28a67n1 : Block 28 67 1 :=
  after_row 67 27 (by decide) s28a67u0

theorem s28a68u0 : After 28 68 0 27 :=
  after_end 68 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a68u0)

theorem row28a68n1 : Block 28 68 1 :=
  after_row 68 27 (by decide) s28a68u0

theorem row28a67n2 : Block 28 67 2 :=
  @merge 28 67 1 1 row28a67n1 row28a68n1

theorem row28a66n3 : Block 28 66 3 :=
  @merge 28 66 1 2 row28a66n1 row28a67n2

theorem row28a63n6 : Block 28 63 6 :=
  @merge 28 63 3 3 row28a63n3 row28a66n3

theorem row28a58n11 : Block 28 58 11 :=
  @merge 28 58 5 6 row28a58n5 row28a63n6

theorem s28a69u0 : After 28 69 0 27 :=
  after_end 69 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a69u0)

theorem row28a69n1 : Block 28 69 1 :=
  after_row 69 27 (by decide) s28a69u0

theorem s28a70u0 : After 28 70 0 27 :=
  after_end 70 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a70u0)

theorem row28a70n1 : Block 28 70 1 :=
  after_row 70 27 (by decide) s28a70u0

theorem row28a69n2 : Block 28 69 2 :=
  @merge 28 69 1 1 row28a69n1 row28a70n1

theorem s28a71u0 : After 28 71 0 27 :=
  after_end 71 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a71u0)

theorem row28a71n1 : Block 28 71 1 :=
  after_row 71 27 (by decide) s28a71u0

theorem s28a72u0 : After 28 72 0 27 :=
  after_end 72 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a72u0)

theorem row28a72n1 : Block 28 72 1 :=
  after_row 72 27 (by decide) s28a72u0

theorem s28a73u0 : After 28 73 0 27 :=
  after_end 73 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a73u0)

theorem row28a73n1 : Block 28 73 1 :=
  after_row 73 27 (by decide) s28a73u0

theorem row28a72n2 : Block 28 72 2 :=
  @merge 28 72 1 1 row28a72n1 row28a73n1

theorem row28a71n3 : Block 28 71 3 :=
  @merge 28 71 1 2 row28a71n1 row28a72n2

theorem row28a69n5 : Block 28 69 5 :=
  @merge 28 69 2 3 row28a69n2 row28a71n3

theorem s28a74u0 : After 28 74 0 27 :=
  after_end 74 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a74u0)

theorem row28a74n1 : Block 28 74 1 :=
  after_row 74 27 (by decide) s28a74u0

theorem s28a75u0 : After 28 75 0 27 :=
  after_end 75 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a75u0)

theorem row28a75n1 : Block 28 75 1 :=
  after_row 75 27 (by decide) s28a75u0

theorem s28a76u0 : After 28 76 0 27 :=
  after_end 76 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a76u0)

theorem row28a76n1 : Block 28 76 1 :=
  after_row 76 27 (by decide) s28a76u0

theorem row28a75n2 : Block 28 75 2 :=
  @merge 28 75 1 1 row28a75n1 row28a76n1

theorem row28a74n3 : Block 28 74 3 :=
  @merge 28 74 1 2 row28a74n1 row28a75n2

theorem s28a77u0 : After 28 77 0 27 :=
  after_end 77 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a77u0)

theorem row28a77n1 : Block 28 77 1 :=
  after_row 77 27 (by decide) s28a77u0

theorem s28a78u0 : After 28 78 0 27 :=
  after_end 78 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a78u0)

theorem row28a78n1 : Block 28 78 1 :=
  after_row 78 27 (by decide) s28a78u0

theorem s28a79u0 : After 28 79 0 27 :=
  after_end 79 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a79u0)

theorem row28a79n1 : Block 28 79 1 :=
  after_row 79 27 (by decide) s28a79u0

theorem row28a78n2 : Block 28 78 2 :=
  @merge 28 78 1 1 row28a78n1 row28a79n1

theorem row28a77n3 : Block 28 77 3 :=
  @merge 28 77 1 2 row28a77n1 row28a78n2

theorem row28a74n6 : Block 28 74 6 :=
  @merge 28 74 3 3 row28a74n3 row28a77n3

theorem row28a69n11 : Block 28 69 11 :=
  @merge 28 69 5 6 row28a69n5 row28a74n6

theorem row28a58n22 : Block 28 58 22 :=
  @merge 28 58 11 11 row28a58n11 row28a69n11

theorem s28a80u0 : After 28 80 0 27 :=
  after_end 80 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a80u0)

theorem row28a80n1 : Block 28 80 1 :=
  after_row 80 27 (by decide) s28a80u0

theorem s28a81u0 : After 28 81 0 27 :=
  after_end 81 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a81u0)

theorem row28a81n1 : Block 28 81 1 :=
  after_row 81 27 (by decide) s28a81u0

theorem row28a80n2 : Block 28 80 2 :=
  @merge 28 80 1 1 row28a80n1 row28a81n1

theorem s28a82u0 : After 28 82 0 27 :=
  after_end 82 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a82u0)

theorem row28a82n1 : Block 28 82 1 :=
  after_row 82 27 (by decide) s28a82u0

theorem s28a83u0 : After 28 83 0 27 :=
  after_end 83 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a83u0)

theorem row28a83n1 : Block 28 83 1 :=
  after_row 83 27 (by decide) s28a83u0

theorem s28a84u0 : After 28 84 0 27 :=
  after_end 84 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a84u0)

theorem row28a84n1 : Block 28 84 1 :=
  after_row 84 27 (by decide) s28a84u0

theorem row28a83n2 : Block 28 83 2 :=
  @merge 28 83 1 1 row28a83n1 row28a84n1

theorem row28a82n3 : Block 28 82 3 :=
  @merge 28 82 1 2 row28a82n1 row28a83n2

theorem row28a80n5 : Block 28 80 5 :=
  @merge 28 80 2 3 row28a80n2 row28a82n3

theorem s28a85u0 : After 28 85 0 27 :=
  after_end 85 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a85u0)

theorem row28a85n1 : Block 28 85 1 :=
  after_row 85 27 (by decide) s28a85u0

theorem s28a86u0 : After 28 86 0 27 :=
  after_end 86 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a86u0)

theorem row28a86n1 : Block 28 86 1 :=
  after_row 86 27 (by decide) s28a86u0

theorem s28a87u0 : After 28 87 0 27 :=
  after_end 87 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a87u0)

theorem row28a87n1 : Block 28 87 1 :=
  after_row 87 27 (by decide) s28a87u0

theorem row28a86n2 : Block 28 86 2 :=
  @merge 28 86 1 1 row28a86n1 row28a87n1

theorem row28a85n3 : Block 28 85 3 :=
  @merge 28 85 1 2 row28a85n1 row28a86n2

theorem s28a88u0 : After 28 88 0 27 :=
  after_end 88 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a88u0)

theorem row28a88n1 : Block 28 88 1 :=
  after_row 88 27 (by decide) s28a88u0

theorem s28a89u0 : After 28 89 0 27 :=
  after_end 89 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a89u0)

theorem row28a89n1 : Block 28 89 1 :=
  after_row 89 27 (by decide) s28a89u0

theorem s28a90u0 : After 28 90 0 27 :=
  after_end 90 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a90u0)

theorem row28a90n1 : Block 28 90 1 :=
  after_row 90 27 (by decide) s28a90u0

theorem row28a89n2 : Block 28 89 2 :=
  @merge 28 89 1 1 row28a89n1 row28a90n1

theorem row28a88n3 : Block 28 88 3 :=
  @merge 28 88 1 2 row28a88n1 row28a89n2

theorem row28a85n6 : Block 28 85 6 :=
  @merge 28 85 3 3 row28a85n3 row28a88n3

theorem row28a80n11 : Block 28 80 11 :=
  @merge 28 80 5 6 row28a80n5 row28a85n6

theorem s28a91u0 : After 28 91 0 27 :=
  after_end 91 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a91u0)

theorem row28a91n1 : Block 28 91 1 :=
  after_row 91 27 (by decide) s28a91u0

theorem s28a92u0 : After 28 92 0 27 :=
  after_end 92 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a92u0)

theorem row28a92n1 : Block 28 92 1 :=
  after_row 92 27 (by decide) s28a92u0

theorem s28a93u0 : After 28 93 0 27 :=
  after_end 93 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a93u0)

theorem row28a93n1 : Block 28 93 1 :=
  after_row 93 27 (by decide) s28a93u0

theorem row28a92n2 : Block 28 92 2 :=
  @merge 28 92 1 1 row28a92n1 row28a93n1

theorem row28a91n3 : Block 28 91 3 :=
  @merge 28 91 1 2 row28a91n1 row28a92n2

theorem s28a94u0 : After 28 94 0 27 :=
  after_end 94 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a94u0)

theorem row28a94n1 : Block 28 94 1 :=
  after_row 94 27 (by decide) s28a94u0

theorem s28a95u0 : After 28 95 0 27 :=
  after_end 95 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a95u0)

theorem row28a95n1 : Block 28 95 1 :=
  after_row 95 27 (by decide) s28a95u0

theorem s28a96u0 : After 28 96 0 27 :=
  after_end 96 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a96u0)

theorem row28a96n1 : Block 28 96 1 :=
  after_row 96 27 (by decide) s28a96u0

theorem row28a95n2 : Block 28 95 2 :=
  @merge 28 95 1 1 row28a95n1 row28a96n1

theorem row28a94n3 : Block 28 94 3 :=
  @merge 28 94 1 2 row28a94n1 row28a95n2

theorem row28a91n6 : Block 28 91 6 :=
  @merge 28 91 3 3 row28a91n3 row28a94n3

theorem s28a97u0 : After 28 97 0 27 :=
  after_end 97 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a97u0)

theorem row28a97n1 : Block 28 97 1 :=
  after_row 97 27 (by decide) s28a97u0

theorem s28a98u0 : After 28 98 0 27 :=
  after_end 98 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a98u0)

theorem row28a98n1 : Block 28 98 1 :=
  after_row 98 27 (by decide) s28a98u0

theorem s28a99u0 : After 28 99 0 27 :=
  after_end 99 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a99u0)

theorem row28a99n1 : Block 28 99 1 :=
  after_row 99 27 (by decide) s28a99u0

theorem row28a98n2 : Block 28 98 2 :=
  @merge 28 98 1 1 row28a98n1 row28a99n1

theorem row28a97n3 : Block 28 97 3 :=
  @merge 28 97 1 2 row28a97n1 row28a98n2

theorem s28a100u0 : After 28 100 0 27 :=
  after_end 100 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a100u0)

theorem row28a100n1 : Block 28 100 1 :=
  after_row 100 27 (by decide) s28a100u0

theorem s28a101u0 : After 28 101 0 27 :=
  after_end 101 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a101u0)

theorem row28a101n1 : Block 28 101 1 :=
  after_row 101 27 (by decide) s28a101u0

theorem s28a102u0 : After 28 102 0 27 :=
  after_end 102 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a102u0)

theorem row28a102n1 : Block 28 102 1 :=
  after_row 102 27 (by decide) s28a102u0

theorem row28a101n2 : Block 28 101 2 :=
  @merge 28 101 1 1 row28a101n1 row28a102n1

theorem row28a100n3 : Block 28 100 3 :=
  @merge 28 100 1 2 row28a100n1 row28a101n2

theorem row28a97n6 : Block 28 97 6 :=
  @merge 28 97 3 3 row28a97n3 row28a100n3

theorem row28a91n12 : Block 28 91 12 :=
  @merge 28 91 6 6 row28a91n6 row28a97n6

theorem row28a80n23 : Block 28 80 23 :=
  @merge 28 80 11 12 row28a80n11 row28a91n12

theorem row28a58n45 : Block 28 58 45 :=
  @merge 28 58 22 23 row28a58n22 row28a80n23

theorem s28a103u0 : After 28 103 0 27 :=
  after_end 103 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a103u0)

theorem row28a103n1 : Block 28 103 1 :=
  after_row 103 27 (by decide) s28a103u0

theorem s28a104u0 : After 28 104 0 27 :=
  after_end 104 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a104u0)

theorem row28a104n1 : Block 28 104 1 :=
  after_row 104 27 (by decide) s28a104u0

theorem row28a103n2 : Block 28 103 2 :=
  @merge 28 103 1 1 row28a103n1 row28a104n1

theorem s28a105u0 : After 28 105 0 27 :=
  after_end 105 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a105u0)

theorem row28a105n1 : Block 28 105 1 :=
  after_row 105 27 (by decide) s28a105u0

theorem s28a106u0 : After 28 106 0 27 :=
  after_end 106 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a106u0)

theorem row28a106n1 : Block 28 106 1 :=
  after_row 106 27 (by decide) s28a106u0

theorem s28a107u0 : After 28 107 0 27 :=
  after_end 107 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a107u0)

theorem row28a107n1 : Block 28 107 1 :=
  after_row 107 27 (by decide) s28a107u0

theorem row28a106n2 : Block 28 106 2 :=
  @merge 28 106 1 1 row28a106n1 row28a107n1

theorem row28a105n3 : Block 28 105 3 :=
  @merge 28 105 1 2 row28a105n1 row28a106n2

theorem row28a103n5 : Block 28 103 5 :=
  @merge 28 103 2 3 row28a103n2 row28a105n3

theorem s28a108u0 : After 28 108 0 27 :=
  after_end 108 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a108u0)

theorem row28a108n1 : Block 28 108 1 :=
  after_row 108 27 (by decide) s28a108u0

theorem s28a109u0 : After 28 109 0 27 :=
  after_end 109 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a109u0)

theorem row28a109n1 : Block 28 109 1 :=
  after_row 109 27 (by decide) s28a109u0

theorem s28a110u0 : After 28 110 0 27 :=
  after_end 110 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a110u0)

theorem row28a110n1 : Block 28 110 1 :=
  after_row 110 27 (by decide) s28a110u0

theorem row28a109n2 : Block 28 109 2 :=
  @merge 28 109 1 1 row28a109n1 row28a110n1

theorem row28a108n3 : Block 28 108 3 :=
  @merge 28 108 1 2 row28a108n1 row28a109n2

theorem s28a111u0 : After 28 111 0 27 :=
  after_end 111 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a111u0)

theorem row28a111n1 : Block 28 111 1 :=
  after_row 111 27 (by decide) s28a111u0

theorem s28a112u0 : After 28 112 0 27 :=
  after_end 112 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a112u0)

theorem row28a112n1 : Block 28 112 1 :=
  after_row 112 27 (by decide) s28a112u0

theorem s28a113u0 : After 28 113 0 27 :=
  after_end 113 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a113u0)

theorem row28a113n1 : Block 28 113 1 :=
  after_row 113 27 (by decide) s28a113u0

theorem row28a112n2 : Block 28 112 2 :=
  @merge 28 112 1 1 row28a112n1 row28a113n1

theorem row28a111n3 : Block 28 111 3 :=
  @merge 28 111 1 2 row28a111n1 row28a112n2

theorem row28a108n6 : Block 28 108 6 :=
  @merge 28 108 3 3 row28a108n3 row28a111n3

theorem row28a103n11 : Block 28 103 11 :=
  @merge 28 103 5 6 row28a103n5 row28a108n6

theorem s28a114u0 : After 28 114 0 27 :=
  after_end 114 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a114u0)

theorem row28a114n1 : Block 28 114 1 :=
  after_row 114 27 (by decide) s28a114u0

theorem s28a115u0 : After 28 115 0 27 :=
  after_end 115 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a115u0)

theorem row28a115n1 : Block 28 115 1 :=
  after_row 115 27 (by decide) s28a115u0

theorem row28a114n2 : Block 28 114 2 :=
  @merge 28 114 1 1 row28a114n1 row28a115n1

theorem s28a116u0 : After 28 116 0 27 :=
  after_end 116 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a116u0)

theorem row28a116n1 : Block 28 116 1 :=
  after_row 116 27 (by decide) s28a116u0

theorem s28a117u0 : After 28 117 0 27 :=
  after_end 117 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a117u0)

theorem row28a117n1 : Block 28 117 1 :=
  after_row 117 27 (by decide) s28a117u0

theorem s28a118u0 : After 28 118 0 27 :=
  after_end 118 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a118u0)

theorem row28a118n1 : Block 28 118 1 :=
  after_row 118 27 (by decide) s28a118u0

theorem row28a117n2 : Block 28 117 2 :=
  @merge 28 117 1 1 row28a117n1 row28a118n1

theorem row28a116n3 : Block 28 116 3 :=
  @merge 28 116 1 2 row28a116n1 row28a117n2

theorem row28a114n5 : Block 28 114 5 :=
  @merge 28 114 2 3 row28a114n2 row28a116n3

theorem s28a119u0 : After 28 119 0 27 :=
  after_end 119 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a119u0)

theorem row28a119n1 : Block 28 119 1 :=
  after_row 119 27 (by decide) s28a119u0

theorem s28a120u0 : After 28 120 0 27 :=
  after_end 120 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a120u0)

theorem row28a120n1 : Block 28 120 1 :=
  after_row 120 27 (by decide) s28a120u0

theorem s28a121u0 : After 28 121 0 27 :=
  after_end 121 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a121u0)

theorem row28a121n1 : Block 28 121 1 :=
  after_row 121 27 (by decide) s28a121u0

theorem row28a120n2 : Block 28 120 2 :=
  @merge 28 120 1 1 row28a120n1 row28a121n1

theorem row28a119n3 : Block 28 119 3 :=
  @merge 28 119 1 2 row28a119n1 row28a120n2

theorem s28a122u0 : After 28 122 0 27 :=
  after_end 122 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a122u0)

theorem row28a122n1 : Block 28 122 1 :=
  after_row 122 27 (by decide) s28a122u0

theorem s28a123u0 : After 28 123 0 27 :=
  after_end 123 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a123u0)

theorem row28a123n1 : Block 28 123 1 :=
  after_row 123 27 (by decide) s28a123u0

theorem s28a124u0 : After 28 124 0 27 :=
  after_end 124 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a124u0)

theorem row28a124n1 : Block 28 124 1 :=
  after_row 124 27 (by decide) s28a124u0

theorem row28a123n2 : Block 28 123 2 :=
  @merge 28 123 1 1 row28a123n1 row28a124n1

theorem row28a122n3 : Block 28 122 3 :=
  @merge 28 122 1 2 row28a122n1 row28a123n2

theorem row28a119n6 : Block 28 119 6 :=
  @merge 28 119 3 3 row28a119n3 row28a122n3

theorem row28a114n11 : Block 28 114 11 :=
  @merge 28 114 5 6 row28a114n5 row28a119n6

theorem row28a103n22 : Block 28 103 22 :=
  @merge 28 103 11 11 row28a103n11 row28a114n11

theorem s28a125u0 : After 28 125 0 27 :=
  after_end 125 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a125u0)

theorem row28a125n1 : Block 28 125 1 :=
  after_row 125 27 (by decide) s28a125u0

theorem s28a126u0 : After 28 126 0 27 :=
  after_end 126 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a126u0)

theorem row28a126n1 : Block 28 126 1 :=
  after_row 126 27 (by decide) s28a126u0

theorem row28a125n2 : Block 28 125 2 :=
  @merge 28 125 1 1 row28a125n1 row28a126n1

theorem s28a127u0 : After 28 127 0 27 :=
  after_end 127 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a127u0)

theorem row28a127n1 : Block 28 127 1 :=
  after_row 127 27 (by decide) s28a127u0

theorem s28a128u0 : After 28 128 0 27 :=
  after_end 128 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a128u0)

theorem row28a128n1 : Block 28 128 1 :=
  after_row 128 27 (by decide) s28a128u0

theorem s28a129u0 : After 28 129 0 27 :=
  after_end 129 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a129u0)

theorem row28a129n1 : Block 28 129 1 :=
  after_row 129 27 (by decide) s28a129u0

theorem row28a128n2 : Block 28 128 2 :=
  @merge 28 128 1 1 row28a128n1 row28a129n1

theorem row28a127n3 : Block 28 127 3 :=
  @merge 28 127 1 2 row28a127n1 row28a128n2

theorem row28a125n5 : Block 28 125 5 :=
  @merge 28 125 2 3 row28a125n2 row28a127n3

theorem s28a130u0 : After 28 130 0 27 :=
  after_end 130 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a130u0)

theorem row28a130n1 : Block 28 130 1 :=
  after_row 130 27 (by decide) s28a130u0

theorem s28a131u0 : After 28 131 0 27 :=
  after_end 131 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a131u0)

theorem row28a131n1 : Block 28 131 1 :=
  after_row 131 27 (by decide) s28a131u0

theorem s28a132u0 : After 28 132 0 27 :=
  after_end 132 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a132u0)

theorem row28a132n1 : Block 28 132 1 :=
  after_row 132 27 (by decide) s28a132u0

theorem row28a131n2 : Block 28 131 2 :=
  @merge 28 131 1 1 row28a131n1 row28a132n1

theorem row28a130n3 : Block 28 130 3 :=
  @merge 28 130 1 2 row28a130n1 row28a131n2

theorem s28a133u0 : After 28 133 0 27 :=
  after_end 133 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a133u0)

theorem row28a133n1 : Block 28 133 1 :=
  after_row 133 27 (by decide) s28a133u0

theorem s28a134u0 : After 28 134 0 27 :=
  after_end 134 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a134u0)

theorem row28a134n1 : Block 28 134 1 :=
  after_row 134 27 (by decide) s28a134u0

theorem s28a135u0 : After 28 135 0 27 :=
  after_end 135 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a135u0)

theorem row28a135n1 : Block 28 135 1 :=
  after_row 135 27 (by decide) s28a135u0

theorem row28a134n2 : Block 28 134 2 :=
  @merge 28 134 1 1 row28a134n1 row28a135n1

theorem row28a133n3 : Block 28 133 3 :=
  @merge 28 133 1 2 row28a133n1 row28a134n2

theorem row28a130n6 : Block 28 130 6 :=
  @merge 28 130 3 3 row28a130n3 row28a133n3

theorem row28a125n11 : Block 28 125 11 :=
  @merge 28 125 5 6 row28a125n5 row28a130n6

theorem s28a136u0 : After 28 136 0 27 :=
  after_end 136 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a136u0)

theorem row28a136n1 : Block 28 136 1 :=
  after_row 136 27 (by decide) s28a136u0

theorem s28a137u0 : After 28 137 0 27 :=
  after_end 137 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a137u0)

theorem row28a137n1 : Block 28 137 1 :=
  after_row 137 27 (by decide) s28a137u0

theorem s28a138u0 : After 28 138 0 27 :=
  after_end 138 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a138u0)

theorem row28a138n1 : Block 28 138 1 :=
  after_row 138 27 (by decide) s28a138u0

theorem row28a137n2 : Block 28 137 2 :=
  @merge 28 137 1 1 row28a137n1 row28a138n1

theorem row28a136n3 : Block 28 136 3 :=
  @merge 28 136 1 2 row28a136n1 row28a137n2

theorem s28a139u0 : After 28 139 0 27 :=
  after_end 139 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a139u0)

theorem row28a139n1 : Block 28 139 1 :=
  after_row 139 27 (by decide) s28a139u0

theorem s28a140u0 : After 28 140 0 27 :=
  after_end 140 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a140u0)

theorem row28a140n1 : Block 28 140 1 :=
  after_row 140 27 (by decide) s28a140u0

theorem s28a141u0 : After 28 141 0 27 :=
  after_end 141 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a141u0)

theorem row28a141n1 : Block 28 141 1 :=
  after_row 141 27 (by decide) s28a141u0

theorem row28a140n2 : Block 28 140 2 :=
  @merge 28 140 1 1 row28a140n1 row28a141n1

theorem row28a139n3 : Block 28 139 3 :=
  @merge 28 139 1 2 row28a139n1 row28a140n2

theorem row28a136n6 : Block 28 136 6 :=
  @merge 28 136 3 3 row28a136n3 row28a139n3

theorem s28a142u0 : After 28 142 0 27 :=
  after_end 142 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a142u0)

theorem row28a142n1 : Block 28 142 1 :=
  after_row 142 27 (by decide) s28a142u0

theorem s28a143u0 : After 28 143 0 27 :=
  after_end 143 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a143u0)

theorem row28a143n1 : Block 28 143 1 :=
  after_row 143 27 (by decide) s28a143u0

theorem s28a144u0 : After 28 144 0 27 :=
  after_end 144 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a144u0)

theorem row28a144n1 : Block 28 144 1 :=
  after_row 144 27 (by decide) s28a144u0

theorem row28a143n2 : Block 28 143 2 :=
  @merge 28 143 1 1 row28a143n1 row28a144n1

theorem row28a142n3 : Block 28 142 3 :=
  @merge 28 142 1 2 row28a142n1 row28a143n2

theorem s28a145u0 : After 28 145 0 27 :=
  after_end 145 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a145u0)

theorem row28a145n1 : Block 28 145 1 :=
  after_row 145 27 (by decide) s28a145u0

theorem s28a146u0 : After 28 146 0 27 :=
  after_end 146 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a146u0)

theorem row28a146n1 : Block 28 146 1 :=
  after_row 146 27 (by decide) s28a146u0

theorem s28a147u0 : After 28 147 0 27 :=
  after_end 147 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a147u0)

theorem row28a147n1 : Block 28 147 1 :=
  after_row 147 27 (by decide) s28a147u0

theorem row28a146n2 : Block 28 146 2 :=
  @merge 28 146 1 1 row28a146n1 row28a147n1

theorem row28a145n3 : Block 28 145 3 :=
  @merge 28 145 1 2 row28a145n1 row28a146n2

theorem row28a142n6 : Block 28 142 6 :=
  @merge 28 142 3 3 row28a142n3 row28a145n3

theorem row28a136n12 : Block 28 136 12 :=
  @merge 28 136 6 6 row28a136n6 row28a142n6

theorem row28a125n23 : Block 28 125 23 :=
  @merge 28 125 11 12 row28a125n11 row28a136n12

theorem row28a103n45 : Block 28 103 45 :=
  @merge 28 103 22 23 row28a103n22 row28a125n23

theorem s28a148u0 : After 28 148 0 27 :=
  after_end 148 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a148u0)

theorem row28a148n1 : Block 28 148 1 :=
  after_row 148 27 (by decide) s28a148u0

theorem s28a149u0 : After 28 149 0 27 :=
  after_end 149 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a149u0)

theorem row28a149n1 : Block 28 149 1 :=
  after_row 149 27 (by decide) s28a149u0

theorem row28a148n2 : Block 28 148 2 :=
  @merge 28 148 1 1 row28a148n1 row28a149n1

theorem s28a150u0 : After 28 150 0 27 :=
  after_end 150 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a150u0)

theorem row28a150n1 : Block 28 150 1 :=
  after_row 150 27 (by decide) s28a150u0

theorem s28a151u0 : After 28 151 0 27 :=
  after_end 151 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a151u0)

theorem row28a151n1 : Block 28 151 1 :=
  after_row 151 27 (by decide) s28a151u0

theorem s28a152u0 : After 28 152 0 27 :=
  after_end 152 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a152u0)

theorem row28a152n1 : Block 28 152 1 :=
  after_row 152 27 (by decide) s28a152u0

theorem row28a151n2 : Block 28 151 2 :=
  @merge 28 151 1 1 row28a151n1 row28a152n1

theorem row28a150n3 : Block 28 150 3 :=
  @merge 28 150 1 2 row28a150n1 row28a151n2

theorem row28a148n5 : Block 28 148 5 :=
  @merge 28 148 2 3 row28a148n2 row28a150n3

theorem s28a153u0 : After 28 153 0 27 :=
  after_end 153 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a153u0)

theorem row28a153n1 : Block 28 153 1 :=
  after_row 153 27 (by decide) s28a153u0

theorem s28a154u0 : After 28 154 0 27 :=
  after_end 154 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a154u0)

theorem row28a154n1 : Block 28 154 1 :=
  after_row 154 27 (by decide) s28a154u0

theorem s28a155u0 : After 28 155 0 27 :=
  after_end 155 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a155u0)

theorem row28a155n1 : Block 28 155 1 :=
  after_row 155 27 (by decide) s28a155u0

theorem row28a154n2 : Block 28 154 2 :=
  @merge 28 154 1 1 row28a154n1 row28a155n1

theorem row28a153n3 : Block 28 153 3 :=
  @merge 28 153 1 2 row28a153n1 row28a154n2

theorem s28a156u0 : After 28 156 0 27 :=
  after_end 156 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a156u0)

theorem row28a156n1 : Block 28 156 1 :=
  after_row 156 27 (by decide) s28a156u0

theorem s28a157u0 : After 28 157 0 27 :=
  after_end 157 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a157u0)

theorem row28a157n1 : Block 28 157 1 :=
  after_row 157 27 (by decide) s28a157u0

theorem s28a158u0 : After 28 158 0 27 :=
  after_end 158 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a158u0)

theorem row28a158n1 : Block 28 158 1 :=
  after_row 158 27 (by decide) s28a158u0

theorem row28a157n2 : Block 28 157 2 :=
  @merge 28 157 1 1 row28a157n1 row28a158n1

theorem row28a156n3 : Block 28 156 3 :=
  @merge 28 156 1 2 row28a156n1 row28a157n2

theorem row28a153n6 : Block 28 153 6 :=
  @merge 28 153 3 3 row28a153n3 row28a156n3

theorem row28a148n11 : Block 28 148 11 :=
  @merge 28 148 5 6 row28a148n5 row28a153n6

theorem s28a159u0 : After 28 159 0 27 :=
  after_end 159 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a159u0)

theorem row28a159n1 : Block 28 159 1 :=
  after_row 159 27 (by decide) s28a159u0

theorem s28a160u0 : After 28 160 0 27 :=
  after_end 160 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a160u0)

theorem row28a160n1 : Block 28 160 1 :=
  after_row 160 27 (by decide) s28a160u0

theorem row28a159n2 : Block 28 159 2 :=
  @merge 28 159 1 1 row28a159n1 row28a160n1

theorem s28a161u0 : After 28 161 0 27 :=
  after_end 161 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a161u0)

theorem row28a161n1 : Block 28 161 1 :=
  after_row 161 27 (by decide) s28a161u0

theorem s28a162u0 : After 28 162 0 27 :=
  after_end 162 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a162u0)

theorem row28a162n1 : Block 28 162 1 :=
  after_row 162 27 (by decide) s28a162u0

theorem s28a163u0 : After 28 163 0 27 :=
  after_end 163 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a163u0)

theorem row28a163n1 : Block 28 163 1 :=
  after_row 163 27 (by decide) s28a163u0

theorem row28a162n2 : Block 28 162 2 :=
  @merge 28 162 1 1 row28a162n1 row28a163n1

theorem row28a161n3 : Block 28 161 3 :=
  @merge 28 161 1 2 row28a161n1 row28a162n2

theorem row28a159n5 : Block 28 159 5 :=
  @merge 28 159 2 3 row28a159n2 row28a161n3

theorem s28a164u0 : After 28 164 0 27 :=
  after_end 164 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a164u0)

theorem row28a164n1 : Block 28 164 1 :=
  after_row 164 27 (by decide) s28a164u0

theorem s28a165u0 : After 28 165 0 27 :=
  after_end 165 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a165u0)

theorem row28a165n1 : Block 28 165 1 :=
  after_row 165 27 (by decide) s28a165u0

theorem s28a166u0 : After 28 166 0 27 :=
  after_end 166 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a166u0)

theorem row28a166n1 : Block 28 166 1 :=
  after_row 166 27 (by decide) s28a166u0

theorem row28a165n2 : Block 28 165 2 :=
  @merge 28 165 1 1 row28a165n1 row28a166n1

theorem row28a164n3 : Block 28 164 3 :=
  @merge 28 164 1 2 row28a164n1 row28a165n2

theorem s28a167u0 : After 28 167 0 27 :=
  after_end 167 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a167u0)

theorem row28a167n1 : Block 28 167 1 :=
  after_row 167 27 (by decide) s28a167u0

theorem s28a168u0 : After 28 168 0 27 :=
  after_end 168 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a168u0)

theorem row28a168n1 : Block 28 168 1 :=
  after_row 168 27 (by decide) s28a168u0

theorem s28a169u0 : After 28 169 0 27 :=
  after_end 169 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a169u0)

theorem row28a169n1 : Block 28 169 1 :=
  after_row 169 27 (by decide) s28a169u0

theorem row28a168n2 : Block 28 168 2 :=
  @merge 28 168 1 1 row28a168n1 row28a169n1

theorem row28a167n3 : Block 28 167 3 :=
  @merge 28 167 1 2 row28a167n1 row28a168n2

theorem row28a164n6 : Block 28 164 6 :=
  @merge 28 164 3 3 row28a164n3 row28a167n3

theorem row28a159n11 : Block 28 159 11 :=
  @merge 28 159 5 6 row28a159n5 row28a164n6

theorem row28a148n22 : Block 28 148 22 :=
  @merge 28 148 11 11 row28a148n11 row28a159n11

theorem s28a170u0 : After 28 170 0 27 :=
  after_end 170 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a170u0)

theorem row28a170n1 : Block 28 170 1 :=
  after_row 170 27 (by decide) s28a170u0

theorem s28a171u0 : After 28 171 0 27 :=
  after_end 171 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a171u0)

theorem row28a171n1 : Block 28 171 1 :=
  after_row 171 27 (by decide) s28a171u0

theorem row28a170n2 : Block 28 170 2 :=
  @merge 28 170 1 1 row28a170n1 row28a171n1

theorem s28a172u0 : After 28 172 0 27 :=
  after_end 172 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a172u0)

theorem row28a172n1 : Block 28 172 1 :=
  after_row 172 27 (by decide) s28a172u0

theorem s28a173u0 : After 28 173 0 27 :=
  after_end 173 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a173u0)

theorem row28a173n1 : Block 28 173 1 :=
  after_row 173 27 (by decide) s28a173u0

theorem s28a174u0 : After 28 174 0 27 :=
  after_end 174 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a174u0)

theorem row28a174n1 : Block 28 174 1 :=
  after_row 174 27 (by decide) s28a174u0

theorem row28a173n2 : Block 28 173 2 :=
  @merge 28 173 1 1 row28a173n1 row28a174n1

theorem row28a172n3 : Block 28 172 3 :=
  @merge 28 172 1 2 row28a172n1 row28a173n2

theorem row28a170n5 : Block 28 170 5 :=
  @merge 28 170 2 3 row28a170n2 row28a172n3

theorem s28a175u0 : After 28 175 0 27 :=
  after_end 175 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a175u0)

theorem row28a175n1 : Block 28 175 1 :=
  after_row 175 27 (by decide) s28a175u0

theorem s28a176u0 : After 28 176 0 27 :=
  after_end 176 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a176u0)

theorem row28a176n1 : Block 28 176 1 :=
  after_row 176 27 (by decide) s28a176u0

theorem s28a177u0 : After 28 177 0 27 :=
  after_end 177 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a177u0)

theorem row28a177n1 : Block 28 177 1 :=
  after_row 177 27 (by decide) s28a177u0

theorem row28a176n2 : Block 28 176 2 :=
  @merge 28 176 1 1 row28a176n1 row28a177n1

theorem row28a175n3 : Block 28 175 3 :=
  @merge 28 175 1 2 row28a175n1 row28a176n2

theorem s28a178u0 : After 28 178 0 27 :=
  after_end 178 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a178u0)

theorem row28a178n1 : Block 28 178 1 :=
  after_row 178 27 (by decide) s28a178u0

theorem s28a179u0 : After 28 179 0 27 :=
  after_end 179 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a179u0)

theorem row28a179n1 : Block 28 179 1 :=
  after_row 179 27 (by decide) s28a179u0

theorem s28a180u0 : After 28 180 0 27 :=
  after_end 180 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a180u0)

theorem row28a180n1 : Block 28 180 1 :=
  after_row 180 27 (by decide) s28a180u0

theorem row28a179n2 : Block 28 179 2 :=
  @merge 28 179 1 1 row28a179n1 row28a180n1

theorem row28a178n3 : Block 28 178 3 :=
  @merge 28 178 1 2 row28a178n1 row28a179n2

theorem row28a175n6 : Block 28 175 6 :=
  @merge 28 175 3 3 row28a175n3 row28a178n3

theorem row28a170n11 : Block 28 170 11 :=
  @merge 28 170 5 6 row28a170n5 row28a175n6

theorem s28a181u0 : After 28 181 0 27 :=
  after_end 181 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a181u0)

theorem row28a181n1 : Block 28 181 1 :=
  after_row 181 27 (by decide) s28a181u0

theorem s28a182u0 : After 28 182 0 27 :=
  after_end 182 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a182u0)

theorem row28a182n1 : Block 28 182 1 :=
  after_row 182 27 (by decide) s28a182u0

theorem s28a183u0 : After 28 183 0 27 :=
  after_end 183 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a183u0)

theorem row28a183n1 : Block 28 183 1 :=
  after_row 183 27 (by decide) s28a183u0

theorem row28a182n2 : Block 28 182 2 :=
  @merge 28 182 1 1 row28a182n1 row28a183n1

theorem row28a181n3 : Block 28 181 3 :=
  @merge 28 181 1 2 row28a181n1 row28a182n2

theorem s28a184u0 : After 28 184 0 27 :=
  after_end 184 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a184u0)

theorem row28a184n1 : Block 28 184 1 :=
  after_row 184 27 (by decide) s28a184u0

theorem s28a185u0 : After 28 185 0 27 :=
  after_end 185 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a185u0)

theorem row28a185n1 : Block 28 185 1 :=
  after_row 185 27 (by decide) s28a185u0

theorem s28a186u0 : After 28 186 0 27 :=
  after_end 186 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a186u0)

theorem row28a186n1 : Block 28 186 1 :=
  after_row 186 27 (by decide) s28a186u0

theorem row28a185n2 : Block 28 185 2 :=
  @merge 28 185 1 1 row28a185n1 row28a186n1

theorem row28a184n3 : Block 28 184 3 :=
  @merge 28 184 1 2 row28a184n1 row28a185n2

theorem row28a181n6 : Block 28 181 6 :=
  @merge 28 181 3 3 row28a181n3 row28a184n3

theorem s28a187u0 : After 28 187 0 27 :=
  after_end 187 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a187u0)

theorem row28a187n1 : Block 28 187 1 :=
  after_row 187 27 (by decide) s28a187u0

theorem s28a188u0 : After 28 188 0 27 :=
  after_end 188 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a188u0)

theorem row28a188n1 : Block 28 188 1 :=
  after_row 188 27 (by decide) s28a188u0

theorem s28a189u0 : After 28 189 0 27 :=
  after_end 189 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a189u0)

theorem row28a189n1 : Block 28 189 1 :=
  after_row 189 27 (by decide) s28a189u0

theorem row28a188n2 : Block 28 188 2 :=
  @merge 28 188 1 1 row28a188n1 row28a189n1

theorem row28a187n3 : Block 28 187 3 :=
  @merge 28 187 1 2 row28a187n1 row28a188n2

theorem s28a190u0 : After 28 190 0 27 :=
  after_end 190 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a190u0)

theorem row28a190n1 : Block 28 190 1 :=
  after_row 190 27 (by decide) s28a190u0

theorem s28a191u0 : After 28 191 0 27 :=
  after_end 191 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a191u0)

theorem row28a191n1 : Block 28 191 1 :=
  after_row 191 27 (by decide) s28a191u0

theorem s28a192u0 : After 28 192 0 27 :=
  after_end 192 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a192u0)

theorem row28a192n1 : Block 28 192 1 :=
  after_row 192 27 (by decide) s28a192u0

theorem row28a191n2 : Block 28 191 2 :=
  @merge 28 191 1 1 row28a191n1 row28a192n1

theorem row28a190n3 : Block 28 190 3 :=
  @merge 28 190 1 2 row28a190n1 row28a191n2

theorem row28a187n6 : Block 28 187 6 :=
  @merge 28 187 3 3 row28a187n3 row28a190n3

theorem row28a181n12 : Block 28 181 12 :=
  @merge 28 181 6 6 row28a181n6 row28a187n6

theorem row28a170n23 : Block 28 170 23 :=
  @merge 28 170 11 12 row28a170n11 row28a181n12

theorem row28a148n45 : Block 28 148 45 :=
  @merge 28 148 22 23 row28a148n22 row28a170n23

theorem s28a193u0 : After 28 193 0 27 :=
  after_end 193 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a193u0)

theorem row28a193n1 : Block 28 193 1 :=
  after_row 193 27 (by decide) s28a193u0

theorem s28a194u0 : After 28 194 0 27 :=
  after_end 194 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a194u0)

theorem row28a194n1 : Block 28 194 1 :=
  after_row 194 27 (by decide) s28a194u0

theorem row28a193n2 : Block 28 193 2 :=
  @merge 28 193 1 1 row28a193n1 row28a194n1

theorem s28a195u0 : After 28 195 0 27 :=
  after_end 195 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a195u0)

theorem row28a195n1 : Block 28 195 1 :=
  after_row 195 27 (by decide) s28a195u0

theorem s28a196u0 : After 28 196 0 27 :=
  after_end 196 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a196u0)

theorem row28a196n1 : Block 28 196 1 :=
  after_row 196 27 (by decide) s28a196u0

theorem s28a197u0 : After 28 197 0 27 :=
  after_end 197 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a197u0)

theorem row28a197n1 : Block 28 197 1 :=
  after_row 197 27 (by decide) s28a197u0

theorem row28a196n2 : Block 28 196 2 :=
  @merge 28 196 1 1 row28a196n1 row28a197n1

theorem row28a195n3 : Block 28 195 3 :=
  @merge 28 195 1 2 row28a195n1 row28a196n2

theorem row28a193n5 : Block 28 193 5 :=
  @merge 28 193 2 3 row28a193n2 row28a195n3

theorem s28a198u0 : After 28 198 0 27 :=
  after_end 198 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a198u0)

theorem row28a198n1 : Block 28 198 1 :=
  after_row 198 27 (by decide) s28a198u0

theorem s28a199u0 : After 28 199 0 27 :=
  after_end 199 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a199u0)

theorem row28a199n1 : Block 28 199 1 :=
  after_row 199 27 (by decide) s28a199u0

theorem s28a200u0 : After 28 200 0 27 :=
  after_end 200 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a200u0)

theorem row28a200n1 : Block 28 200 1 :=
  after_row 200 27 (by decide) s28a200u0

theorem row28a199n2 : Block 28 199 2 :=
  @merge 28 199 1 1 row28a199n1 row28a200n1

theorem row28a198n3 : Block 28 198 3 :=
  @merge 28 198 1 2 row28a198n1 row28a199n2

theorem s28a201u0 : After 28 201 0 27 :=
  after_end 201 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a201u0)

theorem row28a201n1 : Block 28 201 1 :=
  after_row 201 27 (by decide) s28a201u0

theorem s28a202u0 : After 28 202 0 27 :=
  after_end 202 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a202u0)

theorem row28a202n1 : Block 28 202 1 :=
  after_row 202 27 (by decide) s28a202u0

theorem s28a203u0 : After 28 203 0 27 :=
  after_end 203 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a203u0)

theorem row28a203n1 : Block 28 203 1 :=
  after_row 203 27 (by decide) s28a203u0

theorem row28a202n2 : Block 28 202 2 :=
  @merge 28 202 1 1 row28a202n1 row28a203n1

theorem row28a201n3 : Block 28 201 3 :=
  @merge 28 201 1 2 row28a201n1 row28a202n2

theorem row28a198n6 : Block 28 198 6 :=
  @merge 28 198 3 3 row28a198n3 row28a201n3

theorem row28a193n11 : Block 28 193 11 :=
  @merge 28 193 5 6 row28a193n5 row28a198n6

theorem s28a204u0 : After 28 204 0 27 :=
  after_end 204 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a204u0)

theorem row28a204n1 : Block 28 204 1 :=
  after_row 204 27 (by decide) s28a204u0

theorem s28a205u0 : After 28 205 0 27 :=
  after_end 205 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a205u0)

theorem row28a205n1 : Block 28 205 1 :=
  after_row 205 27 (by decide) s28a205u0

theorem row28a204n2 : Block 28 204 2 :=
  @merge 28 204 1 1 row28a204n1 row28a205n1

theorem s28a206u0 : After 28 206 0 27 :=
  after_end 206 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a206u0)

theorem row28a206n1 : Block 28 206 1 :=
  after_row 206 27 (by decide) s28a206u0

theorem s28a207u0 : After 28 207 0 27 :=
  after_end 207 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a207u0)

theorem row28a207n1 : Block 28 207 1 :=
  after_row 207 27 (by decide) s28a207u0

theorem s28a208u0 : After 28 208 0 27 :=
  after_end 208 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a208u0)

theorem row28a208n1 : Block 28 208 1 :=
  after_row 208 27 (by decide) s28a208u0

theorem row28a207n2 : Block 28 207 2 :=
  @merge 28 207 1 1 row28a207n1 row28a208n1

theorem row28a206n3 : Block 28 206 3 :=
  @merge 28 206 1 2 row28a206n1 row28a207n2

theorem row28a204n5 : Block 28 204 5 :=
  @merge 28 204 2 3 row28a204n2 row28a206n3

theorem s28a209u0 : After 28 209 0 27 :=
  after_end 209 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a209u0)

theorem row28a209n1 : Block 28 209 1 :=
  after_row 209 27 (by decide) s28a209u0

theorem s28a210u0 : After 28 210 0 27 :=
  after_end 210 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a210u0)

theorem row28a210n1 : Block 28 210 1 :=
  after_row 210 27 (by decide) s28a210u0

theorem s28a211u0 : After 28 211 0 27 :=
  after_end 211 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a211u0)

theorem row28a211n1 : Block 28 211 1 :=
  after_row 211 27 (by decide) s28a211u0

theorem row28a210n2 : Block 28 210 2 :=
  @merge 28 210 1 1 row28a210n1 row28a211n1

theorem row28a209n3 : Block 28 209 3 :=
  @merge 28 209 1 2 row28a209n1 row28a210n2

theorem s28a212u0 : After 28 212 0 27 :=
  after_end 212 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a212u0)

theorem row28a212n1 : Block 28 212 1 :=
  after_row 212 27 (by decide) s28a212u0

theorem s28a213u0 : After 28 213 0 27 :=
  after_end 213 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a213u0)

theorem row28a213n1 : Block 28 213 1 :=
  after_row 213 27 (by decide) s28a213u0

theorem s28a214u0 : After 28 214 0 27 :=
  after_end 214 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a214u0)

theorem row28a214n1 : Block 28 214 1 :=
  after_row 214 27 (by decide) s28a214u0

theorem row28a213n2 : Block 28 213 2 :=
  @merge 28 213 1 1 row28a213n1 row28a214n1

theorem row28a212n3 : Block 28 212 3 :=
  @merge 28 212 1 2 row28a212n1 row28a213n2

theorem row28a209n6 : Block 28 209 6 :=
  @merge 28 209 3 3 row28a209n3 row28a212n3

theorem row28a204n11 : Block 28 204 11 :=
  @merge 28 204 5 6 row28a204n5 row28a209n6

theorem row28a193n22 : Block 28 193 22 :=
  @merge 28 193 11 11 row28a193n11 row28a204n11

theorem s28a215u0 : After 28 215 0 27 :=
  after_end 215 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a215u0)

theorem row28a215n1 : Block 28 215 1 :=
  after_row 215 27 (by decide) s28a215u0

theorem s28a216u0 : After 28 216 0 27 :=
  after_end 216 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a216u0)

theorem row28a216n1 : Block 28 216 1 :=
  after_row 216 27 (by decide) s28a216u0

theorem row28a215n2 : Block 28 215 2 :=
  @merge 28 215 1 1 row28a215n1 row28a216n1

theorem s28a217u0 : After 28 217 0 27 :=
  after_end 217 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a217u0)

theorem row28a217n1 : Block 28 217 1 :=
  after_row 217 27 (by decide) s28a217u0

theorem s28a218u0 : After 28 218 0 27 :=
  after_end 218 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a218u0)

theorem row28a218n1 : Block 28 218 1 :=
  after_row 218 27 (by decide) s28a218u0

theorem s28a219u0 : After 28 219 0 27 :=
  after_end 219 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a219u0)

theorem row28a219n1 : Block 28 219 1 :=
  after_row 219 27 (by decide) s28a219u0

theorem row28a218n2 : Block 28 218 2 :=
  @merge 28 218 1 1 row28a218n1 row28a219n1

theorem row28a217n3 : Block 28 217 3 :=
  @merge 28 217 1 2 row28a217n1 row28a218n2

theorem row28a215n5 : Block 28 215 5 :=
  @merge 28 215 2 3 row28a215n2 row28a217n3

theorem s28a220u0 : After 28 220 0 27 :=
  after_end 220 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a220u0)

theorem row28a220n1 : Block 28 220 1 :=
  after_row 220 27 (by decide) s28a220u0

theorem s28a221u0 : After 28 221 0 27 :=
  after_end 221 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a221u0)

theorem row28a221n1 : Block 28 221 1 :=
  after_row 221 27 (by decide) s28a221u0

theorem s28a222u0 : After 28 222 0 27 :=
  after_end 222 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a222u0)

theorem row28a222n1 : Block 28 222 1 :=
  after_row 222 27 (by decide) s28a222u0

theorem row28a221n2 : Block 28 221 2 :=
  @merge 28 221 1 1 row28a221n1 row28a222n1

theorem row28a220n3 : Block 28 220 3 :=
  @merge 28 220 1 2 row28a220n1 row28a221n2

theorem s28a223u0 : After 28 223 0 27 :=
  after_end 223 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a223u0)

theorem row28a223n1 : Block 28 223 1 :=
  after_row 223 27 (by decide) s28a223u0

theorem s28a224u0 : After 28 224 0 27 :=
  after_end 224 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a224u0)

theorem row28a224n1 : Block 28 224 1 :=
  after_row 224 27 (by decide) s28a224u0

theorem s28a225u0 : After 28 225 0 27 :=
  after_end 225 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a225u0)

theorem row28a225n1 : Block 28 225 1 :=
  after_row 225 27 (by decide) s28a225u0

theorem row28a224n2 : Block 28 224 2 :=
  @merge 28 224 1 1 row28a224n1 row28a225n1

theorem row28a223n3 : Block 28 223 3 :=
  @merge 28 223 1 2 row28a223n1 row28a224n2

theorem row28a220n6 : Block 28 220 6 :=
  @merge 28 220 3 3 row28a220n3 row28a223n3

theorem row28a215n11 : Block 28 215 11 :=
  @merge 28 215 5 6 row28a215n5 row28a220n6

theorem s28a226u0 : After 28 226 0 27 :=
  after_end 226 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a226u0)

theorem row28a226n1 : Block 28 226 1 :=
  after_row 226 27 (by decide) s28a226u0

theorem s28a227u0 : After 28 227 0 27 :=
  after_end 227 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a227u0)

theorem row28a227n1 : Block 28 227 1 :=
  after_row 227 27 (by decide) s28a227u0

theorem s28a228u0 : After 28 228 0 27 :=
  after_end 228 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a228u0)

theorem row28a228n1 : Block 28 228 1 :=
  after_row 228 27 (by decide) s28a228u0

theorem row28a227n2 : Block 28 227 2 :=
  @merge 28 227 1 1 row28a227n1 row28a228n1

theorem row28a226n3 : Block 28 226 3 :=
  @merge 28 226 1 2 row28a226n1 row28a227n2

theorem s28a229u0 : After 28 229 0 27 :=
  after_end 229 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a229u0)

theorem row28a229n1 : Block 28 229 1 :=
  after_row 229 27 (by decide) s28a229u0

theorem s28a230u0 : After 28 230 0 27 :=
  after_end 230 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a230u0)

theorem row28a230n1 : Block 28 230 1 :=
  after_row 230 27 (by decide) s28a230u0

theorem s28a231u0 : After 28 231 0 27 :=
  after_end 231 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a231u0)

theorem row28a231n1 : Block 28 231 1 :=
  after_row 231 27 (by decide) s28a231u0

theorem row28a230n2 : Block 28 230 2 :=
  @merge 28 230 1 1 row28a230n1 row28a231n1

theorem row28a229n3 : Block 28 229 3 :=
  @merge 28 229 1 2 row28a229n1 row28a230n2

theorem row28a226n6 : Block 28 226 6 :=
  @merge 28 226 3 3 row28a226n3 row28a229n3

theorem s28a232u0 : After 28 232 0 27 :=
  after_end 232 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a232u0)

theorem row28a232n1 : Block 28 232 1 :=
  after_row 232 27 (by decide) s28a232u0

theorem s28a233u0 : After 28 233 0 27 :=
  after_end 233 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a233u0)

theorem row28a233n1 : Block 28 233 1 :=
  after_row 233 27 (by decide) s28a233u0

theorem s28a234u0 : After 28 234 0 27 :=
  after_end 234 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a234u0)

theorem row28a234n1 : Block 28 234 1 :=
  after_row 234 27 (by decide) s28a234u0

theorem row28a233n2 : Block 28 233 2 :=
  @merge 28 233 1 1 row28a233n1 row28a234n1

theorem row28a232n3 : Block 28 232 3 :=
  @merge 28 232 1 2 row28a232n1 row28a233n2

theorem s28a235u0 : After 28 235 0 27 :=
  after_end 235 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a235u0)

theorem row28a235n1 : Block 28 235 1 :=
  after_row 235 27 (by decide) s28a235u0

theorem s28a236u0 : After 28 236 0 27 :=
  after_end 236 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a236u0)

theorem row28a236n1 : Block 28 236 1 :=
  after_row 236 27 (by decide) s28a236u0

theorem s28a237u0 : After 28 237 0 27 :=
  after_end 237 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a237u0)

theorem row28a237n1 : Block 28 237 1 :=
  after_row 237 27 (by decide) s28a237u0

theorem row28a236n2 : Block 28 236 2 :=
  @merge 28 236 1 1 row28a236n1 row28a237n1

theorem row28a235n3 : Block 28 235 3 :=
  @merge 28 235 1 2 row28a235n1 row28a236n2

theorem row28a232n6 : Block 28 232 6 :=
  @merge 28 232 3 3 row28a232n3 row28a235n3

theorem row28a226n12 : Block 28 226 12 :=
  @merge 28 226 6 6 row28a226n6 row28a232n6

theorem row28a215n23 : Block 28 215 23 :=
  @merge 28 215 11 12 row28a215n11 row28a226n12

theorem row28a193n45 : Block 28 193 45 :=
  @merge 28 193 22 23 row28a193n22 row28a215n23

theorem s28a238u0 : After 28 238 0 27 :=
  after_end 238 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a238u0)

theorem row28a238n1 : Block 28 238 1 :=
  after_row 238 27 (by decide) s28a238u0

theorem s28a239u0 : After 28 239 0 27 :=
  after_end 239 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a239u0)

theorem row28a239n1 : Block 28 239 1 :=
  after_row 239 27 (by decide) s28a239u0

theorem row28a238n2 : Block 28 238 2 :=
  @merge 28 238 1 1 row28a238n1 row28a239n1

theorem s28a240u0 : After 28 240 0 27 :=
  after_end 240 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a240u0)

theorem row28a240n1 : Block 28 240 1 :=
  after_row 240 27 (by decide) s28a240u0

theorem s28a241u0 : After 28 241 0 27 :=
  after_end 241 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a241u0)

theorem row28a241n1 : Block 28 241 1 :=
  after_row 241 27 (by decide) s28a241u0

theorem s28a242u0 : After 28 242 0 27 :=
  after_end 242 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a242u0)

theorem row28a242n1 : Block 28 242 1 :=
  after_row 242 27 (by decide) s28a242u0

theorem row28a241n2 : Block 28 241 2 :=
  @merge 28 241 1 1 row28a241n1 row28a242n1

theorem row28a240n3 : Block 28 240 3 :=
  @merge 28 240 1 2 row28a240n1 row28a241n2

theorem row28a238n5 : Block 28 238 5 :=
  @merge 28 238 2 3 row28a238n2 row28a240n3

theorem s28a243u0 : After 28 243 0 27 :=
  after_end 243 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a243u0)

theorem row28a243n1 : Block 28 243 1 :=
  after_row 243 27 (by decide) s28a243u0

theorem s28a244u0 : After 28 244 0 27 :=
  after_end 244 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a244u0)

theorem row28a244n1 : Block 28 244 1 :=
  after_row 244 27 (by decide) s28a244u0

theorem s28a245u0 : After 28 245 0 27 :=
  after_end 245 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a245u0)

theorem row28a245n1 : Block 28 245 1 :=
  after_row 245 27 (by decide) s28a245u0

theorem row28a244n2 : Block 28 244 2 :=
  @merge 28 244 1 1 row28a244n1 row28a245n1

theorem row28a243n3 : Block 28 243 3 :=
  @merge 28 243 1 2 row28a243n1 row28a244n2

theorem s28a246u0 : After 28 246 0 27 :=
  after_end 246 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a246u0)

theorem row28a246n1 : Block 28 246 1 :=
  after_row 246 27 (by decide) s28a246u0

theorem s28a247u0 : After 28 247 0 27 :=
  after_end 247 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a247u0)

theorem row28a247n1 : Block 28 247 1 :=
  after_row 247 27 (by decide) s28a247u0

theorem s28a248u0 : After 28 248 0 27 :=
  after_end 248 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a248u0)

theorem row28a248n1 : Block 28 248 1 :=
  after_row 248 27 (by decide) s28a248u0

theorem row28a247n2 : Block 28 247 2 :=
  @merge 28 247 1 1 row28a247n1 row28a248n1

theorem row28a246n3 : Block 28 246 3 :=
  @merge 28 246 1 2 row28a246n1 row28a247n2

theorem row28a243n6 : Block 28 243 6 :=
  @merge 28 243 3 3 row28a243n3 row28a246n3

theorem row28a238n11 : Block 28 238 11 :=
  @merge 28 238 5 6 row28a238n5 row28a243n6

theorem s28a249u0 : After 28 249 0 27 :=
  after_end 249 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a249u0)

theorem row28a249n1 : Block 28 249 1 :=
  after_row 249 27 (by decide) s28a249u0

theorem s28a250u0 : After 28 250 0 27 :=
  after_end 250 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a250u0)

theorem row28a250n1 : Block 28 250 1 :=
  after_row 250 27 (by decide) s28a250u0

theorem row28a249n2 : Block 28 249 2 :=
  @merge 28 249 1 1 row28a249n1 row28a250n1

theorem s28a251u0 : After 28 251 0 27 :=
  after_end 251 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a251u0)

theorem row28a251n1 : Block 28 251 1 :=
  after_row 251 27 (by decide) s28a251u0

theorem s28a252u0 : After 28 252 0 27 :=
  after_end 252 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a252u0)

theorem row28a252n1 : Block 28 252 1 :=
  after_row 252 27 (by decide) s28a252u0

theorem s28a253u0 : After 28 253 0 27 :=
  after_end 253 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a253u0)

theorem row28a253n1 : Block 28 253 1 :=
  after_row 253 27 (by decide) s28a253u0

theorem row28a252n2 : Block 28 252 2 :=
  @merge 28 252 1 1 row28a252n1 row28a253n1

theorem row28a251n3 : Block 28 251 3 :=
  @merge 28 251 1 2 row28a251n1 row28a252n2

theorem row28a249n5 : Block 28 249 5 :=
  @merge 28 249 2 3 row28a249n2 row28a251n3

theorem s28a254u0 : After 28 254 0 27 :=
  after_end 254 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a254u0)

theorem row28a254n1 : Block 28 254 1 :=
  after_row 254 27 (by decide) s28a254u0

theorem s28a255u0 : After 28 255 0 27 :=
  after_end 255 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a255u0)

theorem row28a255n1 : Block 28 255 1 :=
  after_row 255 27 (by decide) s28a255u0

theorem s28a256u0 : After 28 256 0 27 :=
  after_end 256 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a256u0)

theorem row28a256n1 : Block 28 256 1 :=
  after_row 256 27 (by decide) s28a256u0

theorem row28a255n2 : Block 28 255 2 :=
  @merge 28 255 1 1 row28a255n1 row28a256n1

theorem row28a254n3 : Block 28 254 3 :=
  @merge 28 254 1 2 row28a254n1 row28a255n2

theorem s28a257u0 : After 28 257 0 27 :=
  after_end 257 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a257u0)

theorem row28a257n1 : Block 28 257 1 :=
  after_row 257 27 (by decide) s28a257u0

theorem s28a258u0 : After 28 258 0 27 :=
  after_end 258 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a258u0)

theorem row28a258n1 : Block 28 258 1 :=
  after_row 258 27 (by decide) s28a258u0

theorem s28a259u0 : After 28 259 0 27 :=
  after_end 259 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a259u0)

theorem row28a259n1 : Block 28 259 1 :=
  after_row 259 27 (by decide) s28a259u0

theorem row28a258n2 : Block 28 258 2 :=
  @merge 28 258 1 1 row28a258n1 row28a259n1

theorem row28a257n3 : Block 28 257 3 :=
  @merge 28 257 1 2 row28a257n1 row28a258n2

theorem row28a254n6 : Block 28 254 6 :=
  @merge 28 254 3 3 row28a254n3 row28a257n3

theorem row28a249n11 : Block 28 249 11 :=
  @merge 28 249 5 6 row28a249n5 row28a254n6

theorem row28a238n22 : Block 28 238 22 :=
  @merge 28 238 11 11 row28a238n11 row28a249n11

theorem s28a260u0 : After 28 260 0 27 :=
  after_end 260 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a260u0)

theorem row28a260n1 : Block 28 260 1 :=
  after_row 260 27 (by decide) s28a260u0

theorem s28a261u0 : After 28 261 0 27 :=
  after_end 261 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a261u0)

theorem row28a261n1 : Block 28 261 1 :=
  after_row 261 27 (by decide) s28a261u0

theorem row28a260n2 : Block 28 260 2 :=
  @merge 28 260 1 1 row28a260n1 row28a261n1

theorem s28a262u0 : After 28 262 0 27 :=
  after_end 262 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a262u0)

theorem row28a262n1 : Block 28 262 1 :=
  after_row 262 27 (by decide) s28a262u0

theorem s28a263u0 : After 28 263 0 27 :=
  after_end 263 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a263u0)

theorem row28a263n1 : Block 28 263 1 :=
  after_row 263 27 (by decide) s28a263u0

theorem s28a264u0 : After 28 264 0 27 :=
  after_end 264 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a264u0)

theorem row28a264n1 : Block 28 264 1 :=
  after_row 264 27 (by decide) s28a264u0

theorem row28a263n2 : Block 28 263 2 :=
  @merge 28 263 1 1 row28a263n1 row28a264n1

theorem row28a262n3 : Block 28 262 3 :=
  @merge 28 262 1 2 row28a262n1 row28a263n2

theorem row28a260n5 : Block 28 260 5 :=
  @merge 28 260 2 3 row28a260n2 row28a262n3

theorem s28a265u0 : After 28 265 0 27 :=
  after_end 265 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a265u0)

theorem row28a265n1 : Block 28 265 1 :=
  after_row 265 27 (by decide) s28a265u0

theorem s28a266u0 : After 28 266 0 27 :=
  after_end 266 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a266u0)

theorem row28a266n1 : Block 28 266 1 :=
  after_row 266 27 (by decide) s28a266u0

theorem s28a267u0 : After 28 267 0 27 :=
  after_end 267 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a267u0)

theorem row28a267n1 : Block 28 267 1 :=
  after_row 267 27 (by decide) s28a267u0

theorem row28a266n2 : Block 28 266 2 :=
  @merge 28 266 1 1 row28a266n1 row28a267n1

theorem row28a265n3 : Block 28 265 3 :=
  @merge 28 265 1 2 row28a265n1 row28a266n2

theorem s28a268u0 : After 28 268 0 27 :=
  after_end 268 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a268u0)

theorem row28a268n1 : Block 28 268 1 :=
  after_row 268 27 (by decide) s28a268u0

theorem s28a269u0 : After 28 269 0 27 :=
  after_end 269 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a269u0)

theorem row28a269n1 : Block 28 269 1 :=
  after_row 269 27 (by decide) s28a269u0

theorem s28a270u0 : After 28 270 0 27 :=
  after_end 270 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a270u0)

theorem row28a270n1 : Block 28 270 1 :=
  after_row 270 27 (by decide) s28a270u0

theorem row28a269n2 : Block 28 269 2 :=
  @merge 28 269 1 1 row28a269n1 row28a270n1

theorem row28a268n3 : Block 28 268 3 :=
  @merge 28 268 1 2 row28a268n1 row28a269n2

theorem row28a265n6 : Block 28 265 6 :=
  @merge 28 265 3 3 row28a265n3 row28a268n3

theorem row28a260n11 : Block 28 260 11 :=
  @merge 28 260 5 6 row28a260n5 row28a265n6

theorem s28a271u0 : After 28 271 0 27 :=
  after_end 271 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a271u0)

theorem row28a271n1 : Block 28 271 1 :=
  after_row 271 27 (by decide) s28a271u0

theorem s28a272u0 : After 28 272 0 27 :=
  after_end 272 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a272u0)

theorem row28a272n1 : Block 28 272 1 :=
  after_row 272 27 (by decide) s28a272u0

theorem s28a273u0 : After 28 273 0 27 :=
  after_end 273 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a273u0)

theorem row28a273n1 : Block 28 273 1 :=
  after_row 273 27 (by decide) s28a273u0

theorem row28a272n2 : Block 28 272 2 :=
  @merge 28 272 1 1 row28a272n1 row28a273n1

theorem row28a271n3 : Block 28 271 3 :=
  @merge 28 271 1 2 row28a271n1 row28a272n2

theorem s28a274u0 : After 28 274 0 27 :=
  after_end 274 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a274u0)

theorem row28a274n1 : Block 28 274 1 :=
  after_row 274 27 (by decide) s28a274u0

theorem s28a275u0 : After 28 275 0 27 :=
  after_end 275 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a275u0)

theorem row28a275n1 : Block 28 275 1 :=
  after_row 275 27 (by decide) s28a275u0

theorem s28a276u0 : After 28 276 0 27 :=
  after_end 276 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a276u0)

theorem row28a276n1 : Block 28 276 1 :=
  after_row 276 27 (by decide) s28a276u0

theorem row28a275n2 : Block 28 275 2 :=
  @merge 28 275 1 1 row28a275n1 row28a276n1

theorem row28a274n3 : Block 28 274 3 :=
  @merge 28 274 1 2 row28a274n1 row28a275n2

theorem row28a271n6 : Block 28 271 6 :=
  @merge 28 271 3 3 row28a271n3 row28a274n3

theorem s28a277u0 : After 28 277 0 27 :=
  after_end 277 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a277u0)

theorem row28a277n1 : Block 28 277 1 :=
  after_row 277 27 (by decide) s28a277u0

theorem s28a278u0 : After 28 278 0 27 :=
  after_end 278 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a278u0)

theorem row28a278n1 : Block 28 278 1 :=
  after_row 278 27 (by decide) s28a278u0

theorem s28a279u0 : After 28 279 0 27 :=
  after_end 279 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a279u0)

theorem row28a279n1 : Block 28 279 1 :=
  after_row 279 27 (by decide) s28a279u0

theorem row28a278n2 : Block 28 278 2 :=
  @merge 28 278 1 1 row28a278n1 row28a279n1

theorem row28a277n3 : Block 28 277 3 :=
  @merge 28 277 1 2 row28a277n1 row28a278n2

theorem s28a280u0 : After 28 280 0 27 :=
  after_end 280 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a280u0)

theorem row28a280n1 : Block 28 280 1 :=
  after_row 280 27 (by decide) s28a280u0

theorem s28a281u0 : After 28 281 0 27 :=
  after_end 281 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a281u0)

theorem row28a281n1 : Block 28 281 1 :=
  after_row 281 27 (by decide) s28a281u0

theorem s28a282u0 : After 28 282 0 27 :=
  after_end 282 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a282u0)

theorem row28a282n1 : Block 28 282 1 :=
  after_row 282 27 (by decide) s28a282u0

theorem row28a281n2 : Block 28 281 2 :=
  @merge 28 281 1 1 row28a281n1 row28a282n1

theorem row28a280n3 : Block 28 280 3 :=
  @merge 28 280 1 2 row28a280n1 row28a281n2

theorem row28a277n6 : Block 28 277 6 :=
  @merge 28 277 3 3 row28a277n3 row28a280n3

theorem row28a271n12 : Block 28 271 12 :=
  @merge 28 271 6 6 row28a271n6 row28a277n6

theorem row28a260n23 : Block 28 260 23 :=
  @merge 28 260 11 12 row28a260n11 row28a271n12

theorem row28a238n45 : Block 28 238 45 :=
  @merge 28 238 22 23 row28a238n22 row28a260n23

theorem s28a283u0 : After 28 283 0 27 :=
  after_end 283 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a283u0)

theorem row28a283n1 : Block 28 283 1 :=
  after_row 283 27 (by decide) s28a283u0

theorem s28a284u0 : After 28 284 0 27 :=
  after_end 284 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a284u0)

theorem row28a284n1 : Block 28 284 1 :=
  after_row 284 27 (by decide) s28a284u0

theorem row28a283n2 : Block 28 283 2 :=
  @merge 28 283 1 1 row28a283n1 row28a284n1

theorem s28a285u0 : After 28 285 0 27 :=
  after_end 285 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a285u0)

theorem row28a285n1 : Block 28 285 1 :=
  after_row 285 27 (by decide) s28a285u0

theorem s28a286u0 : After 28 286 0 27 :=
  after_end 286 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a286u0)

theorem row28a286n1 : Block 28 286 1 :=
  after_row 286 27 (by decide) s28a286u0

theorem s28a287u0 : After 28 287 0 27 :=
  after_end 287 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a287u0)

theorem row28a287n1 : Block 28 287 1 :=
  after_row 287 27 (by decide) s28a287u0

theorem row28a286n2 : Block 28 286 2 :=
  @merge 28 286 1 1 row28a286n1 row28a287n1

theorem row28a285n3 : Block 28 285 3 :=
  @merge 28 285 1 2 row28a285n1 row28a286n2

theorem row28a283n5 : Block 28 283 5 :=
  @merge 28 283 2 3 row28a283n2 row28a285n3

theorem s28a288u0 : After 28 288 0 27 :=
  after_end 288 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a288u0)

theorem row28a288n1 : Block 28 288 1 :=
  after_row 288 27 (by decide) s28a288u0

theorem s28a289u0 : After 28 289 0 27 :=
  after_end 289 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a289u0)

theorem row28a289n1 : Block 28 289 1 :=
  after_row 289 27 (by decide) s28a289u0

theorem s28a290u0 : After 28 290 0 27 :=
  after_end 290 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a290u0)

theorem row28a290n1 : Block 28 290 1 :=
  after_row 290 27 (by decide) s28a290u0

theorem row28a289n2 : Block 28 289 2 :=
  @merge 28 289 1 1 row28a289n1 row28a290n1

theorem row28a288n3 : Block 28 288 3 :=
  @merge 28 288 1 2 row28a288n1 row28a289n2

theorem s28a291u0 : After 28 291 0 27 :=
  after_end 291 0 27 (by decide) (by decide) (Light.liftFew Light.cs28a291u0)

theorem row28a291n1 : Block 28 291 1 :=
  after_row 291 27 (by decide) s28a291u0

theorem s28a292u9 : After 28 292 9 18 :=
  after_end 292 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a292u9)

theorem s28a292u0 : After 28 292 0 27 :=
  after_step 292 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a292u0) s28a292u9

theorem row28a292n1 : Block 28 292 1 :=
  after_row 292 27 (by decide) s28a292u0

theorem s28a293u9 : After 28 293 9 18 :=
  after_end 293 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a293u9)

theorem s28a293u0 : After 28 293 0 27 :=
  after_step 293 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a293u0) s28a293u9

theorem row28a293n1 : Block 28 293 1 :=
  after_row 293 27 (by decide) s28a293u0

theorem row28a292n2 : Block 28 292 2 :=
  @merge 28 292 1 1 row28a292n1 row28a293n1

theorem row28a291n3 : Block 28 291 3 :=
  @merge 28 291 1 2 row28a291n1 row28a292n2

theorem row28a288n6 : Block 28 288 6 :=
  @merge 28 288 3 3 row28a288n3 row28a291n3

theorem row28a283n11 : Block 28 283 11 :=
  @merge 28 283 5 6 row28a283n5 row28a288n6

theorem s28a294u9 : After 28 294 9 18 :=
  after_end 294 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a294u9)

theorem s28a294u0 : After 28 294 0 27 :=
  after_step 294 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a294u0) s28a294u9

theorem row28a294n1 : Block 28 294 1 :=
  after_row 294 27 (by decide) s28a294u0

theorem s28a295u9 : After 28 295 9 18 :=
  after_end 295 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a295u9)

theorem s28a295u0 : After 28 295 0 27 :=
  after_step 295 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a295u0) s28a295u9

theorem row28a295n1 : Block 28 295 1 :=
  after_row 295 27 (by decide) s28a295u0

theorem row28a294n2 : Block 28 294 2 :=
  @merge 28 294 1 1 row28a294n1 row28a295n1

theorem s28a296u9 : After 28 296 9 18 :=
  after_end 296 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a296u9)

theorem s28a296u0 : After 28 296 0 27 :=
  after_step 296 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a296u0) s28a296u9

theorem row28a296n1 : Block 28 296 1 :=
  after_row 296 27 (by decide) s28a296u0

theorem s28a297u9 : After 28 297 9 18 :=
  after_end 297 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a297u9)

theorem s28a297u0 : After 28 297 0 27 :=
  after_step 297 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a297u0) s28a297u9

theorem row28a297n1 : Block 28 297 1 :=
  after_row 297 27 (by decide) s28a297u0

theorem s28a298u9 : After 28 298 9 18 :=
  after_end 298 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a298u9)

theorem s28a298u0 : After 28 298 0 27 :=
  after_step 298 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a298u0) s28a298u9

theorem row28a298n1 : Block 28 298 1 :=
  after_row 298 27 (by decide) s28a298u0

theorem row28a297n2 : Block 28 297 2 :=
  @merge 28 297 1 1 row28a297n1 row28a298n1

theorem row28a296n3 : Block 28 296 3 :=
  @merge 28 296 1 2 row28a296n1 row28a297n2

theorem row28a294n5 : Block 28 294 5 :=
  @merge 28 294 2 3 row28a294n2 row28a296n3

theorem s28a299u9 : After 28 299 9 18 :=
  after_end 299 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a299u9)

theorem s28a299u0 : After 28 299 0 27 :=
  after_step 299 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a299u0) s28a299u9

theorem row28a299n1 : Block 28 299 1 :=
  after_row 299 27 (by decide) s28a299u0

theorem s28a300u9 : After 28 300 9 18 :=
  after_end 300 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a300u9)

theorem s28a300u0 : After 28 300 0 27 :=
  after_step 300 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a300u0) s28a300u9

theorem row28a300n1 : Block 28 300 1 :=
  after_row 300 27 (by decide) s28a300u0

theorem s28a301u9 : After 28 301 9 18 :=
  after_end 301 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a301u9)

theorem s28a301u0 : After 28 301 0 27 :=
  after_step 301 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a301u0) s28a301u9

theorem row28a301n1 : Block 28 301 1 :=
  after_row 301 27 (by decide) s28a301u0

theorem row28a300n2 : Block 28 300 2 :=
  @merge 28 300 1 1 row28a300n1 row28a301n1

theorem row28a299n3 : Block 28 299 3 :=
  @merge 28 299 1 2 row28a299n1 row28a300n2

theorem s28a302u9 : After 28 302 9 18 :=
  after_end 302 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a302u9)

theorem s28a302u0 : After 28 302 0 27 :=
  after_step 302 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a302u0) s28a302u9

theorem row28a302n1 : Block 28 302 1 :=
  after_row 302 27 (by decide) s28a302u0

theorem s28a303u9 : After 28 303 9 18 :=
  after_end 303 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a303u9)

theorem s28a303u0 : After 28 303 0 27 :=
  after_step 303 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a303u0) s28a303u9

theorem row28a303n1 : Block 28 303 1 :=
  after_row 303 27 (by decide) s28a303u0

theorem s28a304u9 : After 28 304 9 18 :=
  after_end 304 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a304u9)

theorem s28a304u0 : After 28 304 0 27 :=
  after_step 304 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a304u0) s28a304u9

theorem row28a304n1 : Block 28 304 1 :=
  after_row 304 27 (by decide) s28a304u0

theorem row28a303n2 : Block 28 303 2 :=
  @merge 28 303 1 1 row28a303n1 row28a304n1

theorem row28a302n3 : Block 28 302 3 :=
  @merge 28 302 1 2 row28a302n1 row28a303n2

theorem row28a299n6 : Block 28 299 6 :=
  @merge 28 299 3 3 row28a299n3 row28a302n3

theorem row28a294n11 : Block 28 294 11 :=
  @merge 28 294 5 6 row28a294n5 row28a299n6

theorem row28a283n22 : Block 28 283 22 :=
  @merge 28 283 11 11 row28a283n11 row28a294n11

theorem s28a305u9 : After 28 305 9 18 :=
  after_end 305 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a305u9)

theorem s28a305u0 : After 28 305 0 27 :=
  after_step 305 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a305u0) s28a305u9

theorem row28a305n1 : Block 28 305 1 :=
  after_row 305 27 (by decide) s28a305u0

theorem s28a306u9 : After 28 306 9 18 :=
  after_end 306 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a306u9)

theorem s28a306u0 : After 28 306 0 27 :=
  after_step 306 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a306u0) s28a306u9

theorem row28a306n1 : Block 28 306 1 :=
  after_row 306 27 (by decide) s28a306u0

theorem row28a305n2 : Block 28 305 2 :=
  @merge 28 305 1 1 row28a305n1 row28a306n1

theorem s28a307u9 : After 28 307 9 18 :=
  after_end 307 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a307u9)

theorem s28a307u0 : After 28 307 0 27 :=
  after_step 307 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a307u0) s28a307u9

theorem row28a307n1 : Block 28 307 1 :=
  after_row 307 27 (by decide) s28a307u0

theorem s28a308u9 : After 28 308 9 18 :=
  after_end 308 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a308u9)

theorem s28a308u0 : After 28 308 0 27 :=
  after_step 308 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a308u0) s28a308u9

theorem row28a308n1 : Block 28 308 1 :=
  after_row 308 27 (by decide) s28a308u0

theorem s28a309u9 : After 28 309 9 18 :=
  after_end 309 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a309u9)

theorem s28a309u0 : After 28 309 0 27 :=
  after_step 309 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a309u0) s28a309u9

theorem row28a309n1 : Block 28 309 1 :=
  after_row 309 27 (by decide) s28a309u0

theorem row28a308n2 : Block 28 308 2 :=
  @merge 28 308 1 1 row28a308n1 row28a309n1

theorem row28a307n3 : Block 28 307 3 :=
  @merge 28 307 1 2 row28a307n1 row28a308n2

theorem row28a305n5 : Block 28 305 5 :=
  @merge 28 305 2 3 row28a305n2 row28a307n3

theorem s28a310u9 : After 28 310 9 18 :=
  after_end 310 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a310u9)

theorem s28a310u0 : After 28 310 0 27 :=
  after_step 310 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a310u0) s28a310u9

theorem row28a310n1 : Block 28 310 1 :=
  after_row 310 27 (by decide) s28a310u0

theorem s28a311u9 : After 28 311 9 18 :=
  after_end 311 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a311u9)

theorem s28a311u0 : After 28 311 0 27 :=
  after_step 311 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a311u0) s28a311u9

theorem row28a311n1 : Block 28 311 1 :=
  after_row 311 27 (by decide) s28a311u0

theorem s28a312u9 : After 28 312 9 18 :=
  after_end 312 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a312u9)

theorem s28a312u0 : After 28 312 0 27 :=
  after_step 312 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a312u0) s28a312u9

theorem row28a312n1 : Block 28 312 1 :=
  after_row 312 27 (by decide) s28a312u0

theorem row28a311n2 : Block 28 311 2 :=
  @merge 28 311 1 1 row28a311n1 row28a312n1

theorem row28a310n3 : Block 28 310 3 :=
  @merge 28 310 1 2 row28a310n1 row28a311n2

theorem s28a313u9 : After 28 313 9 18 :=
  after_end 313 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a313u9)

theorem s28a313u0 : After 28 313 0 27 :=
  after_step 313 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a313u0) s28a313u9

theorem row28a313n1 : Block 28 313 1 :=
  after_row 313 27 (by decide) s28a313u0

theorem s28a314u9 : After 28 314 9 18 :=
  after_end 314 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a314u9)

theorem s28a314u0 : After 28 314 0 27 :=
  after_step 314 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a314u0) s28a314u9

theorem row28a314n1 : Block 28 314 1 :=
  after_row 314 27 (by decide) s28a314u0

theorem s28a315u9 : After 28 315 9 18 :=
  after_end 315 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a315u9)

theorem s28a315u0 : After 28 315 0 27 :=
  after_step 315 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a315u0) s28a315u9

theorem row28a315n1 : Block 28 315 1 :=
  after_row 315 27 (by decide) s28a315u0

theorem row28a314n2 : Block 28 314 2 :=
  @merge 28 314 1 1 row28a314n1 row28a315n1

theorem row28a313n3 : Block 28 313 3 :=
  @merge 28 313 1 2 row28a313n1 row28a314n2

theorem row28a310n6 : Block 28 310 6 :=
  @merge 28 310 3 3 row28a310n3 row28a313n3

theorem row28a305n11 : Block 28 305 11 :=
  @merge 28 305 5 6 row28a305n5 row28a310n6

theorem s28a316u9 : After 28 316 9 18 :=
  after_end 316 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a316u9)

theorem s28a316u0 : After 28 316 0 27 :=
  after_step 316 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a316u0) s28a316u9

theorem row28a316n1 : Block 28 316 1 :=
  after_row 316 27 (by decide) s28a316u0

theorem s28a317u9 : After 28 317 9 18 :=
  after_end 317 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a317u9)

theorem s28a317u0 : After 28 317 0 27 :=
  after_step 317 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a317u0) s28a317u9

theorem row28a317n1 : Block 28 317 1 :=
  after_row 317 27 (by decide) s28a317u0

theorem s28a318u9 : After 28 318 9 18 :=
  after_end 318 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a318u9)

theorem s28a318u0 : After 28 318 0 27 :=
  after_step 318 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a318u0) s28a318u9

theorem row28a318n1 : Block 28 318 1 :=
  after_row 318 27 (by decide) s28a318u0

theorem row28a317n2 : Block 28 317 2 :=
  @merge 28 317 1 1 row28a317n1 row28a318n1

theorem row28a316n3 : Block 28 316 3 :=
  @merge 28 316 1 2 row28a316n1 row28a317n2

theorem s28a319u9 : After 28 319 9 18 :=
  after_end 319 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a319u9)

theorem s28a319u0 : After 28 319 0 27 :=
  after_step 319 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a319u0) s28a319u9

theorem row28a319n1 : Block 28 319 1 :=
  after_row 319 27 (by decide) s28a319u0

theorem s28a320u9 : After 28 320 9 18 :=
  after_end 320 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a320u9)

theorem s28a320u0 : After 28 320 0 27 :=
  after_step 320 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a320u0) s28a320u9

theorem row28a320n1 : Block 28 320 1 :=
  after_row 320 27 (by decide) s28a320u0

theorem s28a321u9 : After 28 321 9 18 :=
  after_end 321 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a321u9)

theorem s28a321u0 : After 28 321 0 27 :=
  after_step 321 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a321u0) s28a321u9

theorem row28a321n1 : Block 28 321 1 :=
  after_row 321 27 (by decide) s28a321u0

theorem row28a320n2 : Block 28 320 2 :=
  @merge 28 320 1 1 row28a320n1 row28a321n1

theorem row28a319n3 : Block 28 319 3 :=
  @merge 28 319 1 2 row28a319n1 row28a320n2

theorem row28a316n6 : Block 28 316 6 :=
  @merge 28 316 3 3 row28a316n3 row28a319n3

theorem s28a322u9 : After 28 322 9 18 :=
  after_end 322 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a322u9)

theorem s28a322u0 : After 28 322 0 27 :=
  after_step 322 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a322u0) s28a322u9

theorem row28a322n1 : Block 28 322 1 :=
  after_row 322 27 (by decide) s28a322u0

theorem s28a323u9 : After 28 323 9 18 :=
  after_end 323 9 18 (by decide) (by decide) (Light.liftFew Light.cs28a323u9)

theorem s28a323u0 : After 28 323 0 27 :=
  after_step 323 0 18 8 (by decide) (by decide) (Light.liftEarly Light.cs28a323u0) s28a323u9

theorem row28a323n1 : Block 28 323 1 :=
  after_row 323 27 (by decide) s28a323u0

theorem s28a324u8 : After 28 324 8 19 :=
  after_end 324 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a324u8)

theorem s28a324u0 : After 28 324 0 27 :=
  after_step 324 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a324u0) s28a324u8

theorem row28a324n1 : Block 28 324 1 :=
  after_row 324 27 (by decide) s28a324u0

theorem row28a323n2 : Block 28 323 2 :=
  @merge 28 323 1 1 row28a323n1 row28a324n1

theorem row28a322n3 : Block 28 322 3 :=
  @merge 28 322 1 2 row28a322n1 row28a323n2

theorem s28a325u8 : After 28 325 8 19 :=
  after_end 325 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a325u8)

theorem s28a325u0 : After 28 325 0 27 :=
  after_step 325 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a325u0) s28a325u8

theorem row28a325n1 : Block 28 325 1 :=
  after_row 325 27 (by decide) s28a325u0

theorem s28a326u8 : After 28 326 8 19 :=
  after_end 326 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a326u8)

theorem s28a326u0 : After 28 326 0 27 :=
  after_step 326 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a326u0) s28a326u8

theorem row28a326n1 : Block 28 326 1 :=
  after_row 326 27 (by decide) s28a326u0

theorem s28a327u8 : After 28 327 8 19 :=
  after_end 327 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a327u8)

theorem s28a327u0 : After 28 327 0 27 :=
  after_step 327 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a327u0) s28a327u8

theorem row28a327n1 : Block 28 327 1 :=
  after_row 327 27 (by decide) s28a327u0

theorem row28a326n2 : Block 28 326 2 :=
  @merge 28 326 1 1 row28a326n1 row28a327n1

theorem row28a325n3 : Block 28 325 3 :=
  @merge 28 325 1 2 row28a325n1 row28a326n2

theorem row28a322n6 : Block 28 322 6 :=
  @merge 28 322 3 3 row28a322n3 row28a325n3

theorem row28a316n12 : Block 28 316 12 :=
  @merge 28 316 6 6 row28a316n6 row28a322n6

theorem row28a305n23 : Block 28 305 23 :=
  @merge 28 305 11 12 row28a305n11 row28a316n12

theorem row28a283n45 : Block 28 283 45 :=
  @merge 28 283 22 23 row28a283n22 row28a305n23

theorem s28a328u8 : After 28 328 8 19 :=
  after_end 328 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a328u8)

theorem s28a328u0 : After 28 328 0 27 :=
  after_step 328 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a328u0) s28a328u8

theorem row28a328n1 : Block 28 328 1 :=
  after_row 328 27 (by decide) s28a328u0

theorem s28a329u8 : After 28 329 8 19 :=
  after_end 329 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a329u8)

theorem s28a329u0 : After 28 329 0 27 :=
  after_step 329 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a329u0) s28a329u8

theorem row28a329n1 : Block 28 329 1 :=
  after_row 329 27 (by decide) s28a329u0

theorem row28a328n2 : Block 28 328 2 :=
  @merge 28 328 1 1 row28a328n1 row28a329n1

theorem s28a330u8 : After 28 330 8 19 :=
  after_end 330 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a330u8)

theorem s28a330u0 : After 28 330 0 27 :=
  after_step 330 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a330u0) s28a330u8

theorem row28a330n1 : Block 28 330 1 :=
  after_row 330 27 (by decide) s28a330u0

theorem s28a331u8 : After 28 331 8 19 :=
  after_end 331 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a331u8)

theorem s28a331u0 : After 28 331 0 27 :=
  after_step 331 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a331u0) s28a331u8

theorem row28a331n1 : Block 28 331 1 :=
  after_row 331 27 (by decide) s28a331u0

theorem s28a332u8 : After 28 332 8 19 :=
  after_end 332 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a332u8)

theorem s28a332u0 : After 28 332 0 27 :=
  after_step 332 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a332u0) s28a332u8

theorem row28a332n1 : Block 28 332 1 :=
  after_row 332 27 (by decide) s28a332u0

theorem row28a331n2 : Block 28 331 2 :=
  @merge 28 331 1 1 row28a331n1 row28a332n1

theorem row28a330n3 : Block 28 330 3 :=
  @merge 28 330 1 2 row28a330n1 row28a331n2

theorem row28a328n5 : Block 28 328 5 :=
  @merge 28 328 2 3 row28a328n2 row28a330n3

theorem s28a333u8 : After 28 333 8 19 :=
  after_end 333 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a333u8)

theorem s28a333u0 : After 28 333 0 27 :=
  after_step 333 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a333u0) s28a333u8

theorem row28a333n1 : Block 28 333 1 :=
  after_row 333 27 (by decide) s28a333u0

theorem s28a334u8 : After 28 334 8 19 :=
  after_end 334 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a334u8)

theorem s28a334u0 : After 28 334 0 27 :=
  after_step 334 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a334u0) s28a334u8

theorem row28a334n1 : Block 28 334 1 :=
  after_row 334 27 (by decide) s28a334u0

theorem s28a335u8 : After 28 335 8 19 :=
  after_end 335 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a335u8)

theorem s28a335u0 : After 28 335 0 27 :=
  after_step 335 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a335u0) s28a335u8

theorem row28a335n1 : Block 28 335 1 :=
  after_row 335 27 (by decide) s28a335u0

theorem row28a334n2 : Block 28 334 2 :=
  @merge 28 334 1 1 row28a334n1 row28a335n1

theorem row28a333n3 : Block 28 333 3 :=
  @merge 28 333 1 2 row28a333n1 row28a334n2

theorem s28a336u8 : After 28 336 8 19 :=
  after_end 336 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a336u8)

theorem s28a336u0 : After 28 336 0 27 :=
  after_step 336 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a336u0) s28a336u8

theorem row28a336n1 : Block 28 336 1 :=
  after_row 336 27 (by decide) s28a336u0

theorem s28a337u8 : After 28 337 8 19 :=
  after_end 337 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a337u8)

theorem s28a337u0 : After 28 337 0 27 :=
  after_step 337 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a337u0) s28a337u8

theorem row28a337n1 : Block 28 337 1 :=
  after_row 337 27 (by decide) s28a337u0

theorem s28a338u8 : After 28 338 8 19 :=
  after_end 338 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a338u8)

theorem s28a338u0 : After 28 338 0 27 :=
  after_step 338 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a338u0) s28a338u8

theorem row28a338n1 : Block 28 338 1 :=
  after_row 338 27 (by decide) s28a338u0

theorem row28a337n2 : Block 28 337 2 :=
  @merge 28 337 1 1 row28a337n1 row28a338n1

theorem row28a336n3 : Block 28 336 3 :=
  @merge 28 336 1 2 row28a336n1 row28a337n2

theorem row28a333n6 : Block 28 333 6 :=
  @merge 28 333 3 3 row28a333n3 row28a336n3

theorem row28a328n11 : Block 28 328 11 :=
  @merge 28 328 5 6 row28a328n5 row28a333n6

theorem s28a339u8 : After 28 339 8 19 :=
  after_end 339 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a339u8)

theorem s28a339u0 : After 28 339 0 27 :=
  after_step 339 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a339u0) s28a339u8

theorem row28a339n1 : Block 28 339 1 :=
  after_row 339 27 (by decide) s28a339u0

theorem s28a340u8 : After 28 340 8 19 :=
  after_end 340 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a340u8)

theorem s28a340u0 : After 28 340 0 27 :=
  after_step 340 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a340u0) s28a340u8

theorem row28a340n1 : Block 28 340 1 :=
  after_row 340 27 (by decide) s28a340u0

theorem row28a339n2 : Block 28 339 2 :=
  @merge 28 339 1 1 row28a339n1 row28a340n1

theorem s28a341u8 : After 28 341 8 19 :=
  after_end 341 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a341u8)

theorem s28a341u0 : After 28 341 0 27 :=
  after_step 341 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a341u0) s28a341u8

theorem row28a341n1 : Block 28 341 1 :=
  after_row 341 27 (by decide) s28a341u0

theorem s28a342u8 : After 28 342 8 19 :=
  after_end 342 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a342u8)

theorem s28a342u0 : After 28 342 0 27 :=
  after_step 342 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a342u0) s28a342u8

theorem row28a342n1 : Block 28 342 1 :=
  after_row 342 27 (by decide) s28a342u0

theorem s28a343u8 : After 28 343 8 19 :=
  after_end 343 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a343u8)

theorem s28a343u0 : After 28 343 0 27 :=
  after_step 343 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a343u0) s28a343u8

theorem row28a343n1 : Block 28 343 1 :=
  after_row 343 27 (by decide) s28a343u0

theorem row28a342n2 : Block 28 342 2 :=
  @merge 28 342 1 1 row28a342n1 row28a343n1

theorem row28a341n3 : Block 28 341 3 :=
  @merge 28 341 1 2 row28a341n1 row28a342n2

theorem row28a339n5 : Block 28 339 5 :=
  @merge 28 339 2 3 row28a339n2 row28a341n3

theorem s28a344u8 : After 28 344 8 19 :=
  after_end 344 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a344u8)

theorem s28a344u0 : After 28 344 0 27 :=
  after_step 344 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a344u0) s28a344u8

theorem row28a344n1 : Block 28 344 1 :=
  after_row 344 27 (by decide) s28a344u0

theorem s28a345u8 : After 28 345 8 19 :=
  after_end 345 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a345u8)

theorem s28a345u0 : After 28 345 0 27 :=
  after_step 345 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a345u0) s28a345u8

theorem row28a345n1 : Block 28 345 1 :=
  after_row 345 27 (by decide) s28a345u0

theorem s28a346u8 : After 28 346 8 19 :=
  after_end 346 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a346u8)

theorem s28a346u0 : After 28 346 0 27 :=
  after_step 346 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a346u0) s28a346u8

theorem row28a346n1 : Block 28 346 1 :=
  after_row 346 27 (by decide) s28a346u0

theorem row28a345n2 : Block 28 345 2 :=
  @merge 28 345 1 1 row28a345n1 row28a346n1

theorem row28a344n3 : Block 28 344 3 :=
  @merge 28 344 1 2 row28a344n1 row28a345n2

theorem s28a347u8 : After 28 347 8 19 :=
  after_end 347 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a347u8)

theorem s28a347u0 : After 28 347 0 27 :=
  after_step 347 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a347u0) s28a347u8

theorem row28a347n1 : Block 28 347 1 :=
  after_row 347 27 (by decide) s28a347u0

theorem s28a348u8 : After 28 348 8 19 :=
  after_end 348 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a348u8)

theorem s28a348u0 : After 28 348 0 27 :=
  after_step 348 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a348u0) s28a348u8

theorem row28a348n1 : Block 28 348 1 :=
  after_row 348 27 (by decide) s28a348u0

theorem s28a349u8 : After 28 349 8 19 :=
  after_end 349 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a349u8)

theorem s28a349u0 : After 28 349 0 27 :=
  after_step 349 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a349u0) s28a349u8

theorem row28a349n1 : Block 28 349 1 :=
  after_row 349 27 (by decide) s28a349u0

theorem row28a348n2 : Block 28 348 2 :=
  @merge 28 348 1 1 row28a348n1 row28a349n1

theorem row28a347n3 : Block 28 347 3 :=
  @merge 28 347 1 2 row28a347n1 row28a348n2

theorem row28a344n6 : Block 28 344 6 :=
  @merge 28 344 3 3 row28a344n3 row28a347n3

theorem row28a339n11 : Block 28 339 11 :=
  @merge 28 339 5 6 row28a339n5 row28a344n6

theorem row28a328n22 : Block 28 328 22 :=
  @merge 28 328 11 11 row28a328n11 row28a339n11

theorem s28a350u8 : After 28 350 8 19 :=
  after_end 350 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a350u8)

theorem s28a350u0 : After 28 350 0 27 :=
  after_step 350 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a350u0) s28a350u8

theorem row28a350n1 : Block 28 350 1 :=
  after_row 350 27 (by decide) s28a350u0

theorem s28a351u8 : After 28 351 8 19 :=
  after_end 351 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a351u8)

theorem s28a351u0 : After 28 351 0 27 :=
  after_step 351 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a351u0) s28a351u8

theorem row28a351n1 : Block 28 351 1 :=
  after_row 351 27 (by decide) s28a351u0

theorem row28a350n2 : Block 28 350 2 :=
  @merge 28 350 1 1 row28a350n1 row28a351n1

theorem s28a352u8 : After 28 352 8 19 :=
  after_end 352 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a352u8)

theorem s28a352u0 : After 28 352 0 27 :=
  after_step 352 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a352u0) s28a352u8

theorem row28a352n1 : Block 28 352 1 :=
  after_row 352 27 (by decide) s28a352u0

theorem s28a353u8 : After 28 353 8 19 :=
  after_end 353 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a353u8)

theorem s28a353u0 : After 28 353 0 27 :=
  after_step 353 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a353u0) s28a353u8

theorem row28a353n1 : Block 28 353 1 :=
  after_row 353 27 (by decide) s28a353u0

theorem s28a354u8 : After 28 354 8 19 :=
  after_end 354 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a354u8)

theorem s28a354u0 : After 28 354 0 27 :=
  after_step 354 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a354u0) s28a354u8

theorem row28a354n1 : Block 28 354 1 :=
  after_row 354 27 (by decide) s28a354u0

theorem row28a353n2 : Block 28 353 2 :=
  @merge 28 353 1 1 row28a353n1 row28a354n1

theorem row28a352n3 : Block 28 352 3 :=
  @merge 28 352 1 2 row28a352n1 row28a353n2

theorem row28a350n5 : Block 28 350 5 :=
  @merge 28 350 2 3 row28a350n2 row28a352n3

theorem s28a355u8 : After 28 355 8 19 :=
  after_end 355 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a355u8)

theorem s28a355u0 : After 28 355 0 27 :=
  after_step 355 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a355u0) s28a355u8

theorem row28a355n1 : Block 28 355 1 :=
  after_row 355 27 (by decide) s28a355u0

theorem s28a356u8 : After 28 356 8 19 :=
  after_end 356 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a356u8)

theorem s28a356u0 : After 28 356 0 27 :=
  after_step 356 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a356u0) s28a356u8

theorem row28a356n1 : Block 28 356 1 :=
  after_row 356 27 (by decide) s28a356u0

theorem s28a357u8 : After 28 357 8 19 :=
  after_end 357 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a357u8)

theorem s28a357u0 : After 28 357 0 27 :=
  after_step 357 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a357u0) s28a357u8

theorem row28a357n1 : Block 28 357 1 :=
  after_row 357 27 (by decide) s28a357u0

theorem row28a356n2 : Block 28 356 2 :=
  @merge 28 356 1 1 row28a356n1 row28a357n1

theorem row28a355n3 : Block 28 355 3 :=
  @merge 28 355 1 2 row28a355n1 row28a356n2

theorem s28a358u8 : After 28 358 8 19 :=
  after_end 358 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a358u8)

theorem s28a358u0 : After 28 358 0 27 :=
  after_step 358 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a358u0) s28a358u8

theorem row28a358n1 : Block 28 358 1 :=
  after_row 358 27 (by decide) s28a358u0

theorem s28a359u8 : After 28 359 8 19 :=
  after_end 359 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a359u8)

theorem s28a359u0 : After 28 359 0 27 :=
  after_step 359 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a359u0) s28a359u8

theorem row28a359n1 : Block 28 359 1 :=
  after_row 359 27 (by decide) s28a359u0

theorem s28a360u8 : After 28 360 8 19 :=
  after_end 360 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a360u8)

theorem s28a360u0 : After 28 360 0 27 :=
  after_step 360 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a360u0) s28a360u8

theorem row28a360n1 : Block 28 360 1 :=
  after_row 360 27 (by decide) s28a360u0

theorem row28a359n2 : Block 28 359 2 :=
  @merge 28 359 1 1 row28a359n1 row28a360n1

theorem row28a358n3 : Block 28 358 3 :=
  @merge 28 358 1 2 row28a358n1 row28a359n2

theorem row28a355n6 : Block 28 355 6 :=
  @merge 28 355 3 3 row28a355n3 row28a358n3

theorem row28a350n11 : Block 28 350 11 :=
  @merge 28 350 5 6 row28a350n5 row28a355n6

theorem s28a361u8 : After 28 361 8 19 :=
  after_end 361 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a361u8)

theorem s28a361u0 : After 28 361 0 27 :=
  after_step 361 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a361u0) s28a361u8

theorem row28a361n1 : Block 28 361 1 :=
  after_row 361 27 (by decide) s28a361u0

theorem s28a362u8 : After 28 362 8 19 :=
  after_end 362 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a362u8)

theorem s28a362u0 : After 28 362 0 27 :=
  after_step 362 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a362u0) s28a362u8

theorem row28a362n1 : Block 28 362 1 :=
  after_row 362 27 (by decide) s28a362u0

theorem s28a363u8 : After 28 363 8 19 :=
  after_end 363 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a363u8)

theorem s28a363u0 : After 28 363 0 27 :=
  after_step 363 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a363u0) s28a363u8

theorem row28a363n1 : Block 28 363 1 :=
  after_row 363 27 (by decide) s28a363u0

theorem row28a362n2 : Block 28 362 2 :=
  @merge 28 362 1 1 row28a362n1 row28a363n1

theorem row28a361n3 : Block 28 361 3 :=
  @merge 28 361 1 2 row28a361n1 row28a362n2

theorem s28a364u8 : After 28 364 8 19 :=
  after_end 364 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a364u8)

theorem s28a364u0 : After 28 364 0 27 :=
  after_step 364 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a364u0) s28a364u8

theorem row28a364n1 : Block 28 364 1 :=
  after_row 364 27 (by decide) s28a364u0

theorem s28a365u8 : After 28 365 8 19 :=
  after_end 365 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a365u8)

theorem s28a365u0 : After 28 365 0 27 :=
  after_step 365 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a365u0) s28a365u8

theorem row28a365n1 : Block 28 365 1 :=
  after_row 365 27 (by decide) s28a365u0

theorem s28a366u8 : After 28 366 8 19 :=
  after_end 366 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a366u8)

theorem s28a366u0 : After 28 366 0 27 :=
  after_step 366 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a366u0) s28a366u8

theorem row28a366n1 : Block 28 366 1 :=
  after_row 366 27 (by decide) s28a366u0

theorem row28a365n2 : Block 28 365 2 :=
  @merge 28 365 1 1 row28a365n1 row28a366n1

theorem row28a364n3 : Block 28 364 3 :=
  @merge 28 364 1 2 row28a364n1 row28a365n2

theorem row28a361n6 : Block 28 361 6 :=
  @merge 28 361 3 3 row28a361n3 row28a364n3

theorem s28a367u8 : After 28 367 8 19 :=
  after_end 367 8 19 (by decide) (by decide) (Light.liftFew Light.cs28a367u8)

theorem s28a367u0 : After 28 367 0 27 :=
  after_step 367 0 19 7 (by decide) (by decide) (Light.liftEarly Light.cs28a367u0) s28a367u8

theorem row28a367n1 : Block 28 367 1 :=
  after_row 367 27 (by decide) s28a367u0

theorem s28a368u7 : After 28 368 7 20 :=
  after_end 368 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a368u7)

theorem s28a368u0 : After 28 368 0 27 :=
  after_step 368 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a368u0) s28a368u7

theorem row28a368n1 : Block 28 368 1 :=
  after_row 368 27 (by decide) s28a368u0

theorem s28a369u7 : After 28 369 7 20 :=
  after_end 369 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a369u7)

theorem s28a369u0 : After 28 369 0 27 :=
  after_step 369 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a369u0) s28a369u7

theorem row28a369n1 : Block 28 369 1 :=
  after_row 369 27 (by decide) s28a369u0

theorem row28a368n2 : Block 28 368 2 :=
  @merge 28 368 1 1 row28a368n1 row28a369n1

theorem row28a367n3 : Block 28 367 3 :=
  @merge 28 367 1 2 row28a367n1 row28a368n2

theorem s28a370u7 : After 28 370 7 20 :=
  after_end 370 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a370u7)

theorem s28a370u0 : After 28 370 0 27 :=
  after_step 370 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a370u0) s28a370u7

theorem row28a370n1 : Block 28 370 1 :=
  after_row 370 27 (by decide) s28a370u0

theorem s28a371u7 : After 28 371 7 20 :=
  after_end 371 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a371u7)

theorem s28a371u0 : After 28 371 0 27 :=
  after_step 371 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a371u0) s28a371u7

theorem row28a371n1 : Block 28 371 1 :=
  after_row 371 27 (by decide) s28a371u0

theorem s28a372u7 : After 28 372 7 20 :=
  after_end 372 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a372u7)

theorem s28a372u0 : After 28 372 0 27 :=
  after_step 372 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a372u0) s28a372u7

theorem row28a372n1 : Block 28 372 1 :=
  after_row 372 27 (by decide) s28a372u0

theorem row28a371n2 : Block 28 371 2 :=
  @merge 28 371 1 1 row28a371n1 row28a372n1

theorem row28a370n3 : Block 28 370 3 :=
  @merge 28 370 1 2 row28a370n1 row28a371n2

theorem row28a367n6 : Block 28 367 6 :=
  @merge 28 367 3 3 row28a367n3 row28a370n3

theorem row28a361n12 : Block 28 361 12 :=
  @merge 28 361 6 6 row28a361n6 row28a367n6

theorem row28a350n23 : Block 28 350 23 :=
  @merge 28 350 11 12 row28a350n11 row28a361n12

theorem row28a328n45 : Block 28 328 45 :=
  @merge 28 328 22 23 row28a328n22 row28a350n23

theorem s28a373u7 : After 28 373 7 20 :=
  after_end 373 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a373u7)

theorem s28a373u0 : After 28 373 0 27 :=
  after_step 373 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a373u0) s28a373u7

theorem row28a373n1 : Block 28 373 1 :=
  after_row 373 27 (by decide) s28a373u0

theorem s28a374u7 : After 28 374 7 20 :=
  after_end 374 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a374u7)

theorem s28a374u0 : After 28 374 0 27 :=
  after_step 374 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a374u0) s28a374u7

theorem row28a374n1 : Block 28 374 1 :=
  after_row 374 27 (by decide) s28a374u0

theorem row28a373n2 : Block 28 373 2 :=
  @merge 28 373 1 1 row28a373n1 row28a374n1

theorem s28a375u7 : After 28 375 7 20 :=
  after_end 375 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a375u7)

theorem s28a375u0 : After 28 375 0 27 :=
  after_step 375 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a375u0) s28a375u7

theorem row28a375n1 : Block 28 375 1 :=
  after_row 375 27 (by decide) s28a375u0

theorem s28a376u7 : After 28 376 7 20 :=
  after_end 376 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a376u7)

theorem s28a376u0 : After 28 376 0 27 :=
  after_step 376 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a376u0) s28a376u7

theorem row28a376n1 : Block 28 376 1 :=
  after_row 376 27 (by decide) s28a376u0

theorem s28a377u7 : After 28 377 7 20 :=
  after_end 377 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a377u7)

theorem s28a377u0 : After 28 377 0 27 :=
  after_step 377 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a377u0) s28a377u7

theorem row28a377n1 : Block 28 377 1 :=
  after_row 377 27 (by decide) s28a377u0

theorem row28a376n2 : Block 28 376 2 :=
  @merge 28 376 1 1 row28a376n1 row28a377n1

theorem row28a375n3 : Block 28 375 3 :=
  @merge 28 375 1 2 row28a375n1 row28a376n2

theorem row28a373n5 : Block 28 373 5 :=
  @merge 28 373 2 3 row28a373n2 row28a375n3

theorem s28a378u7 : After 28 378 7 20 :=
  after_end 378 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a378u7)

theorem s28a378u0 : After 28 378 0 27 :=
  after_step 378 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a378u0) s28a378u7

theorem row28a378n1 : Block 28 378 1 :=
  after_row 378 27 (by decide) s28a378u0

theorem s28a379u7 : After 28 379 7 20 :=
  after_end 379 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a379u7)

theorem s28a379u0 : After 28 379 0 27 :=
  after_step 379 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a379u0) s28a379u7

theorem row28a379n1 : Block 28 379 1 :=
  after_row 379 27 (by decide) s28a379u0

theorem row28a378n2 : Block 28 378 2 :=
  @merge 28 378 1 1 row28a378n1 row28a379n1

theorem s28a380u7 : After 28 380 7 20 :=
  after_end 380 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a380u7)

theorem s28a380u0 : After 28 380 0 27 :=
  after_step 380 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a380u0) s28a380u7

theorem row28a380n1 : Block 28 380 1 :=
  after_row 380 27 (by decide) s28a380u0

theorem s28a381u7 : After 28 381 7 20 :=
  after_end 381 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a381u7)

theorem s28a381u0 : After 28 381 0 27 :=
  after_step 381 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a381u0) s28a381u7

theorem row28a381n1 : Block 28 381 1 :=
  after_row 381 27 (by decide) s28a381u0

theorem s28a382u7 : After 28 382 7 20 :=
  after_end 382 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a382u7)

theorem s28a382u0 : After 28 382 0 27 :=
  after_step 382 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a382u0) s28a382u7

theorem row28a382n1 : Block 28 382 1 :=
  after_row 382 27 (by decide) s28a382u0

theorem row28a381n2 : Block 28 381 2 :=
  @merge 28 381 1 1 row28a381n1 row28a382n1

theorem row28a380n3 : Block 28 380 3 :=
  @merge 28 380 1 2 row28a380n1 row28a381n2

theorem row28a378n5 : Block 28 378 5 :=
  @merge 28 378 2 3 row28a378n2 row28a380n3

theorem row28a373n10 : Block 28 373 10 :=
  @merge 28 373 5 5 row28a373n5 row28a378n5

theorem s28a383u7 : After 28 383 7 20 :=
  after_end 383 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a383u7)

theorem s28a383u0 : After 28 383 0 27 :=
  after_step 383 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a383u0) s28a383u7

theorem row28a383n1 : Block 28 383 1 :=
  after_row 383 27 (by decide) s28a383u0

theorem s28a384u7 : After 28 384 7 20 :=
  after_end 384 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a384u7)

theorem s28a384u0 : After 28 384 0 27 :=
  after_step 384 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a384u0) s28a384u7

theorem row28a384n1 : Block 28 384 1 :=
  after_row 384 27 (by decide) s28a384u0

theorem row28a383n2 : Block 28 383 2 :=
  @merge 28 383 1 1 row28a383n1 row28a384n1

theorem s28a385u7 : After 28 385 7 20 :=
  after_end 385 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a385u7)

theorem s28a385u0 : After 28 385 0 27 :=
  after_step 385 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a385u0) s28a385u7

theorem row28a385n1 : Block 28 385 1 :=
  after_row 385 27 (by decide) s28a385u0

theorem s28a386u7 : After 28 386 7 20 :=
  after_end 386 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a386u7)

theorem s28a386u0 : After 28 386 0 27 :=
  after_step 386 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a386u0) s28a386u7

theorem row28a386n1 : Block 28 386 1 :=
  after_row 386 27 (by decide) s28a386u0

theorem s28a387u7 : After 28 387 7 20 :=
  after_end 387 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a387u7)

theorem s28a387u0 : After 28 387 0 27 :=
  after_step 387 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a387u0) s28a387u7

theorem row28a387n1 : Block 28 387 1 :=
  after_row 387 27 (by decide) s28a387u0

theorem row28a386n2 : Block 28 386 2 :=
  @merge 28 386 1 1 row28a386n1 row28a387n1

theorem row28a385n3 : Block 28 385 3 :=
  @merge 28 385 1 2 row28a385n1 row28a386n2

theorem row28a383n5 : Block 28 383 5 :=
  @merge 28 383 2 3 row28a383n2 row28a385n3

theorem s28a388u7 : After 28 388 7 20 :=
  after_end 388 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a388u7)

theorem s28a388u0 : After 28 388 0 27 :=
  after_step 388 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a388u0) s28a388u7

theorem row28a388n1 : Block 28 388 1 :=
  after_row 388 27 (by decide) s28a388u0

theorem s28a389u7 : After 28 389 7 20 :=
  after_end 389 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a389u7)

theorem s28a389u0 : After 28 389 0 27 :=
  after_step 389 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a389u0) s28a389u7

theorem row28a389n1 : Block 28 389 1 :=
  after_row 389 27 (by decide) s28a389u0

theorem row28a388n2 : Block 28 388 2 :=
  @merge 28 388 1 1 row28a388n1 row28a389n1

theorem s28a390u7 : After 28 390 7 20 :=
  after_end 390 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a390u7)

theorem s28a390u0 : After 28 390 0 27 :=
  after_step 390 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a390u0) s28a390u7

theorem row28a390n1 : Block 28 390 1 :=
  after_row 390 27 (by decide) s28a390u0

theorem s28a391u7 : After 28 391 7 20 :=
  after_end 391 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a391u7)

theorem s28a391u0 : After 28 391 0 27 :=
  after_step 391 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a391u0) s28a391u7

theorem row28a391n1 : Block 28 391 1 :=
  after_row 391 27 (by decide) s28a391u0

theorem s28a392u7 : After 28 392 7 20 :=
  after_end 392 7 20 (by decide) (by decide) (Light.liftFew Light.cs28a392u7)

theorem s28a392u0 : After 28 392 0 27 :=
  after_step 392 0 20 6 (by decide) (by decide) (Light.liftEarly Light.cs28a392u0) s28a392u7

theorem row28a392n1 : Block 28 392 1 :=
  after_row 392 27 (by decide) s28a392u0

theorem row28a391n2 : Block 28 391 2 :=
  @merge 28 391 1 1 row28a391n1 row28a392n1

theorem row28a390n3 : Block 28 390 3 :=
  @merge 28 390 1 2 row28a390n1 row28a391n2

theorem row28a388n5 : Block 28 388 5 :=
  @merge 28 388 2 3 row28a388n2 row28a390n3

theorem row28a383n10 : Block 28 383 10 :=
  @merge 28 383 5 5 row28a383n5 row28a388n5

theorem row28a373n20 : Block 28 373 20 :=
  @merge 28 373 10 10 row28a373n10 row28a383n10

theorem row28a58n90 : Block 28 58 90 :=
  @merge 28 58 45 45 row28a58n45 row28a103n45

theorem row28a148n90 : Block 28 148 90 :=
  @merge 28 148 45 45 row28a148n45 row28a193n45

theorem row28a58n180 : Block 28 58 180 :=
  @merge 28 58 90 90 row28a58n90 row28a148n90

theorem row28a238n90 : Block 28 238 90 :=
  @merge 28 238 45 45 row28a238n45 row28a283n45

theorem row28a328n65 : Block 28 328 65 :=
  @merge 28 328 45 20 row28a328n45 row28a373n20

theorem row28a238n155 : Block 28 238 155 :=
  @merge 28 238 90 65 row28a238n90 row28a328n65

theorem row28a58n335 : Block 28 58 335 :=
  @merge 28 58 180 155 row28a58n180 row28a238n155

theorem s29a60u0 : After 29 60 0 28 :=
  after_end 60 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a60u0)

theorem row29a60n1 : Block 29 60 1 :=
  after_row 60 28 (by decide) s29a60u0

theorem s29a61u0 : After 29 61 0 28 :=
  after_end 61 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a61u0)

theorem row29a61n1 : Block 29 61 1 :=
  after_row 61 28 (by decide) s29a61u0

theorem row29a60n2 : Block 29 60 2 :=
  @merge 29 60 1 1 row29a60n1 row29a61n1

theorem s29a62u0 : After 29 62 0 28 :=
  after_end 62 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a62u0)

theorem row29a62n1 : Block 29 62 1 :=
  after_row 62 28 (by decide) s29a62u0

theorem s29a63u0 : After 29 63 0 28 :=
  after_end 63 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a63u0)

theorem row29a63n1 : Block 29 63 1 :=
  after_row 63 28 (by decide) s29a63u0

theorem s29a64u0 : After 29 64 0 28 :=
  after_end 64 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a64u0)

theorem row29a64n1 : Block 29 64 1 :=
  after_row 64 28 (by decide) s29a64u0

theorem row29a63n2 : Block 29 63 2 :=
  @merge 29 63 1 1 row29a63n1 row29a64n1

theorem row29a62n3 : Block 29 62 3 :=
  @merge 29 62 1 2 row29a62n1 row29a63n2

theorem row29a60n5 : Block 29 60 5 :=
  @merge 29 60 2 3 row29a60n2 row29a62n3

theorem s29a65u0 : After 29 65 0 28 :=
  after_end 65 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a65u0)

theorem row29a65n1 : Block 29 65 1 :=
  after_row 65 28 (by decide) s29a65u0

theorem s29a66u0 : After 29 66 0 28 :=
  after_end 66 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a66u0)

theorem row29a66n1 : Block 29 66 1 :=
  after_row 66 28 (by decide) s29a66u0

theorem s29a67u0 : After 29 67 0 28 :=
  after_end 67 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a67u0)

theorem row29a67n1 : Block 29 67 1 :=
  after_row 67 28 (by decide) s29a67u0

theorem row29a66n2 : Block 29 66 2 :=
  @merge 29 66 1 1 row29a66n1 row29a67n1

theorem row29a65n3 : Block 29 65 3 :=
  @merge 29 65 1 2 row29a65n1 row29a66n2

theorem s29a68u0 : After 29 68 0 28 :=
  after_end 68 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a68u0)

theorem row29a68n1 : Block 29 68 1 :=
  after_row 68 28 (by decide) s29a68u0

theorem s29a69u0 : After 29 69 0 28 :=
  after_end 69 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a69u0)

theorem row29a69n1 : Block 29 69 1 :=
  after_row 69 28 (by decide) s29a69u0

theorem s29a70u0 : After 29 70 0 28 :=
  after_end 70 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a70u0)

theorem row29a70n1 : Block 29 70 1 :=
  after_row 70 28 (by decide) s29a70u0

theorem row29a69n2 : Block 29 69 2 :=
  @merge 29 69 1 1 row29a69n1 row29a70n1

theorem row29a68n3 : Block 29 68 3 :=
  @merge 29 68 1 2 row29a68n1 row29a69n2

theorem row29a65n6 : Block 29 65 6 :=
  @merge 29 65 3 3 row29a65n3 row29a68n3

theorem row29a60n11 : Block 29 60 11 :=
  @merge 29 60 5 6 row29a60n5 row29a65n6

theorem s29a71u0 : After 29 71 0 28 :=
  after_end 71 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a71u0)

theorem row29a71n1 : Block 29 71 1 :=
  after_row 71 28 (by decide) s29a71u0

theorem s29a72u0 : After 29 72 0 28 :=
  after_end 72 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a72u0)

theorem row29a72n1 : Block 29 72 1 :=
  after_row 72 28 (by decide) s29a72u0

theorem row29a71n2 : Block 29 71 2 :=
  @merge 29 71 1 1 row29a71n1 row29a72n1

theorem s29a73u0 : After 29 73 0 28 :=
  after_end 73 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a73u0)

theorem row29a73n1 : Block 29 73 1 :=
  after_row 73 28 (by decide) s29a73u0

theorem s29a74u0 : After 29 74 0 28 :=
  after_end 74 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a74u0)

theorem row29a74n1 : Block 29 74 1 :=
  after_row 74 28 (by decide) s29a74u0

theorem s29a75u0 : After 29 75 0 28 :=
  after_end 75 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a75u0)

theorem row29a75n1 : Block 29 75 1 :=
  after_row 75 28 (by decide) s29a75u0

theorem row29a74n2 : Block 29 74 2 :=
  @merge 29 74 1 1 row29a74n1 row29a75n1

theorem row29a73n3 : Block 29 73 3 :=
  @merge 29 73 1 2 row29a73n1 row29a74n2

theorem row29a71n5 : Block 29 71 5 :=
  @merge 29 71 2 3 row29a71n2 row29a73n3

theorem s29a76u0 : After 29 76 0 28 :=
  after_end 76 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a76u0)

theorem row29a76n1 : Block 29 76 1 :=
  after_row 76 28 (by decide) s29a76u0

theorem s29a77u0 : After 29 77 0 28 :=
  after_end 77 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a77u0)

theorem row29a77n1 : Block 29 77 1 :=
  after_row 77 28 (by decide) s29a77u0

theorem s29a78u0 : After 29 78 0 28 :=
  after_end 78 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a78u0)

theorem row29a78n1 : Block 29 78 1 :=
  after_row 78 28 (by decide) s29a78u0

theorem row29a77n2 : Block 29 77 2 :=
  @merge 29 77 1 1 row29a77n1 row29a78n1

theorem row29a76n3 : Block 29 76 3 :=
  @merge 29 76 1 2 row29a76n1 row29a77n2

theorem s29a79u0 : After 29 79 0 28 :=
  after_end 79 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a79u0)

theorem row29a79n1 : Block 29 79 1 :=
  after_row 79 28 (by decide) s29a79u0

theorem s29a80u0 : After 29 80 0 28 :=
  after_end 80 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a80u0)

theorem row29a80n1 : Block 29 80 1 :=
  after_row 80 28 (by decide) s29a80u0

theorem s29a81u0 : After 29 81 0 28 :=
  after_end 81 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a81u0)

theorem row29a81n1 : Block 29 81 1 :=
  after_row 81 28 (by decide) s29a81u0

theorem row29a80n2 : Block 29 80 2 :=
  @merge 29 80 1 1 row29a80n1 row29a81n1

theorem row29a79n3 : Block 29 79 3 :=
  @merge 29 79 1 2 row29a79n1 row29a80n2

theorem row29a76n6 : Block 29 76 6 :=
  @merge 29 76 3 3 row29a76n3 row29a79n3

theorem row29a71n11 : Block 29 71 11 :=
  @merge 29 71 5 6 row29a71n5 row29a76n6

theorem row29a60n22 : Block 29 60 22 :=
  @merge 29 60 11 11 row29a60n11 row29a71n11

theorem s29a82u0 : After 29 82 0 28 :=
  after_end 82 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a82u0)

theorem row29a82n1 : Block 29 82 1 :=
  after_row 82 28 (by decide) s29a82u0

theorem s29a83u0 : After 29 83 0 28 :=
  after_end 83 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a83u0)

theorem row29a83n1 : Block 29 83 1 :=
  after_row 83 28 (by decide) s29a83u0

theorem row29a82n2 : Block 29 82 2 :=
  @merge 29 82 1 1 row29a82n1 row29a83n1

theorem s29a84u0 : After 29 84 0 28 :=
  after_end 84 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a84u0)

theorem row29a84n1 : Block 29 84 1 :=
  after_row 84 28 (by decide) s29a84u0

theorem s29a85u0 : After 29 85 0 28 :=
  after_end 85 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a85u0)

theorem row29a85n1 : Block 29 85 1 :=
  after_row 85 28 (by decide) s29a85u0

theorem s29a86u0 : After 29 86 0 28 :=
  after_end 86 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a86u0)

theorem row29a86n1 : Block 29 86 1 :=
  after_row 86 28 (by decide) s29a86u0

theorem row29a85n2 : Block 29 85 2 :=
  @merge 29 85 1 1 row29a85n1 row29a86n1

theorem row29a84n3 : Block 29 84 3 :=
  @merge 29 84 1 2 row29a84n1 row29a85n2

theorem row29a82n5 : Block 29 82 5 :=
  @merge 29 82 2 3 row29a82n2 row29a84n3

theorem s29a87u0 : After 29 87 0 28 :=
  after_end 87 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a87u0)

theorem row29a87n1 : Block 29 87 1 :=
  after_row 87 28 (by decide) s29a87u0

theorem s29a88u0 : After 29 88 0 28 :=
  after_end 88 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a88u0)

theorem row29a88n1 : Block 29 88 1 :=
  after_row 88 28 (by decide) s29a88u0

theorem s29a89u0 : After 29 89 0 28 :=
  after_end 89 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a89u0)

theorem row29a89n1 : Block 29 89 1 :=
  after_row 89 28 (by decide) s29a89u0

theorem row29a88n2 : Block 29 88 2 :=
  @merge 29 88 1 1 row29a88n1 row29a89n1

theorem row29a87n3 : Block 29 87 3 :=
  @merge 29 87 1 2 row29a87n1 row29a88n2

theorem s29a90u0 : After 29 90 0 28 :=
  after_end 90 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a90u0)

theorem row29a90n1 : Block 29 90 1 :=
  after_row 90 28 (by decide) s29a90u0

theorem s29a91u0 : After 29 91 0 28 :=
  after_end 91 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a91u0)

theorem row29a91n1 : Block 29 91 1 :=
  after_row 91 28 (by decide) s29a91u0

theorem s29a92u0 : After 29 92 0 28 :=
  after_end 92 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a92u0)

theorem row29a92n1 : Block 29 92 1 :=
  after_row 92 28 (by decide) s29a92u0

theorem row29a91n2 : Block 29 91 2 :=
  @merge 29 91 1 1 row29a91n1 row29a92n1

theorem row29a90n3 : Block 29 90 3 :=
  @merge 29 90 1 2 row29a90n1 row29a91n2

theorem row29a87n6 : Block 29 87 6 :=
  @merge 29 87 3 3 row29a87n3 row29a90n3

theorem row29a82n11 : Block 29 82 11 :=
  @merge 29 82 5 6 row29a82n5 row29a87n6

theorem s29a93u0 : After 29 93 0 28 :=
  after_end 93 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a93u0)

theorem row29a93n1 : Block 29 93 1 :=
  after_row 93 28 (by decide) s29a93u0

theorem s29a94u0 : After 29 94 0 28 :=
  after_end 94 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a94u0)

theorem row29a94n1 : Block 29 94 1 :=
  after_row 94 28 (by decide) s29a94u0

theorem s29a95u0 : After 29 95 0 28 :=
  after_end 95 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a95u0)

theorem row29a95n1 : Block 29 95 1 :=
  after_row 95 28 (by decide) s29a95u0

theorem row29a94n2 : Block 29 94 2 :=
  @merge 29 94 1 1 row29a94n1 row29a95n1

theorem row29a93n3 : Block 29 93 3 :=
  @merge 29 93 1 2 row29a93n1 row29a94n2

theorem s29a96u0 : After 29 96 0 28 :=
  after_end 96 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a96u0)

theorem row29a96n1 : Block 29 96 1 :=
  after_row 96 28 (by decide) s29a96u0

theorem s29a97u0 : After 29 97 0 28 :=
  after_end 97 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a97u0)

theorem row29a97n1 : Block 29 97 1 :=
  after_row 97 28 (by decide) s29a97u0

theorem s29a98u0 : After 29 98 0 28 :=
  after_end 98 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a98u0)

theorem row29a98n1 : Block 29 98 1 :=
  after_row 98 28 (by decide) s29a98u0

theorem row29a97n2 : Block 29 97 2 :=
  @merge 29 97 1 1 row29a97n1 row29a98n1

theorem row29a96n3 : Block 29 96 3 :=
  @merge 29 96 1 2 row29a96n1 row29a97n2

theorem row29a93n6 : Block 29 93 6 :=
  @merge 29 93 3 3 row29a93n3 row29a96n3

theorem s29a99u0 : After 29 99 0 28 :=
  after_end 99 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a99u0)

theorem row29a99n1 : Block 29 99 1 :=
  after_row 99 28 (by decide) s29a99u0

theorem s29a100u0 : After 29 100 0 28 :=
  after_end 100 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a100u0)

theorem row29a100n1 : Block 29 100 1 :=
  after_row 100 28 (by decide) s29a100u0

theorem s29a101u0 : After 29 101 0 28 :=
  after_end 101 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a101u0)

theorem row29a101n1 : Block 29 101 1 :=
  after_row 101 28 (by decide) s29a101u0

theorem row29a100n2 : Block 29 100 2 :=
  @merge 29 100 1 1 row29a100n1 row29a101n1

theorem row29a99n3 : Block 29 99 3 :=
  @merge 29 99 1 2 row29a99n1 row29a100n2

theorem s29a102u0 : After 29 102 0 28 :=
  after_end 102 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a102u0)

theorem row29a102n1 : Block 29 102 1 :=
  after_row 102 28 (by decide) s29a102u0

theorem s29a103u0 : After 29 103 0 28 :=
  after_end 103 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a103u0)

theorem row29a103n1 : Block 29 103 1 :=
  after_row 103 28 (by decide) s29a103u0

theorem s29a104u0 : After 29 104 0 28 :=
  after_end 104 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a104u0)

theorem row29a104n1 : Block 29 104 1 :=
  after_row 104 28 (by decide) s29a104u0

theorem row29a103n2 : Block 29 103 2 :=
  @merge 29 103 1 1 row29a103n1 row29a104n1

theorem row29a102n3 : Block 29 102 3 :=
  @merge 29 102 1 2 row29a102n1 row29a103n2

theorem row29a99n6 : Block 29 99 6 :=
  @merge 29 99 3 3 row29a99n3 row29a102n3

theorem row29a93n12 : Block 29 93 12 :=
  @merge 29 93 6 6 row29a93n6 row29a99n6

theorem row29a82n23 : Block 29 82 23 :=
  @merge 29 82 11 12 row29a82n11 row29a93n12

theorem row29a60n45 : Block 29 60 45 :=
  @merge 29 60 22 23 row29a60n22 row29a82n23

theorem s29a105u0 : After 29 105 0 28 :=
  after_end 105 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a105u0)

theorem row29a105n1 : Block 29 105 1 :=
  after_row 105 28 (by decide) s29a105u0

theorem s29a106u0 : After 29 106 0 28 :=
  after_end 106 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a106u0)

theorem row29a106n1 : Block 29 106 1 :=
  after_row 106 28 (by decide) s29a106u0

theorem row29a105n2 : Block 29 105 2 :=
  @merge 29 105 1 1 row29a105n1 row29a106n1

theorem s29a107u0 : After 29 107 0 28 :=
  after_end 107 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a107u0)

theorem row29a107n1 : Block 29 107 1 :=
  after_row 107 28 (by decide) s29a107u0

theorem s29a108u0 : After 29 108 0 28 :=
  after_end 108 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a108u0)

theorem row29a108n1 : Block 29 108 1 :=
  after_row 108 28 (by decide) s29a108u0

theorem s29a109u0 : After 29 109 0 28 :=
  after_end 109 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a109u0)

theorem row29a109n1 : Block 29 109 1 :=
  after_row 109 28 (by decide) s29a109u0

theorem row29a108n2 : Block 29 108 2 :=
  @merge 29 108 1 1 row29a108n1 row29a109n1

theorem row29a107n3 : Block 29 107 3 :=
  @merge 29 107 1 2 row29a107n1 row29a108n2

theorem row29a105n5 : Block 29 105 5 :=
  @merge 29 105 2 3 row29a105n2 row29a107n3

theorem s29a110u0 : After 29 110 0 28 :=
  after_end 110 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a110u0)

theorem row29a110n1 : Block 29 110 1 :=
  after_row 110 28 (by decide) s29a110u0

theorem s29a111u0 : After 29 111 0 28 :=
  after_end 111 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a111u0)

theorem row29a111n1 : Block 29 111 1 :=
  after_row 111 28 (by decide) s29a111u0

theorem s29a112u0 : After 29 112 0 28 :=
  after_end 112 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a112u0)

theorem row29a112n1 : Block 29 112 1 :=
  after_row 112 28 (by decide) s29a112u0

theorem row29a111n2 : Block 29 111 2 :=
  @merge 29 111 1 1 row29a111n1 row29a112n1

theorem row29a110n3 : Block 29 110 3 :=
  @merge 29 110 1 2 row29a110n1 row29a111n2

theorem s29a113u0 : After 29 113 0 28 :=
  after_end 113 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a113u0)

theorem row29a113n1 : Block 29 113 1 :=
  after_row 113 28 (by decide) s29a113u0

theorem s29a114u0 : After 29 114 0 28 :=
  after_end 114 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a114u0)

theorem row29a114n1 : Block 29 114 1 :=
  after_row 114 28 (by decide) s29a114u0

theorem s29a115u0 : After 29 115 0 28 :=
  after_end 115 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a115u0)

theorem row29a115n1 : Block 29 115 1 :=
  after_row 115 28 (by decide) s29a115u0

theorem row29a114n2 : Block 29 114 2 :=
  @merge 29 114 1 1 row29a114n1 row29a115n1

theorem row29a113n3 : Block 29 113 3 :=
  @merge 29 113 1 2 row29a113n1 row29a114n2

theorem row29a110n6 : Block 29 110 6 :=
  @merge 29 110 3 3 row29a110n3 row29a113n3

theorem row29a105n11 : Block 29 105 11 :=
  @merge 29 105 5 6 row29a105n5 row29a110n6

theorem s29a116u0 : After 29 116 0 28 :=
  after_end 116 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a116u0)

theorem row29a116n1 : Block 29 116 1 :=
  after_row 116 28 (by decide) s29a116u0

theorem s29a117u0 : After 29 117 0 28 :=
  after_end 117 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a117u0)

theorem row29a117n1 : Block 29 117 1 :=
  after_row 117 28 (by decide) s29a117u0

theorem row29a116n2 : Block 29 116 2 :=
  @merge 29 116 1 1 row29a116n1 row29a117n1

theorem s29a118u0 : After 29 118 0 28 :=
  after_end 118 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a118u0)

theorem row29a118n1 : Block 29 118 1 :=
  after_row 118 28 (by decide) s29a118u0

theorem s29a119u0 : After 29 119 0 28 :=
  after_end 119 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a119u0)

theorem row29a119n1 : Block 29 119 1 :=
  after_row 119 28 (by decide) s29a119u0

theorem s29a120u0 : After 29 120 0 28 :=
  after_end 120 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a120u0)

theorem row29a120n1 : Block 29 120 1 :=
  after_row 120 28 (by decide) s29a120u0

theorem row29a119n2 : Block 29 119 2 :=
  @merge 29 119 1 1 row29a119n1 row29a120n1

theorem row29a118n3 : Block 29 118 3 :=
  @merge 29 118 1 2 row29a118n1 row29a119n2

theorem row29a116n5 : Block 29 116 5 :=
  @merge 29 116 2 3 row29a116n2 row29a118n3

theorem s29a121u0 : After 29 121 0 28 :=
  after_end 121 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a121u0)

theorem row29a121n1 : Block 29 121 1 :=
  after_row 121 28 (by decide) s29a121u0

theorem s29a122u0 : After 29 122 0 28 :=
  after_end 122 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a122u0)

theorem row29a122n1 : Block 29 122 1 :=
  after_row 122 28 (by decide) s29a122u0

theorem s29a123u0 : After 29 123 0 28 :=
  after_end 123 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a123u0)

theorem row29a123n1 : Block 29 123 1 :=
  after_row 123 28 (by decide) s29a123u0

theorem row29a122n2 : Block 29 122 2 :=
  @merge 29 122 1 1 row29a122n1 row29a123n1

theorem row29a121n3 : Block 29 121 3 :=
  @merge 29 121 1 2 row29a121n1 row29a122n2

theorem s29a124u0 : After 29 124 0 28 :=
  after_end 124 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a124u0)

theorem row29a124n1 : Block 29 124 1 :=
  after_row 124 28 (by decide) s29a124u0

theorem s29a125u0 : After 29 125 0 28 :=
  after_end 125 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a125u0)

theorem row29a125n1 : Block 29 125 1 :=
  after_row 125 28 (by decide) s29a125u0

theorem s29a126u0 : After 29 126 0 28 :=
  after_end 126 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a126u0)

theorem row29a126n1 : Block 29 126 1 :=
  after_row 126 28 (by decide) s29a126u0

theorem row29a125n2 : Block 29 125 2 :=
  @merge 29 125 1 1 row29a125n1 row29a126n1

theorem row29a124n3 : Block 29 124 3 :=
  @merge 29 124 1 2 row29a124n1 row29a125n2

theorem row29a121n6 : Block 29 121 6 :=
  @merge 29 121 3 3 row29a121n3 row29a124n3

theorem row29a116n11 : Block 29 116 11 :=
  @merge 29 116 5 6 row29a116n5 row29a121n6

theorem row29a105n22 : Block 29 105 22 :=
  @merge 29 105 11 11 row29a105n11 row29a116n11

theorem s29a127u0 : After 29 127 0 28 :=
  after_end 127 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a127u0)

theorem row29a127n1 : Block 29 127 1 :=
  after_row 127 28 (by decide) s29a127u0

theorem s29a128u0 : After 29 128 0 28 :=
  after_end 128 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a128u0)

theorem row29a128n1 : Block 29 128 1 :=
  after_row 128 28 (by decide) s29a128u0

theorem row29a127n2 : Block 29 127 2 :=
  @merge 29 127 1 1 row29a127n1 row29a128n1

theorem s29a129u0 : After 29 129 0 28 :=
  after_end 129 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a129u0)

theorem row29a129n1 : Block 29 129 1 :=
  after_row 129 28 (by decide) s29a129u0

theorem s29a130u0 : After 29 130 0 28 :=
  after_end 130 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a130u0)

theorem row29a130n1 : Block 29 130 1 :=
  after_row 130 28 (by decide) s29a130u0

theorem s29a131u0 : After 29 131 0 28 :=
  after_end 131 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a131u0)

theorem row29a131n1 : Block 29 131 1 :=
  after_row 131 28 (by decide) s29a131u0

theorem row29a130n2 : Block 29 130 2 :=
  @merge 29 130 1 1 row29a130n1 row29a131n1

theorem row29a129n3 : Block 29 129 3 :=
  @merge 29 129 1 2 row29a129n1 row29a130n2

theorem row29a127n5 : Block 29 127 5 :=
  @merge 29 127 2 3 row29a127n2 row29a129n3

theorem s29a132u0 : After 29 132 0 28 :=
  after_end 132 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a132u0)

theorem row29a132n1 : Block 29 132 1 :=
  after_row 132 28 (by decide) s29a132u0

theorem s29a133u0 : After 29 133 0 28 :=
  after_end 133 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a133u0)

theorem row29a133n1 : Block 29 133 1 :=
  after_row 133 28 (by decide) s29a133u0

theorem s29a134u0 : After 29 134 0 28 :=
  after_end 134 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a134u0)

theorem row29a134n1 : Block 29 134 1 :=
  after_row 134 28 (by decide) s29a134u0

theorem row29a133n2 : Block 29 133 2 :=
  @merge 29 133 1 1 row29a133n1 row29a134n1

theorem row29a132n3 : Block 29 132 3 :=
  @merge 29 132 1 2 row29a132n1 row29a133n2

theorem s29a135u0 : After 29 135 0 28 :=
  after_end 135 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a135u0)

theorem row29a135n1 : Block 29 135 1 :=
  after_row 135 28 (by decide) s29a135u0

theorem s29a136u0 : After 29 136 0 28 :=
  after_end 136 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a136u0)

theorem row29a136n1 : Block 29 136 1 :=
  after_row 136 28 (by decide) s29a136u0

theorem s29a137u0 : After 29 137 0 28 :=
  after_end 137 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a137u0)

theorem row29a137n1 : Block 29 137 1 :=
  after_row 137 28 (by decide) s29a137u0

theorem row29a136n2 : Block 29 136 2 :=
  @merge 29 136 1 1 row29a136n1 row29a137n1

theorem row29a135n3 : Block 29 135 3 :=
  @merge 29 135 1 2 row29a135n1 row29a136n2

theorem row29a132n6 : Block 29 132 6 :=
  @merge 29 132 3 3 row29a132n3 row29a135n3

theorem row29a127n11 : Block 29 127 11 :=
  @merge 29 127 5 6 row29a127n5 row29a132n6

theorem s29a138u0 : After 29 138 0 28 :=
  after_end 138 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a138u0)

theorem row29a138n1 : Block 29 138 1 :=
  after_row 138 28 (by decide) s29a138u0

theorem s29a139u0 : After 29 139 0 28 :=
  after_end 139 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a139u0)

theorem row29a139n1 : Block 29 139 1 :=
  after_row 139 28 (by decide) s29a139u0

theorem s29a140u0 : After 29 140 0 28 :=
  after_end 140 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a140u0)

theorem row29a140n1 : Block 29 140 1 :=
  after_row 140 28 (by decide) s29a140u0

theorem row29a139n2 : Block 29 139 2 :=
  @merge 29 139 1 1 row29a139n1 row29a140n1

theorem row29a138n3 : Block 29 138 3 :=
  @merge 29 138 1 2 row29a138n1 row29a139n2

theorem s29a141u0 : After 29 141 0 28 :=
  after_end 141 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a141u0)

theorem row29a141n1 : Block 29 141 1 :=
  after_row 141 28 (by decide) s29a141u0

theorem s29a142u0 : After 29 142 0 28 :=
  after_end 142 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a142u0)

theorem row29a142n1 : Block 29 142 1 :=
  after_row 142 28 (by decide) s29a142u0

theorem s29a143u0 : After 29 143 0 28 :=
  after_end 143 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a143u0)

theorem row29a143n1 : Block 29 143 1 :=
  after_row 143 28 (by decide) s29a143u0

theorem row29a142n2 : Block 29 142 2 :=
  @merge 29 142 1 1 row29a142n1 row29a143n1

theorem row29a141n3 : Block 29 141 3 :=
  @merge 29 141 1 2 row29a141n1 row29a142n2

theorem row29a138n6 : Block 29 138 6 :=
  @merge 29 138 3 3 row29a138n3 row29a141n3

theorem s29a144u0 : After 29 144 0 28 :=
  after_end 144 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a144u0)

theorem row29a144n1 : Block 29 144 1 :=
  after_row 144 28 (by decide) s29a144u0

theorem s29a145u0 : After 29 145 0 28 :=
  after_end 145 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a145u0)

theorem row29a145n1 : Block 29 145 1 :=
  after_row 145 28 (by decide) s29a145u0

theorem s29a146u0 : After 29 146 0 28 :=
  after_end 146 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a146u0)

theorem row29a146n1 : Block 29 146 1 :=
  after_row 146 28 (by decide) s29a146u0

theorem row29a145n2 : Block 29 145 2 :=
  @merge 29 145 1 1 row29a145n1 row29a146n1

theorem row29a144n3 : Block 29 144 3 :=
  @merge 29 144 1 2 row29a144n1 row29a145n2

theorem s29a147u0 : After 29 147 0 28 :=
  after_end 147 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a147u0)

theorem row29a147n1 : Block 29 147 1 :=
  after_row 147 28 (by decide) s29a147u0

theorem s29a148u0 : After 29 148 0 28 :=
  after_end 148 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a148u0)

theorem row29a148n1 : Block 29 148 1 :=
  after_row 148 28 (by decide) s29a148u0

theorem s29a149u0 : After 29 149 0 28 :=
  after_end 149 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a149u0)

theorem row29a149n1 : Block 29 149 1 :=
  after_row 149 28 (by decide) s29a149u0

theorem row29a148n2 : Block 29 148 2 :=
  @merge 29 148 1 1 row29a148n1 row29a149n1

theorem row29a147n3 : Block 29 147 3 :=
  @merge 29 147 1 2 row29a147n1 row29a148n2

theorem row29a144n6 : Block 29 144 6 :=
  @merge 29 144 3 3 row29a144n3 row29a147n3

theorem row29a138n12 : Block 29 138 12 :=
  @merge 29 138 6 6 row29a138n6 row29a144n6

theorem row29a127n23 : Block 29 127 23 :=
  @merge 29 127 11 12 row29a127n11 row29a138n12

theorem row29a105n45 : Block 29 105 45 :=
  @merge 29 105 22 23 row29a105n22 row29a127n23

theorem s29a150u0 : After 29 150 0 28 :=
  after_end 150 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a150u0)

theorem row29a150n1 : Block 29 150 1 :=
  after_row 150 28 (by decide) s29a150u0

theorem s29a151u0 : After 29 151 0 28 :=
  after_end 151 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a151u0)

theorem row29a151n1 : Block 29 151 1 :=
  after_row 151 28 (by decide) s29a151u0

theorem row29a150n2 : Block 29 150 2 :=
  @merge 29 150 1 1 row29a150n1 row29a151n1

theorem s29a152u0 : After 29 152 0 28 :=
  after_end 152 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a152u0)

theorem row29a152n1 : Block 29 152 1 :=
  after_row 152 28 (by decide) s29a152u0

theorem s29a153u0 : After 29 153 0 28 :=
  after_end 153 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a153u0)

theorem row29a153n1 : Block 29 153 1 :=
  after_row 153 28 (by decide) s29a153u0

theorem s29a154u0 : After 29 154 0 28 :=
  after_end 154 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a154u0)

theorem row29a154n1 : Block 29 154 1 :=
  after_row 154 28 (by decide) s29a154u0

theorem row29a153n2 : Block 29 153 2 :=
  @merge 29 153 1 1 row29a153n1 row29a154n1

theorem row29a152n3 : Block 29 152 3 :=
  @merge 29 152 1 2 row29a152n1 row29a153n2

theorem row29a150n5 : Block 29 150 5 :=
  @merge 29 150 2 3 row29a150n2 row29a152n3

theorem s29a155u0 : After 29 155 0 28 :=
  after_end 155 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a155u0)

theorem row29a155n1 : Block 29 155 1 :=
  after_row 155 28 (by decide) s29a155u0

theorem s29a156u0 : After 29 156 0 28 :=
  after_end 156 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a156u0)

theorem row29a156n1 : Block 29 156 1 :=
  after_row 156 28 (by decide) s29a156u0

theorem s29a157u0 : After 29 157 0 28 :=
  after_end 157 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a157u0)

theorem row29a157n1 : Block 29 157 1 :=
  after_row 157 28 (by decide) s29a157u0

theorem row29a156n2 : Block 29 156 2 :=
  @merge 29 156 1 1 row29a156n1 row29a157n1

theorem row29a155n3 : Block 29 155 3 :=
  @merge 29 155 1 2 row29a155n1 row29a156n2

theorem s29a158u0 : After 29 158 0 28 :=
  after_end 158 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a158u0)

theorem row29a158n1 : Block 29 158 1 :=
  after_row 158 28 (by decide) s29a158u0

theorem s29a159u0 : After 29 159 0 28 :=
  after_end 159 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a159u0)

theorem row29a159n1 : Block 29 159 1 :=
  after_row 159 28 (by decide) s29a159u0

theorem s29a160u0 : After 29 160 0 28 :=
  after_end 160 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a160u0)

theorem row29a160n1 : Block 29 160 1 :=
  after_row 160 28 (by decide) s29a160u0

theorem row29a159n2 : Block 29 159 2 :=
  @merge 29 159 1 1 row29a159n1 row29a160n1

theorem row29a158n3 : Block 29 158 3 :=
  @merge 29 158 1 2 row29a158n1 row29a159n2

theorem row29a155n6 : Block 29 155 6 :=
  @merge 29 155 3 3 row29a155n3 row29a158n3

theorem row29a150n11 : Block 29 150 11 :=
  @merge 29 150 5 6 row29a150n5 row29a155n6

theorem s29a161u0 : After 29 161 0 28 :=
  after_end 161 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a161u0)

theorem row29a161n1 : Block 29 161 1 :=
  after_row 161 28 (by decide) s29a161u0

theorem s29a162u0 : After 29 162 0 28 :=
  after_end 162 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a162u0)

theorem row29a162n1 : Block 29 162 1 :=
  after_row 162 28 (by decide) s29a162u0

theorem row29a161n2 : Block 29 161 2 :=
  @merge 29 161 1 1 row29a161n1 row29a162n1

theorem s29a163u0 : After 29 163 0 28 :=
  after_end 163 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a163u0)

theorem row29a163n1 : Block 29 163 1 :=
  after_row 163 28 (by decide) s29a163u0

theorem s29a164u0 : After 29 164 0 28 :=
  after_end 164 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a164u0)

theorem row29a164n1 : Block 29 164 1 :=
  after_row 164 28 (by decide) s29a164u0

theorem s29a165u0 : After 29 165 0 28 :=
  after_end 165 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a165u0)

theorem row29a165n1 : Block 29 165 1 :=
  after_row 165 28 (by decide) s29a165u0

theorem row29a164n2 : Block 29 164 2 :=
  @merge 29 164 1 1 row29a164n1 row29a165n1

theorem row29a163n3 : Block 29 163 3 :=
  @merge 29 163 1 2 row29a163n1 row29a164n2

theorem row29a161n5 : Block 29 161 5 :=
  @merge 29 161 2 3 row29a161n2 row29a163n3

theorem s29a166u0 : After 29 166 0 28 :=
  after_end 166 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a166u0)

theorem row29a166n1 : Block 29 166 1 :=
  after_row 166 28 (by decide) s29a166u0

theorem s29a167u0 : After 29 167 0 28 :=
  after_end 167 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a167u0)

theorem row29a167n1 : Block 29 167 1 :=
  after_row 167 28 (by decide) s29a167u0

theorem s29a168u0 : After 29 168 0 28 :=
  after_end 168 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a168u0)

theorem row29a168n1 : Block 29 168 1 :=
  after_row 168 28 (by decide) s29a168u0

theorem row29a167n2 : Block 29 167 2 :=
  @merge 29 167 1 1 row29a167n1 row29a168n1

theorem row29a166n3 : Block 29 166 3 :=
  @merge 29 166 1 2 row29a166n1 row29a167n2

theorem s29a169u0 : After 29 169 0 28 :=
  after_end 169 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a169u0)

theorem row29a169n1 : Block 29 169 1 :=
  after_row 169 28 (by decide) s29a169u0

theorem s29a170u0 : After 29 170 0 28 :=
  after_end 170 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a170u0)

theorem row29a170n1 : Block 29 170 1 :=
  after_row 170 28 (by decide) s29a170u0

theorem s29a171u0 : After 29 171 0 28 :=
  after_end 171 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a171u0)

theorem row29a171n1 : Block 29 171 1 :=
  after_row 171 28 (by decide) s29a171u0

theorem row29a170n2 : Block 29 170 2 :=
  @merge 29 170 1 1 row29a170n1 row29a171n1

theorem row29a169n3 : Block 29 169 3 :=
  @merge 29 169 1 2 row29a169n1 row29a170n2

theorem row29a166n6 : Block 29 166 6 :=
  @merge 29 166 3 3 row29a166n3 row29a169n3

theorem row29a161n11 : Block 29 161 11 :=
  @merge 29 161 5 6 row29a161n5 row29a166n6

theorem row29a150n22 : Block 29 150 22 :=
  @merge 29 150 11 11 row29a150n11 row29a161n11

theorem s29a172u0 : After 29 172 0 28 :=
  after_end 172 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a172u0)

theorem row29a172n1 : Block 29 172 1 :=
  after_row 172 28 (by decide) s29a172u0

theorem s29a173u0 : After 29 173 0 28 :=
  after_end 173 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a173u0)

theorem row29a173n1 : Block 29 173 1 :=
  after_row 173 28 (by decide) s29a173u0

theorem row29a172n2 : Block 29 172 2 :=
  @merge 29 172 1 1 row29a172n1 row29a173n1

theorem s29a174u0 : After 29 174 0 28 :=
  after_end 174 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a174u0)

theorem row29a174n1 : Block 29 174 1 :=
  after_row 174 28 (by decide) s29a174u0

theorem s29a175u0 : After 29 175 0 28 :=
  after_end 175 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a175u0)

theorem row29a175n1 : Block 29 175 1 :=
  after_row 175 28 (by decide) s29a175u0

theorem s29a176u0 : After 29 176 0 28 :=
  after_end 176 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a176u0)

theorem row29a176n1 : Block 29 176 1 :=
  after_row 176 28 (by decide) s29a176u0

theorem row29a175n2 : Block 29 175 2 :=
  @merge 29 175 1 1 row29a175n1 row29a176n1

theorem row29a174n3 : Block 29 174 3 :=
  @merge 29 174 1 2 row29a174n1 row29a175n2

theorem row29a172n5 : Block 29 172 5 :=
  @merge 29 172 2 3 row29a172n2 row29a174n3

theorem s29a177u0 : After 29 177 0 28 :=
  after_end 177 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a177u0)

theorem row29a177n1 : Block 29 177 1 :=
  after_row 177 28 (by decide) s29a177u0

theorem s29a178u0 : After 29 178 0 28 :=
  after_end 178 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a178u0)

theorem row29a178n1 : Block 29 178 1 :=
  after_row 178 28 (by decide) s29a178u0

theorem s29a179u0 : After 29 179 0 28 :=
  after_end 179 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a179u0)

theorem row29a179n1 : Block 29 179 1 :=
  after_row 179 28 (by decide) s29a179u0

theorem row29a178n2 : Block 29 178 2 :=
  @merge 29 178 1 1 row29a178n1 row29a179n1

theorem row29a177n3 : Block 29 177 3 :=
  @merge 29 177 1 2 row29a177n1 row29a178n2

theorem s29a180u0 : After 29 180 0 28 :=
  after_end 180 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a180u0)

theorem row29a180n1 : Block 29 180 1 :=
  after_row 180 28 (by decide) s29a180u0

theorem s29a181u0 : After 29 181 0 28 :=
  after_end 181 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a181u0)

theorem row29a181n1 : Block 29 181 1 :=
  after_row 181 28 (by decide) s29a181u0

theorem s29a182u0 : After 29 182 0 28 :=
  after_end 182 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a182u0)

theorem row29a182n1 : Block 29 182 1 :=
  after_row 182 28 (by decide) s29a182u0

theorem row29a181n2 : Block 29 181 2 :=
  @merge 29 181 1 1 row29a181n1 row29a182n1

theorem row29a180n3 : Block 29 180 3 :=
  @merge 29 180 1 2 row29a180n1 row29a181n2

theorem row29a177n6 : Block 29 177 6 :=
  @merge 29 177 3 3 row29a177n3 row29a180n3

theorem row29a172n11 : Block 29 172 11 :=
  @merge 29 172 5 6 row29a172n5 row29a177n6

theorem s29a183u0 : After 29 183 0 28 :=
  after_end 183 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a183u0)

theorem row29a183n1 : Block 29 183 1 :=
  after_row 183 28 (by decide) s29a183u0

theorem s29a184u0 : After 29 184 0 28 :=
  after_end 184 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a184u0)

theorem row29a184n1 : Block 29 184 1 :=
  after_row 184 28 (by decide) s29a184u0

theorem s29a185u0 : After 29 185 0 28 :=
  after_end 185 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a185u0)

theorem row29a185n1 : Block 29 185 1 :=
  after_row 185 28 (by decide) s29a185u0

theorem row29a184n2 : Block 29 184 2 :=
  @merge 29 184 1 1 row29a184n1 row29a185n1

theorem row29a183n3 : Block 29 183 3 :=
  @merge 29 183 1 2 row29a183n1 row29a184n2

theorem s29a186u0 : After 29 186 0 28 :=
  after_end 186 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a186u0)

theorem row29a186n1 : Block 29 186 1 :=
  after_row 186 28 (by decide) s29a186u0

theorem s29a187u0 : After 29 187 0 28 :=
  after_end 187 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a187u0)

theorem row29a187n1 : Block 29 187 1 :=
  after_row 187 28 (by decide) s29a187u0

theorem s29a188u0 : After 29 188 0 28 :=
  after_end 188 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a188u0)

theorem row29a188n1 : Block 29 188 1 :=
  after_row 188 28 (by decide) s29a188u0

theorem row29a187n2 : Block 29 187 2 :=
  @merge 29 187 1 1 row29a187n1 row29a188n1

theorem row29a186n3 : Block 29 186 3 :=
  @merge 29 186 1 2 row29a186n1 row29a187n2

theorem row29a183n6 : Block 29 183 6 :=
  @merge 29 183 3 3 row29a183n3 row29a186n3

theorem s29a189u0 : After 29 189 0 28 :=
  after_end 189 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a189u0)

theorem row29a189n1 : Block 29 189 1 :=
  after_row 189 28 (by decide) s29a189u0

theorem s29a190u0 : After 29 190 0 28 :=
  after_end 190 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a190u0)

theorem row29a190n1 : Block 29 190 1 :=
  after_row 190 28 (by decide) s29a190u0

theorem s29a191u0 : After 29 191 0 28 :=
  after_end 191 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a191u0)

theorem row29a191n1 : Block 29 191 1 :=
  after_row 191 28 (by decide) s29a191u0

theorem row29a190n2 : Block 29 190 2 :=
  @merge 29 190 1 1 row29a190n1 row29a191n1

theorem row29a189n3 : Block 29 189 3 :=
  @merge 29 189 1 2 row29a189n1 row29a190n2

theorem s29a192u0 : After 29 192 0 28 :=
  after_end 192 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a192u0)

theorem row29a192n1 : Block 29 192 1 :=
  after_row 192 28 (by decide) s29a192u0

theorem s29a193u0 : After 29 193 0 28 :=
  after_end 193 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a193u0)

theorem row29a193n1 : Block 29 193 1 :=
  after_row 193 28 (by decide) s29a193u0

theorem s29a194u0 : After 29 194 0 28 :=
  after_end 194 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a194u0)

theorem row29a194n1 : Block 29 194 1 :=
  after_row 194 28 (by decide) s29a194u0

theorem row29a193n2 : Block 29 193 2 :=
  @merge 29 193 1 1 row29a193n1 row29a194n1

theorem row29a192n3 : Block 29 192 3 :=
  @merge 29 192 1 2 row29a192n1 row29a193n2

theorem row29a189n6 : Block 29 189 6 :=
  @merge 29 189 3 3 row29a189n3 row29a192n3

theorem row29a183n12 : Block 29 183 12 :=
  @merge 29 183 6 6 row29a183n6 row29a189n6

theorem row29a172n23 : Block 29 172 23 :=
  @merge 29 172 11 12 row29a172n11 row29a183n12

theorem row29a150n45 : Block 29 150 45 :=
  @merge 29 150 22 23 row29a150n22 row29a172n23

theorem s29a195u0 : After 29 195 0 28 :=
  after_end 195 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a195u0)

theorem row29a195n1 : Block 29 195 1 :=
  after_row 195 28 (by decide) s29a195u0

theorem s29a196u0 : After 29 196 0 28 :=
  after_end 196 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a196u0)

theorem row29a196n1 : Block 29 196 1 :=
  after_row 196 28 (by decide) s29a196u0

theorem row29a195n2 : Block 29 195 2 :=
  @merge 29 195 1 1 row29a195n1 row29a196n1

theorem s29a197u0 : After 29 197 0 28 :=
  after_end 197 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a197u0)

theorem row29a197n1 : Block 29 197 1 :=
  after_row 197 28 (by decide) s29a197u0

theorem s29a198u0 : After 29 198 0 28 :=
  after_end 198 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a198u0)

theorem row29a198n1 : Block 29 198 1 :=
  after_row 198 28 (by decide) s29a198u0

theorem s29a199u0 : After 29 199 0 28 :=
  after_end 199 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a199u0)

theorem row29a199n1 : Block 29 199 1 :=
  after_row 199 28 (by decide) s29a199u0

theorem row29a198n2 : Block 29 198 2 :=
  @merge 29 198 1 1 row29a198n1 row29a199n1

theorem row29a197n3 : Block 29 197 3 :=
  @merge 29 197 1 2 row29a197n1 row29a198n2

theorem row29a195n5 : Block 29 195 5 :=
  @merge 29 195 2 3 row29a195n2 row29a197n3

theorem s29a200u0 : After 29 200 0 28 :=
  after_end 200 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a200u0)

theorem row29a200n1 : Block 29 200 1 :=
  after_row 200 28 (by decide) s29a200u0

theorem s29a201u0 : After 29 201 0 28 :=
  after_end 201 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a201u0)

theorem row29a201n1 : Block 29 201 1 :=
  after_row 201 28 (by decide) s29a201u0

theorem s29a202u0 : After 29 202 0 28 :=
  after_end 202 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a202u0)

theorem row29a202n1 : Block 29 202 1 :=
  after_row 202 28 (by decide) s29a202u0

theorem row29a201n2 : Block 29 201 2 :=
  @merge 29 201 1 1 row29a201n1 row29a202n1

theorem row29a200n3 : Block 29 200 3 :=
  @merge 29 200 1 2 row29a200n1 row29a201n2

theorem s29a203u0 : After 29 203 0 28 :=
  after_end 203 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a203u0)

theorem row29a203n1 : Block 29 203 1 :=
  after_row 203 28 (by decide) s29a203u0

theorem s29a204u0 : After 29 204 0 28 :=
  after_end 204 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a204u0)

theorem row29a204n1 : Block 29 204 1 :=
  after_row 204 28 (by decide) s29a204u0

theorem s29a205u0 : After 29 205 0 28 :=
  after_end 205 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a205u0)

theorem row29a205n1 : Block 29 205 1 :=
  after_row 205 28 (by decide) s29a205u0

theorem row29a204n2 : Block 29 204 2 :=
  @merge 29 204 1 1 row29a204n1 row29a205n1

theorem row29a203n3 : Block 29 203 3 :=
  @merge 29 203 1 2 row29a203n1 row29a204n2

theorem row29a200n6 : Block 29 200 6 :=
  @merge 29 200 3 3 row29a200n3 row29a203n3

theorem row29a195n11 : Block 29 195 11 :=
  @merge 29 195 5 6 row29a195n5 row29a200n6

theorem s29a206u0 : After 29 206 0 28 :=
  after_end 206 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a206u0)

theorem row29a206n1 : Block 29 206 1 :=
  after_row 206 28 (by decide) s29a206u0

theorem s29a207u0 : After 29 207 0 28 :=
  after_end 207 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a207u0)

theorem row29a207n1 : Block 29 207 1 :=
  after_row 207 28 (by decide) s29a207u0

theorem row29a206n2 : Block 29 206 2 :=
  @merge 29 206 1 1 row29a206n1 row29a207n1

theorem s29a208u0 : After 29 208 0 28 :=
  after_end 208 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a208u0)

theorem row29a208n1 : Block 29 208 1 :=
  after_row 208 28 (by decide) s29a208u0

theorem s29a209u0 : After 29 209 0 28 :=
  after_end 209 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a209u0)

theorem row29a209n1 : Block 29 209 1 :=
  after_row 209 28 (by decide) s29a209u0

theorem s29a210u0 : After 29 210 0 28 :=
  after_end 210 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a210u0)

theorem row29a210n1 : Block 29 210 1 :=
  after_row 210 28 (by decide) s29a210u0

theorem row29a209n2 : Block 29 209 2 :=
  @merge 29 209 1 1 row29a209n1 row29a210n1

theorem row29a208n3 : Block 29 208 3 :=
  @merge 29 208 1 2 row29a208n1 row29a209n2

theorem row29a206n5 : Block 29 206 5 :=
  @merge 29 206 2 3 row29a206n2 row29a208n3

theorem s29a211u0 : After 29 211 0 28 :=
  after_end 211 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a211u0)

theorem row29a211n1 : Block 29 211 1 :=
  after_row 211 28 (by decide) s29a211u0

theorem s29a212u0 : After 29 212 0 28 :=
  after_end 212 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a212u0)

theorem row29a212n1 : Block 29 212 1 :=
  after_row 212 28 (by decide) s29a212u0

theorem s29a213u0 : After 29 213 0 28 :=
  after_end 213 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a213u0)

theorem row29a213n1 : Block 29 213 1 :=
  after_row 213 28 (by decide) s29a213u0

theorem row29a212n2 : Block 29 212 2 :=
  @merge 29 212 1 1 row29a212n1 row29a213n1

theorem row29a211n3 : Block 29 211 3 :=
  @merge 29 211 1 2 row29a211n1 row29a212n2

theorem s29a214u0 : After 29 214 0 28 :=
  after_end 214 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a214u0)

theorem row29a214n1 : Block 29 214 1 :=
  after_row 214 28 (by decide) s29a214u0

theorem s29a215u0 : After 29 215 0 28 :=
  after_end 215 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a215u0)

theorem row29a215n1 : Block 29 215 1 :=
  after_row 215 28 (by decide) s29a215u0

theorem s29a216u0 : After 29 216 0 28 :=
  after_end 216 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a216u0)

theorem row29a216n1 : Block 29 216 1 :=
  after_row 216 28 (by decide) s29a216u0

theorem row29a215n2 : Block 29 215 2 :=
  @merge 29 215 1 1 row29a215n1 row29a216n1

theorem row29a214n3 : Block 29 214 3 :=
  @merge 29 214 1 2 row29a214n1 row29a215n2

theorem row29a211n6 : Block 29 211 6 :=
  @merge 29 211 3 3 row29a211n3 row29a214n3

theorem row29a206n11 : Block 29 206 11 :=
  @merge 29 206 5 6 row29a206n5 row29a211n6

theorem row29a195n22 : Block 29 195 22 :=
  @merge 29 195 11 11 row29a195n11 row29a206n11

theorem s29a217u0 : After 29 217 0 28 :=
  after_end 217 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a217u0)

theorem row29a217n1 : Block 29 217 1 :=
  after_row 217 28 (by decide) s29a217u0

theorem s29a218u0 : After 29 218 0 28 :=
  after_end 218 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a218u0)

theorem row29a218n1 : Block 29 218 1 :=
  after_row 218 28 (by decide) s29a218u0

theorem row29a217n2 : Block 29 217 2 :=
  @merge 29 217 1 1 row29a217n1 row29a218n1

theorem s29a219u0 : After 29 219 0 28 :=
  after_end 219 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a219u0)

theorem row29a219n1 : Block 29 219 1 :=
  after_row 219 28 (by decide) s29a219u0

theorem s29a220u0 : After 29 220 0 28 :=
  after_end 220 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a220u0)

theorem row29a220n1 : Block 29 220 1 :=
  after_row 220 28 (by decide) s29a220u0

theorem s29a221u0 : After 29 221 0 28 :=
  after_end 221 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a221u0)

theorem row29a221n1 : Block 29 221 1 :=
  after_row 221 28 (by decide) s29a221u0

theorem row29a220n2 : Block 29 220 2 :=
  @merge 29 220 1 1 row29a220n1 row29a221n1

theorem row29a219n3 : Block 29 219 3 :=
  @merge 29 219 1 2 row29a219n1 row29a220n2

theorem row29a217n5 : Block 29 217 5 :=
  @merge 29 217 2 3 row29a217n2 row29a219n3

theorem s29a222u0 : After 29 222 0 28 :=
  after_end 222 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a222u0)

theorem row29a222n1 : Block 29 222 1 :=
  after_row 222 28 (by decide) s29a222u0

theorem s29a223u0 : After 29 223 0 28 :=
  after_end 223 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a223u0)

theorem row29a223n1 : Block 29 223 1 :=
  after_row 223 28 (by decide) s29a223u0

theorem s29a224u0 : After 29 224 0 28 :=
  after_end 224 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a224u0)

theorem row29a224n1 : Block 29 224 1 :=
  after_row 224 28 (by decide) s29a224u0

theorem row29a223n2 : Block 29 223 2 :=
  @merge 29 223 1 1 row29a223n1 row29a224n1

theorem row29a222n3 : Block 29 222 3 :=
  @merge 29 222 1 2 row29a222n1 row29a223n2

theorem s29a225u0 : After 29 225 0 28 :=
  after_end 225 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a225u0)

theorem row29a225n1 : Block 29 225 1 :=
  after_row 225 28 (by decide) s29a225u0

theorem s29a226u0 : After 29 226 0 28 :=
  after_end 226 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a226u0)

theorem row29a226n1 : Block 29 226 1 :=
  after_row 226 28 (by decide) s29a226u0

theorem s29a227u0 : After 29 227 0 28 :=
  after_end 227 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a227u0)

theorem row29a227n1 : Block 29 227 1 :=
  after_row 227 28 (by decide) s29a227u0

theorem row29a226n2 : Block 29 226 2 :=
  @merge 29 226 1 1 row29a226n1 row29a227n1

theorem row29a225n3 : Block 29 225 3 :=
  @merge 29 225 1 2 row29a225n1 row29a226n2

theorem row29a222n6 : Block 29 222 6 :=
  @merge 29 222 3 3 row29a222n3 row29a225n3

theorem row29a217n11 : Block 29 217 11 :=
  @merge 29 217 5 6 row29a217n5 row29a222n6

theorem s29a228u0 : After 29 228 0 28 :=
  after_end 228 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a228u0)

theorem row29a228n1 : Block 29 228 1 :=
  after_row 228 28 (by decide) s29a228u0

theorem s29a229u0 : After 29 229 0 28 :=
  after_end 229 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a229u0)

theorem row29a229n1 : Block 29 229 1 :=
  after_row 229 28 (by decide) s29a229u0

theorem s29a230u0 : After 29 230 0 28 :=
  after_end 230 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a230u0)

theorem row29a230n1 : Block 29 230 1 :=
  after_row 230 28 (by decide) s29a230u0

theorem row29a229n2 : Block 29 229 2 :=
  @merge 29 229 1 1 row29a229n1 row29a230n1

theorem row29a228n3 : Block 29 228 3 :=
  @merge 29 228 1 2 row29a228n1 row29a229n2

theorem s29a231u0 : After 29 231 0 28 :=
  after_end 231 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a231u0)

theorem row29a231n1 : Block 29 231 1 :=
  after_row 231 28 (by decide) s29a231u0

theorem s29a232u0 : After 29 232 0 28 :=
  after_end 232 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a232u0)

theorem row29a232n1 : Block 29 232 1 :=
  after_row 232 28 (by decide) s29a232u0

theorem s29a233u0 : After 29 233 0 28 :=
  after_end 233 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a233u0)

theorem row29a233n1 : Block 29 233 1 :=
  after_row 233 28 (by decide) s29a233u0

theorem row29a232n2 : Block 29 232 2 :=
  @merge 29 232 1 1 row29a232n1 row29a233n1

theorem row29a231n3 : Block 29 231 3 :=
  @merge 29 231 1 2 row29a231n1 row29a232n2

theorem row29a228n6 : Block 29 228 6 :=
  @merge 29 228 3 3 row29a228n3 row29a231n3

theorem s29a234u0 : After 29 234 0 28 :=
  after_end 234 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a234u0)

theorem row29a234n1 : Block 29 234 1 :=
  after_row 234 28 (by decide) s29a234u0

theorem s29a235u0 : After 29 235 0 28 :=
  after_end 235 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a235u0)

theorem row29a235n1 : Block 29 235 1 :=
  after_row 235 28 (by decide) s29a235u0

theorem s29a236u0 : After 29 236 0 28 :=
  after_end 236 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a236u0)

theorem row29a236n1 : Block 29 236 1 :=
  after_row 236 28 (by decide) s29a236u0

theorem row29a235n2 : Block 29 235 2 :=
  @merge 29 235 1 1 row29a235n1 row29a236n1

theorem row29a234n3 : Block 29 234 3 :=
  @merge 29 234 1 2 row29a234n1 row29a235n2

theorem s29a237u0 : After 29 237 0 28 :=
  after_end 237 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a237u0)

theorem row29a237n1 : Block 29 237 1 :=
  after_row 237 28 (by decide) s29a237u0

theorem s29a238u0 : After 29 238 0 28 :=
  after_end 238 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a238u0)

theorem row29a238n1 : Block 29 238 1 :=
  after_row 238 28 (by decide) s29a238u0

theorem s29a239u0 : After 29 239 0 28 :=
  after_end 239 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a239u0)

theorem row29a239n1 : Block 29 239 1 :=
  after_row 239 28 (by decide) s29a239u0

theorem row29a238n2 : Block 29 238 2 :=
  @merge 29 238 1 1 row29a238n1 row29a239n1

theorem row29a237n3 : Block 29 237 3 :=
  @merge 29 237 1 2 row29a237n1 row29a238n2

theorem row29a234n6 : Block 29 234 6 :=
  @merge 29 234 3 3 row29a234n3 row29a237n3

theorem row29a228n12 : Block 29 228 12 :=
  @merge 29 228 6 6 row29a228n6 row29a234n6

theorem row29a217n23 : Block 29 217 23 :=
  @merge 29 217 11 12 row29a217n11 row29a228n12

theorem row29a195n45 : Block 29 195 45 :=
  @merge 29 195 22 23 row29a195n22 row29a217n23

theorem s29a240u0 : After 29 240 0 28 :=
  after_end 240 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a240u0)

theorem row29a240n1 : Block 29 240 1 :=
  after_row 240 28 (by decide) s29a240u0

theorem s29a241u0 : After 29 241 0 28 :=
  after_end 241 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a241u0)

theorem row29a241n1 : Block 29 241 1 :=
  after_row 241 28 (by decide) s29a241u0

theorem row29a240n2 : Block 29 240 2 :=
  @merge 29 240 1 1 row29a240n1 row29a241n1

theorem s29a242u0 : After 29 242 0 28 :=
  after_end 242 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a242u0)

theorem row29a242n1 : Block 29 242 1 :=
  after_row 242 28 (by decide) s29a242u0

theorem s29a243u0 : After 29 243 0 28 :=
  after_end 243 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a243u0)

theorem row29a243n1 : Block 29 243 1 :=
  after_row 243 28 (by decide) s29a243u0

theorem s29a244u0 : After 29 244 0 28 :=
  after_end 244 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a244u0)

theorem row29a244n1 : Block 29 244 1 :=
  after_row 244 28 (by decide) s29a244u0

theorem row29a243n2 : Block 29 243 2 :=
  @merge 29 243 1 1 row29a243n1 row29a244n1

theorem row29a242n3 : Block 29 242 3 :=
  @merge 29 242 1 2 row29a242n1 row29a243n2

theorem row29a240n5 : Block 29 240 5 :=
  @merge 29 240 2 3 row29a240n2 row29a242n3

theorem s29a245u0 : After 29 245 0 28 :=
  after_end 245 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a245u0)

theorem row29a245n1 : Block 29 245 1 :=
  after_row 245 28 (by decide) s29a245u0

theorem s29a246u0 : After 29 246 0 28 :=
  after_end 246 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a246u0)

theorem row29a246n1 : Block 29 246 1 :=
  after_row 246 28 (by decide) s29a246u0

theorem s29a247u0 : After 29 247 0 28 :=
  after_end 247 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a247u0)

theorem row29a247n1 : Block 29 247 1 :=
  after_row 247 28 (by decide) s29a247u0

theorem row29a246n2 : Block 29 246 2 :=
  @merge 29 246 1 1 row29a246n1 row29a247n1

theorem row29a245n3 : Block 29 245 3 :=
  @merge 29 245 1 2 row29a245n1 row29a246n2

theorem s29a248u0 : After 29 248 0 28 :=
  after_end 248 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a248u0)

theorem row29a248n1 : Block 29 248 1 :=
  after_row 248 28 (by decide) s29a248u0

theorem s29a249u0 : After 29 249 0 28 :=
  after_end 249 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a249u0)

theorem row29a249n1 : Block 29 249 1 :=
  after_row 249 28 (by decide) s29a249u0

theorem s29a250u0 : After 29 250 0 28 :=
  after_end 250 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a250u0)

theorem row29a250n1 : Block 29 250 1 :=
  after_row 250 28 (by decide) s29a250u0

theorem row29a249n2 : Block 29 249 2 :=
  @merge 29 249 1 1 row29a249n1 row29a250n1

theorem row29a248n3 : Block 29 248 3 :=
  @merge 29 248 1 2 row29a248n1 row29a249n2

theorem row29a245n6 : Block 29 245 6 :=
  @merge 29 245 3 3 row29a245n3 row29a248n3

theorem row29a240n11 : Block 29 240 11 :=
  @merge 29 240 5 6 row29a240n5 row29a245n6

theorem s29a251u0 : After 29 251 0 28 :=
  after_end 251 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a251u0)

theorem row29a251n1 : Block 29 251 1 :=
  after_row 251 28 (by decide) s29a251u0

theorem s29a252u0 : After 29 252 0 28 :=
  after_end 252 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a252u0)

theorem row29a252n1 : Block 29 252 1 :=
  after_row 252 28 (by decide) s29a252u0

theorem row29a251n2 : Block 29 251 2 :=
  @merge 29 251 1 1 row29a251n1 row29a252n1

theorem s29a253u0 : After 29 253 0 28 :=
  after_end 253 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a253u0)

theorem row29a253n1 : Block 29 253 1 :=
  after_row 253 28 (by decide) s29a253u0

theorem s29a254u0 : After 29 254 0 28 :=
  after_end 254 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a254u0)

theorem row29a254n1 : Block 29 254 1 :=
  after_row 254 28 (by decide) s29a254u0

theorem s29a255u0 : After 29 255 0 28 :=
  after_end 255 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a255u0)

theorem row29a255n1 : Block 29 255 1 :=
  after_row 255 28 (by decide) s29a255u0

theorem row29a254n2 : Block 29 254 2 :=
  @merge 29 254 1 1 row29a254n1 row29a255n1

theorem row29a253n3 : Block 29 253 3 :=
  @merge 29 253 1 2 row29a253n1 row29a254n2

theorem row29a251n5 : Block 29 251 5 :=
  @merge 29 251 2 3 row29a251n2 row29a253n3

theorem s29a256u0 : After 29 256 0 28 :=
  after_end 256 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a256u0)

theorem row29a256n1 : Block 29 256 1 :=
  after_row 256 28 (by decide) s29a256u0

theorem s29a257u0 : After 29 257 0 28 :=
  after_end 257 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a257u0)

theorem row29a257n1 : Block 29 257 1 :=
  after_row 257 28 (by decide) s29a257u0

theorem s29a258u0 : After 29 258 0 28 :=
  after_end 258 0 28 (by decide) (by decide) (Light.liftFew Light.cs29a258u0)

theorem row29a258n1 : Block 29 258 1 :=
  after_row 258 28 (by decide) s29a258u0

theorem row29a257n2 : Block 29 257 2 :=
  @merge 29 257 1 1 row29a257n1 row29a258n1

theorem row29a256n3 : Block 29 256 3 :=
  @merge 29 256 1 2 row29a256n1 row29a257n2

theorem s29a259u10 : After 29 259 10 18 :=
  after_end 259 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a259u10)

theorem s29a259u0 : After 29 259 0 28 :=
  after_step 259 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a259u0) s29a259u10

theorem row29a259n1 : Block 29 259 1 :=
  after_row 259 28 (by decide) s29a259u0

theorem s29a260u10 : After 29 260 10 18 :=
  after_end 260 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a260u10)

theorem s29a260u0 : After 29 260 0 28 :=
  after_step 260 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a260u0) s29a260u10

theorem row29a260n1 : Block 29 260 1 :=
  after_row 260 28 (by decide) s29a260u0

theorem s29a261u10 : After 29 261 10 18 :=
  after_end 261 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a261u10)

theorem s29a261u0 : After 29 261 0 28 :=
  after_step 261 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a261u0) s29a261u10

theorem row29a261n1 : Block 29 261 1 :=
  after_row 261 28 (by decide) s29a261u0

theorem row29a260n2 : Block 29 260 2 :=
  @merge 29 260 1 1 row29a260n1 row29a261n1

theorem row29a259n3 : Block 29 259 3 :=
  @merge 29 259 1 2 row29a259n1 row29a260n2

theorem row29a256n6 : Block 29 256 6 :=
  @merge 29 256 3 3 row29a256n3 row29a259n3

theorem row29a251n11 : Block 29 251 11 :=
  @merge 29 251 5 6 row29a251n5 row29a256n6

theorem row29a240n22 : Block 29 240 22 :=
  @merge 29 240 11 11 row29a240n11 row29a251n11

theorem s29a262u10 : After 29 262 10 18 :=
  after_end 262 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a262u10)

theorem s29a262u0 : After 29 262 0 28 :=
  after_step 262 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a262u0) s29a262u10

theorem row29a262n1 : Block 29 262 1 :=
  after_row 262 28 (by decide) s29a262u0

theorem s29a263u10 : After 29 263 10 18 :=
  after_end 263 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a263u10)

theorem s29a263u0 : After 29 263 0 28 :=
  after_step 263 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a263u0) s29a263u10

theorem row29a263n1 : Block 29 263 1 :=
  after_row 263 28 (by decide) s29a263u0

theorem row29a262n2 : Block 29 262 2 :=
  @merge 29 262 1 1 row29a262n1 row29a263n1

theorem s29a264u10 : After 29 264 10 18 :=
  after_end 264 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a264u10)

theorem s29a264u0 : After 29 264 0 28 :=
  after_step 264 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a264u0) s29a264u10

theorem row29a264n1 : Block 29 264 1 :=
  after_row 264 28 (by decide) s29a264u0

theorem s29a265u10 : After 29 265 10 18 :=
  after_end 265 10 18 (by decide) (by decide) (Light.liftFew Light.cs29a265u10)

theorem s29a265u0 : After 29 265 0 28 :=
  after_step 265 0 18 9 (by decide) (by decide) (Light.liftEarly Light.cs29a265u0) s29a265u10

theorem row29a265n1 : Block 29 265 1 :=
  after_row 265 28 (by decide) s29a265u0

theorem s29a266u9 : After 29 266 9 19 :=
  after_end 266 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a266u9)

theorem s29a266u0 : After 29 266 0 28 :=
  after_step 266 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a266u0) s29a266u9

theorem row29a266n1 : Block 29 266 1 :=
  after_row 266 28 (by decide) s29a266u0

theorem row29a265n2 : Block 29 265 2 :=
  @merge 29 265 1 1 row29a265n1 row29a266n1

theorem row29a264n3 : Block 29 264 3 :=
  @merge 29 264 1 2 row29a264n1 row29a265n2

theorem row29a262n5 : Block 29 262 5 :=
  @merge 29 262 2 3 row29a262n2 row29a264n3

theorem s29a267u9 : After 29 267 9 19 :=
  after_end 267 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a267u9)

theorem s29a267u0 : After 29 267 0 28 :=
  after_step 267 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a267u0) s29a267u9

theorem row29a267n1 : Block 29 267 1 :=
  after_row 267 28 (by decide) s29a267u0

theorem s29a268u9 : After 29 268 9 19 :=
  after_end 268 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a268u9)

theorem s29a268u0 : After 29 268 0 28 :=
  after_step 268 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a268u0) s29a268u9

theorem row29a268n1 : Block 29 268 1 :=
  after_row 268 28 (by decide) s29a268u0

theorem s29a269u9 : After 29 269 9 19 :=
  after_end 269 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a269u9)

theorem s29a269u0 : After 29 269 0 28 :=
  after_step 269 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a269u0) s29a269u9

theorem row29a269n1 : Block 29 269 1 :=
  after_row 269 28 (by decide) s29a269u0

theorem row29a268n2 : Block 29 268 2 :=
  @merge 29 268 1 1 row29a268n1 row29a269n1

theorem row29a267n3 : Block 29 267 3 :=
  @merge 29 267 1 2 row29a267n1 row29a268n2

theorem s29a270u9 : After 29 270 9 19 :=
  after_end 270 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a270u9)

theorem s29a270u0 : After 29 270 0 28 :=
  after_step 270 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a270u0) s29a270u9

theorem row29a270n1 : Block 29 270 1 :=
  after_row 270 28 (by decide) s29a270u0

theorem s29a271u9 : After 29 271 9 19 :=
  after_end 271 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a271u9)

theorem s29a271u0 : After 29 271 0 28 :=
  after_step 271 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a271u0) s29a271u9

theorem row29a271n1 : Block 29 271 1 :=
  after_row 271 28 (by decide) s29a271u0

theorem s29a272u9 : After 29 272 9 19 :=
  after_end 272 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a272u9)

theorem s29a272u0 : After 29 272 0 28 :=
  after_step 272 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a272u0) s29a272u9

theorem row29a272n1 : Block 29 272 1 :=
  after_row 272 28 (by decide) s29a272u0

theorem row29a271n2 : Block 29 271 2 :=
  @merge 29 271 1 1 row29a271n1 row29a272n1

theorem row29a270n3 : Block 29 270 3 :=
  @merge 29 270 1 2 row29a270n1 row29a271n2

theorem row29a267n6 : Block 29 267 6 :=
  @merge 29 267 3 3 row29a267n3 row29a270n3

theorem row29a262n11 : Block 29 262 11 :=
  @merge 29 262 5 6 row29a262n5 row29a267n6

theorem s29a273u9 : After 29 273 9 19 :=
  after_end 273 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a273u9)

theorem s29a273u0 : After 29 273 0 28 :=
  after_step 273 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a273u0) s29a273u9

theorem row29a273n1 : Block 29 273 1 :=
  after_row 273 28 (by decide) s29a273u0

theorem s29a274u9 : After 29 274 9 19 :=
  after_end 274 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a274u9)

theorem s29a274u0 : After 29 274 0 28 :=
  after_step 274 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a274u0) s29a274u9

theorem row29a274n1 : Block 29 274 1 :=
  after_row 274 28 (by decide) s29a274u0

theorem s29a275u9 : After 29 275 9 19 :=
  after_end 275 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a275u9)

theorem s29a275u0 : After 29 275 0 28 :=
  after_step 275 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a275u0) s29a275u9

theorem row29a275n1 : Block 29 275 1 :=
  after_row 275 28 (by decide) s29a275u0

theorem row29a274n2 : Block 29 274 2 :=
  @merge 29 274 1 1 row29a274n1 row29a275n1

theorem row29a273n3 : Block 29 273 3 :=
  @merge 29 273 1 2 row29a273n1 row29a274n2

theorem s29a276u9 : After 29 276 9 19 :=
  after_end 276 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a276u9)

theorem s29a276u0 : After 29 276 0 28 :=
  after_step 276 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a276u0) s29a276u9

theorem row29a276n1 : Block 29 276 1 :=
  after_row 276 28 (by decide) s29a276u0

theorem s29a277u9 : After 29 277 9 19 :=
  after_end 277 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a277u9)

theorem s29a277u0 : After 29 277 0 28 :=
  after_step 277 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a277u0) s29a277u9

theorem row29a277n1 : Block 29 277 1 :=
  after_row 277 28 (by decide) s29a277u0

theorem s29a278u9 : After 29 278 9 19 :=
  after_end 278 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a278u9)

theorem s29a278u0 : After 29 278 0 28 :=
  after_step 278 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a278u0) s29a278u9

theorem row29a278n1 : Block 29 278 1 :=
  after_row 278 28 (by decide) s29a278u0

theorem row29a277n2 : Block 29 277 2 :=
  @merge 29 277 1 1 row29a277n1 row29a278n1

theorem row29a276n3 : Block 29 276 3 :=
  @merge 29 276 1 2 row29a276n1 row29a277n2

theorem row29a273n6 : Block 29 273 6 :=
  @merge 29 273 3 3 row29a273n3 row29a276n3

theorem s29a279u9 : After 29 279 9 19 :=
  after_end 279 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a279u9)

theorem s29a279u0 : After 29 279 0 28 :=
  after_step 279 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a279u0) s29a279u9

theorem row29a279n1 : Block 29 279 1 :=
  after_row 279 28 (by decide) s29a279u0

theorem s29a280u9 : After 29 280 9 19 :=
  after_end 280 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a280u9)

theorem s29a280u0 : After 29 280 0 28 :=
  after_step 280 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a280u0) s29a280u9

theorem row29a280n1 : Block 29 280 1 :=
  after_row 280 28 (by decide) s29a280u0

theorem s29a281u9 : After 29 281 9 19 :=
  after_end 281 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a281u9)

theorem s29a281u0 : After 29 281 0 28 :=
  after_step 281 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a281u0) s29a281u9

theorem row29a281n1 : Block 29 281 1 :=
  after_row 281 28 (by decide) s29a281u0

theorem row29a280n2 : Block 29 280 2 :=
  @merge 29 280 1 1 row29a280n1 row29a281n1

theorem row29a279n3 : Block 29 279 3 :=
  @merge 29 279 1 2 row29a279n1 row29a280n2

theorem s29a282u9 : After 29 282 9 19 :=
  after_end 282 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a282u9)

theorem s29a282u0 : After 29 282 0 28 :=
  after_step 282 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a282u0) s29a282u9

theorem row29a282n1 : Block 29 282 1 :=
  after_row 282 28 (by decide) s29a282u0

theorem s29a283u9 : After 29 283 9 19 :=
  after_end 283 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a283u9)

theorem s29a283u0 : After 29 283 0 28 :=
  after_step 283 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a283u0) s29a283u9

theorem row29a283n1 : Block 29 283 1 :=
  after_row 283 28 (by decide) s29a283u0

theorem s29a284u9 : After 29 284 9 19 :=
  after_end 284 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a284u9)

theorem s29a284u0 : After 29 284 0 28 :=
  after_step 284 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a284u0) s29a284u9

theorem row29a284n1 : Block 29 284 1 :=
  after_row 284 28 (by decide) s29a284u0

theorem row29a283n2 : Block 29 283 2 :=
  @merge 29 283 1 1 row29a283n1 row29a284n1

theorem row29a282n3 : Block 29 282 3 :=
  @merge 29 282 1 2 row29a282n1 row29a283n2

theorem row29a279n6 : Block 29 279 6 :=
  @merge 29 279 3 3 row29a279n3 row29a282n3

theorem row29a273n12 : Block 29 273 12 :=
  @merge 29 273 6 6 row29a273n6 row29a279n6

theorem row29a262n23 : Block 29 262 23 :=
  @merge 29 262 11 12 row29a262n11 row29a273n12

theorem row29a240n45 : Block 29 240 45 :=
  @merge 29 240 22 23 row29a240n22 row29a262n23

theorem s29a285u9 : After 29 285 9 19 :=
  after_end 285 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a285u9)

theorem s29a285u0 : After 29 285 0 28 :=
  after_step 285 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a285u0) s29a285u9

theorem row29a285n1 : Block 29 285 1 :=
  after_row 285 28 (by decide) s29a285u0

theorem s29a286u9 : After 29 286 9 19 :=
  after_end 286 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a286u9)

theorem s29a286u0 : After 29 286 0 28 :=
  after_step 286 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a286u0) s29a286u9

theorem row29a286n1 : Block 29 286 1 :=
  after_row 286 28 (by decide) s29a286u0

theorem row29a285n2 : Block 29 285 2 :=
  @merge 29 285 1 1 row29a285n1 row29a286n1

theorem s29a287u9 : After 29 287 9 19 :=
  after_end 287 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a287u9)

theorem s29a287u0 : After 29 287 0 28 :=
  after_step 287 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a287u0) s29a287u9

theorem row29a287n1 : Block 29 287 1 :=
  after_row 287 28 (by decide) s29a287u0

theorem s29a288u9 : After 29 288 9 19 :=
  after_end 288 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a288u9)

theorem s29a288u0 : After 29 288 0 28 :=
  after_step 288 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a288u0) s29a288u9

theorem row29a288n1 : Block 29 288 1 :=
  after_row 288 28 (by decide) s29a288u0

theorem s29a289u9 : After 29 289 9 19 :=
  after_end 289 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a289u9)

theorem s29a289u0 : After 29 289 0 28 :=
  after_step 289 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a289u0) s29a289u9

theorem row29a289n1 : Block 29 289 1 :=
  after_row 289 28 (by decide) s29a289u0

theorem row29a288n2 : Block 29 288 2 :=
  @merge 29 288 1 1 row29a288n1 row29a289n1

theorem row29a287n3 : Block 29 287 3 :=
  @merge 29 287 1 2 row29a287n1 row29a288n2

theorem row29a285n5 : Block 29 285 5 :=
  @merge 29 285 2 3 row29a285n2 row29a287n3

theorem s29a290u9 : After 29 290 9 19 :=
  after_end 290 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a290u9)

theorem s29a290u0 : After 29 290 0 28 :=
  after_step 290 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a290u0) s29a290u9

theorem row29a290n1 : Block 29 290 1 :=
  after_row 290 28 (by decide) s29a290u0

theorem s29a291u9 : After 29 291 9 19 :=
  after_end 291 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a291u9)

theorem s29a291u0 : After 29 291 0 28 :=
  after_step 291 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a291u0) s29a291u9

theorem row29a291n1 : Block 29 291 1 :=
  after_row 291 28 (by decide) s29a291u0

theorem s29a292u9 : After 29 292 9 19 :=
  after_end 292 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a292u9)

theorem s29a292u0 : After 29 292 0 28 :=
  after_step 292 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a292u0) s29a292u9

theorem row29a292n1 : Block 29 292 1 :=
  after_row 292 28 (by decide) s29a292u0

theorem row29a291n2 : Block 29 291 2 :=
  @merge 29 291 1 1 row29a291n1 row29a292n1

theorem row29a290n3 : Block 29 290 3 :=
  @merge 29 290 1 2 row29a290n1 row29a291n2

theorem s29a293u9 : After 29 293 9 19 :=
  after_end 293 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a293u9)

theorem s29a293u0 : After 29 293 0 28 :=
  after_step 293 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a293u0) s29a293u9

theorem row29a293n1 : Block 29 293 1 :=
  after_row 293 28 (by decide) s29a293u0

theorem s29a294u9 : After 29 294 9 19 :=
  after_end 294 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a294u9)

theorem s29a294u0 : After 29 294 0 28 :=
  after_step 294 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a294u0) s29a294u9

theorem row29a294n1 : Block 29 294 1 :=
  after_row 294 28 (by decide) s29a294u0

theorem s29a295u9 : After 29 295 9 19 :=
  after_end 295 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a295u9)

theorem s29a295u0 : After 29 295 0 28 :=
  after_step 295 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a295u0) s29a295u9

theorem row29a295n1 : Block 29 295 1 :=
  after_row 295 28 (by decide) s29a295u0

theorem row29a294n2 : Block 29 294 2 :=
  @merge 29 294 1 1 row29a294n1 row29a295n1

theorem row29a293n3 : Block 29 293 3 :=
  @merge 29 293 1 2 row29a293n1 row29a294n2

theorem row29a290n6 : Block 29 290 6 :=
  @merge 29 290 3 3 row29a290n3 row29a293n3

theorem row29a285n11 : Block 29 285 11 :=
  @merge 29 285 5 6 row29a285n5 row29a290n6

theorem s29a296u9 : After 29 296 9 19 :=
  after_end 296 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a296u9)

theorem s29a296u0 : After 29 296 0 28 :=
  after_step 296 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a296u0) s29a296u9

theorem row29a296n1 : Block 29 296 1 :=
  after_row 296 28 (by decide) s29a296u0

theorem s29a297u9 : After 29 297 9 19 :=
  after_end 297 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a297u9)

theorem s29a297u0 : After 29 297 0 28 :=
  after_step 297 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a297u0) s29a297u9

theorem row29a297n1 : Block 29 297 1 :=
  after_row 297 28 (by decide) s29a297u0

theorem row29a296n2 : Block 29 296 2 :=
  @merge 29 296 1 1 row29a296n1 row29a297n1

theorem s29a298u9 : After 29 298 9 19 :=
  after_end 298 9 19 (by decide) (by decide) (Light.liftFew Light.cs29a298u9)

theorem s29a298u0 : After 29 298 0 28 :=
  after_step 298 0 19 8 (by decide) (by decide) (Light.liftEarly Light.cs29a298u0) s29a298u9

theorem row29a298n1 : Block 29 298 1 :=
  after_row 298 28 (by decide) s29a298u0

theorem s29a299u8 : After 29 299 8 20 :=
  after_end 299 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a299u8)

theorem s29a299u0 : After 29 299 0 28 :=
  after_step 299 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a299u0) s29a299u8

theorem row29a299n1 : Block 29 299 1 :=
  after_row 299 28 (by decide) s29a299u0

theorem s29a300u8 : After 29 300 8 20 :=
  after_end 300 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a300u8)

theorem s29a300u0 : After 29 300 0 28 :=
  after_step 300 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a300u0) s29a300u8

theorem row29a300n1 : Block 29 300 1 :=
  after_row 300 28 (by decide) s29a300u0

theorem row29a299n2 : Block 29 299 2 :=
  @merge 29 299 1 1 row29a299n1 row29a300n1

theorem row29a298n3 : Block 29 298 3 :=
  @merge 29 298 1 2 row29a298n1 row29a299n2

theorem row29a296n5 : Block 29 296 5 :=
  @merge 29 296 2 3 row29a296n2 row29a298n3

theorem s29a301u8 : After 29 301 8 20 :=
  after_end 301 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a301u8)

theorem s29a301u0 : After 29 301 0 28 :=
  after_step 301 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a301u0) s29a301u8

theorem row29a301n1 : Block 29 301 1 :=
  after_row 301 28 (by decide) s29a301u0

theorem s29a302u8 : After 29 302 8 20 :=
  after_end 302 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a302u8)

theorem s29a302u0 : After 29 302 0 28 :=
  after_step 302 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a302u0) s29a302u8

theorem row29a302n1 : Block 29 302 1 :=
  after_row 302 28 (by decide) s29a302u0

theorem s29a303u8 : After 29 303 8 20 :=
  after_end 303 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a303u8)

theorem s29a303u0 : After 29 303 0 28 :=
  after_step 303 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a303u0) s29a303u8

theorem row29a303n1 : Block 29 303 1 :=
  after_row 303 28 (by decide) s29a303u0

theorem row29a302n2 : Block 29 302 2 :=
  @merge 29 302 1 1 row29a302n1 row29a303n1

theorem row29a301n3 : Block 29 301 3 :=
  @merge 29 301 1 2 row29a301n1 row29a302n2

theorem s29a304u8 : After 29 304 8 20 :=
  after_end 304 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a304u8)

theorem s29a304u0 : After 29 304 0 28 :=
  after_step 304 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a304u0) s29a304u8

theorem row29a304n1 : Block 29 304 1 :=
  after_row 304 28 (by decide) s29a304u0

theorem s29a305u8 : After 29 305 8 20 :=
  after_end 305 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a305u8)

theorem s29a305u0 : After 29 305 0 28 :=
  after_step 305 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a305u0) s29a305u8

theorem row29a305n1 : Block 29 305 1 :=
  after_row 305 28 (by decide) s29a305u0

theorem s29a306u8 : After 29 306 8 20 :=
  after_end 306 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a306u8)

theorem s29a306u0 : After 29 306 0 28 :=
  after_step 306 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a306u0) s29a306u8

theorem row29a306n1 : Block 29 306 1 :=
  after_row 306 28 (by decide) s29a306u0

theorem row29a305n2 : Block 29 305 2 :=
  @merge 29 305 1 1 row29a305n1 row29a306n1

theorem row29a304n3 : Block 29 304 3 :=
  @merge 29 304 1 2 row29a304n1 row29a305n2

theorem row29a301n6 : Block 29 301 6 :=
  @merge 29 301 3 3 row29a301n3 row29a304n3

theorem row29a296n11 : Block 29 296 11 :=
  @merge 29 296 5 6 row29a296n5 row29a301n6

theorem row29a285n22 : Block 29 285 22 :=
  @merge 29 285 11 11 row29a285n11 row29a296n11

theorem s29a307u8 : After 29 307 8 20 :=
  after_end 307 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a307u8)

theorem s29a307u0 : After 29 307 0 28 :=
  after_step 307 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a307u0) s29a307u8

theorem row29a307n1 : Block 29 307 1 :=
  after_row 307 28 (by decide) s29a307u0

theorem s29a308u8 : After 29 308 8 20 :=
  after_end 308 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a308u8)

theorem s29a308u0 : After 29 308 0 28 :=
  after_step 308 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a308u0) s29a308u8

theorem row29a308n1 : Block 29 308 1 :=
  after_row 308 28 (by decide) s29a308u0

theorem row29a307n2 : Block 29 307 2 :=
  @merge 29 307 1 1 row29a307n1 row29a308n1

theorem s29a309u8 : After 29 309 8 20 :=
  after_end 309 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a309u8)

theorem s29a309u0 : After 29 309 0 28 :=
  after_step 309 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a309u0) s29a309u8

theorem row29a309n1 : Block 29 309 1 :=
  after_row 309 28 (by decide) s29a309u0

theorem s29a310u8 : After 29 310 8 20 :=
  after_end 310 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a310u8)

theorem s29a310u0 : After 29 310 0 28 :=
  after_step 310 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a310u0) s29a310u8

theorem row29a310n1 : Block 29 310 1 :=
  after_row 310 28 (by decide) s29a310u0

theorem s29a311u8 : After 29 311 8 20 :=
  after_end 311 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a311u8)

theorem s29a311u0 : After 29 311 0 28 :=
  after_step 311 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a311u0) s29a311u8

theorem row29a311n1 : Block 29 311 1 :=
  after_row 311 28 (by decide) s29a311u0

theorem row29a310n2 : Block 29 310 2 :=
  @merge 29 310 1 1 row29a310n1 row29a311n1

theorem row29a309n3 : Block 29 309 3 :=
  @merge 29 309 1 2 row29a309n1 row29a310n2

theorem row29a307n5 : Block 29 307 5 :=
  @merge 29 307 2 3 row29a307n2 row29a309n3

theorem s29a312u8 : After 29 312 8 20 :=
  after_end 312 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a312u8)

theorem s29a312u0 : After 29 312 0 28 :=
  after_step 312 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a312u0) s29a312u8

theorem row29a312n1 : Block 29 312 1 :=
  after_row 312 28 (by decide) s29a312u0

theorem s29a313u8 : After 29 313 8 20 :=
  after_end 313 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a313u8)

theorem s29a313u0 : After 29 313 0 28 :=
  after_step 313 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a313u0) s29a313u8

theorem row29a313n1 : Block 29 313 1 :=
  after_row 313 28 (by decide) s29a313u0

theorem s29a314u8 : After 29 314 8 20 :=
  after_end 314 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a314u8)

theorem s29a314u0 : After 29 314 0 28 :=
  after_step 314 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a314u0) s29a314u8

theorem row29a314n1 : Block 29 314 1 :=
  after_row 314 28 (by decide) s29a314u0

theorem row29a313n2 : Block 29 313 2 :=
  @merge 29 313 1 1 row29a313n1 row29a314n1

theorem row29a312n3 : Block 29 312 3 :=
  @merge 29 312 1 2 row29a312n1 row29a313n2

theorem s29a315u8 : After 29 315 8 20 :=
  after_end 315 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a315u8)

theorem s29a315u0 : After 29 315 0 28 :=
  after_step 315 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a315u0) s29a315u8

theorem row29a315n1 : Block 29 315 1 :=
  after_row 315 28 (by decide) s29a315u0

theorem s29a316u8 : After 29 316 8 20 :=
  after_end 316 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a316u8)

theorem s29a316u0 : After 29 316 0 28 :=
  after_step 316 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a316u0) s29a316u8

theorem row29a316n1 : Block 29 316 1 :=
  after_row 316 28 (by decide) s29a316u0

theorem s29a317u8 : After 29 317 8 20 :=
  after_end 317 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a317u8)

theorem s29a317u0 : After 29 317 0 28 :=
  after_step 317 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a317u0) s29a317u8

theorem row29a317n1 : Block 29 317 1 :=
  after_row 317 28 (by decide) s29a317u0

theorem row29a316n2 : Block 29 316 2 :=
  @merge 29 316 1 1 row29a316n1 row29a317n1

theorem row29a315n3 : Block 29 315 3 :=
  @merge 29 315 1 2 row29a315n1 row29a316n2

theorem row29a312n6 : Block 29 312 6 :=
  @merge 29 312 3 3 row29a312n3 row29a315n3

theorem row29a307n11 : Block 29 307 11 :=
  @merge 29 307 5 6 row29a307n5 row29a312n6

theorem s29a318u8 : After 29 318 8 20 :=
  after_end 318 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a318u8)

theorem s29a318u0 : After 29 318 0 28 :=
  after_step 318 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a318u0) s29a318u8

theorem row29a318n1 : Block 29 318 1 :=
  after_row 318 28 (by decide) s29a318u0

theorem s29a319u8 : After 29 319 8 20 :=
  after_end 319 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a319u8)

theorem s29a319u0 : After 29 319 0 28 :=
  after_step 319 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a319u0) s29a319u8

theorem row29a319n1 : Block 29 319 1 :=
  after_row 319 28 (by decide) s29a319u0

theorem s29a320u8 : After 29 320 8 20 :=
  after_end 320 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a320u8)

theorem s29a320u0 : After 29 320 0 28 :=
  after_step 320 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a320u0) s29a320u8

theorem row29a320n1 : Block 29 320 1 :=
  after_row 320 28 (by decide) s29a320u0

theorem row29a319n2 : Block 29 319 2 :=
  @merge 29 319 1 1 row29a319n1 row29a320n1

theorem row29a318n3 : Block 29 318 3 :=
  @merge 29 318 1 2 row29a318n1 row29a319n2

theorem s29a321u8 : After 29 321 8 20 :=
  after_end 321 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a321u8)

theorem s29a321u0 : After 29 321 0 28 :=
  after_step 321 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a321u0) s29a321u8

theorem row29a321n1 : Block 29 321 1 :=
  after_row 321 28 (by decide) s29a321u0

theorem s29a322u8 : After 29 322 8 20 :=
  after_end 322 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a322u8)

theorem s29a322u0 : After 29 322 0 28 :=
  after_step 322 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a322u0) s29a322u8

theorem row29a322n1 : Block 29 322 1 :=
  after_row 322 28 (by decide) s29a322u0

theorem s29a323u8 : After 29 323 8 20 :=
  after_end 323 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a323u8)

theorem s29a323u0 : After 29 323 0 28 :=
  after_step 323 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a323u0) s29a323u8

theorem row29a323n1 : Block 29 323 1 :=
  after_row 323 28 (by decide) s29a323u0

theorem row29a322n2 : Block 29 322 2 :=
  @merge 29 322 1 1 row29a322n1 row29a323n1

theorem row29a321n3 : Block 29 321 3 :=
  @merge 29 321 1 2 row29a321n1 row29a322n2

theorem row29a318n6 : Block 29 318 6 :=
  @merge 29 318 3 3 row29a318n3 row29a321n3

theorem s29a324u8 : After 29 324 8 20 :=
  after_end 324 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a324u8)

theorem s29a324u0 : After 29 324 0 28 :=
  after_step 324 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a324u0) s29a324u8

theorem row29a324n1 : Block 29 324 1 :=
  after_row 324 28 (by decide) s29a324u0

theorem s29a325u8 : After 29 325 8 20 :=
  after_end 325 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a325u8)

theorem s29a325u0 : After 29 325 0 28 :=
  after_step 325 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a325u0) s29a325u8

theorem row29a325n1 : Block 29 325 1 :=
  after_row 325 28 (by decide) s29a325u0

theorem s29a326u8 : After 29 326 8 20 :=
  after_end 326 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a326u8)

theorem s29a326u0 : After 29 326 0 28 :=
  after_step 326 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a326u0) s29a326u8

theorem row29a326n1 : Block 29 326 1 :=
  after_row 326 28 (by decide) s29a326u0

theorem row29a325n2 : Block 29 325 2 :=
  @merge 29 325 1 1 row29a325n1 row29a326n1

theorem row29a324n3 : Block 29 324 3 :=
  @merge 29 324 1 2 row29a324n1 row29a325n2

theorem s29a327u8 : After 29 327 8 20 :=
  after_end 327 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a327u8)

theorem s29a327u0 : After 29 327 0 28 :=
  after_step 327 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a327u0) s29a327u8

theorem row29a327n1 : Block 29 327 1 :=
  after_row 327 28 (by decide) s29a327u0

theorem s29a328u8 : After 29 328 8 20 :=
  after_end 328 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a328u8)

theorem s29a328u0 : After 29 328 0 28 :=
  after_step 328 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a328u0) s29a328u8

theorem row29a328n1 : Block 29 328 1 :=
  after_row 328 28 (by decide) s29a328u0

theorem s29a329u8 : After 29 329 8 20 :=
  after_end 329 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a329u8)

theorem s29a329u0 : After 29 329 0 28 :=
  after_step 329 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a329u0) s29a329u8

theorem row29a329n1 : Block 29 329 1 :=
  after_row 329 28 (by decide) s29a329u0

theorem row29a328n2 : Block 29 328 2 :=
  @merge 29 328 1 1 row29a328n1 row29a329n1

theorem row29a327n3 : Block 29 327 3 :=
  @merge 29 327 1 2 row29a327n1 row29a328n2

theorem row29a324n6 : Block 29 324 6 :=
  @merge 29 324 3 3 row29a324n3 row29a327n3

theorem row29a318n12 : Block 29 318 12 :=
  @merge 29 318 6 6 row29a318n6 row29a324n6

theorem row29a307n23 : Block 29 307 23 :=
  @merge 29 307 11 12 row29a307n11 row29a318n12

theorem row29a285n45 : Block 29 285 45 :=
  @merge 29 285 22 23 row29a285n22 row29a307n23

theorem s29a330u8 : After 29 330 8 20 :=
  after_end 330 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a330u8)

theorem s29a330u0 : After 29 330 0 28 :=
  after_step 330 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a330u0) s29a330u8

theorem row29a330n1 : Block 29 330 1 :=
  after_row 330 28 (by decide) s29a330u0

theorem s29a331u8 : After 29 331 8 20 :=
  after_end 331 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a331u8)

theorem s29a331u0 : After 29 331 0 28 :=
  after_step 331 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a331u0) s29a331u8

theorem row29a331n1 : Block 29 331 1 :=
  after_row 331 28 (by decide) s29a331u0

theorem row29a330n2 : Block 29 330 2 :=
  @merge 29 330 1 1 row29a330n1 row29a331n1

theorem s29a332u8 : After 29 332 8 20 :=
  after_end 332 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a332u8)

theorem s29a332u0 : After 29 332 0 28 :=
  after_step 332 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a332u0) s29a332u8

theorem row29a332n1 : Block 29 332 1 :=
  after_row 332 28 (by decide) s29a332u0

theorem s29a333u8 : After 29 333 8 20 :=
  after_end 333 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a333u8)

theorem s29a333u0 : After 29 333 0 28 :=
  after_step 333 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a333u0) s29a333u8

theorem row29a333n1 : Block 29 333 1 :=
  after_row 333 28 (by decide) s29a333u0

theorem s29a334u8 : After 29 334 8 20 :=
  after_end 334 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a334u8)

theorem s29a334u0 : After 29 334 0 28 :=
  after_step 334 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a334u0) s29a334u8

theorem row29a334n1 : Block 29 334 1 :=
  after_row 334 28 (by decide) s29a334u0

theorem row29a333n2 : Block 29 333 2 :=
  @merge 29 333 1 1 row29a333n1 row29a334n1

theorem row29a332n3 : Block 29 332 3 :=
  @merge 29 332 1 2 row29a332n1 row29a333n2

theorem row29a330n5 : Block 29 330 5 :=
  @merge 29 330 2 3 row29a330n2 row29a332n3

theorem s29a335u8 : After 29 335 8 20 :=
  after_end 335 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a335u8)

theorem s29a335u0 : After 29 335 0 28 :=
  after_step 335 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a335u0) s29a335u8

theorem row29a335n1 : Block 29 335 1 :=
  after_row 335 28 (by decide) s29a335u0

theorem s29a336u8 : After 29 336 8 20 :=
  after_end 336 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a336u8)

theorem s29a336u0 : After 29 336 0 28 :=
  after_step 336 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a336u0) s29a336u8

theorem row29a336n1 : Block 29 336 1 :=
  after_row 336 28 (by decide) s29a336u0

theorem s29a337u8 : After 29 337 8 20 :=
  after_end 337 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a337u8)

theorem s29a337u0 : After 29 337 0 28 :=
  after_step 337 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a337u0) s29a337u8

theorem row29a337n1 : Block 29 337 1 :=
  after_row 337 28 (by decide) s29a337u0

theorem row29a336n2 : Block 29 336 2 :=
  @merge 29 336 1 1 row29a336n1 row29a337n1

theorem row29a335n3 : Block 29 335 3 :=
  @merge 29 335 1 2 row29a335n1 row29a336n2

theorem s29a338u8 : After 29 338 8 20 :=
  after_end 338 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a338u8)

theorem s29a338u0 : After 29 338 0 28 :=
  after_step 338 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a338u0) s29a338u8

theorem row29a338n1 : Block 29 338 1 :=
  after_row 338 28 (by decide) s29a338u0

theorem s29a339u8 : After 29 339 8 20 :=
  after_end 339 8 20 (by decide) (by decide) (Light.liftFew Light.cs29a339u8)

theorem s29a339u0 : After 29 339 0 28 :=
  after_step 339 0 20 7 (by decide) (by decide) (Light.liftEarly Light.cs29a339u0) s29a339u8

theorem row29a339n1 : Block 29 339 1 :=
  after_row 339 28 (by decide) s29a339u0

theorem s29a340u7 : After 29 340 7 21 :=
  after_end 340 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a340u7)

theorem s29a340u0 : After 29 340 0 28 :=
  after_step 340 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a340u0) s29a340u7

theorem row29a340n1 : Block 29 340 1 :=
  after_row 340 28 (by decide) s29a340u0

theorem row29a339n2 : Block 29 339 2 :=
  @merge 29 339 1 1 row29a339n1 row29a340n1

theorem row29a338n3 : Block 29 338 3 :=
  @merge 29 338 1 2 row29a338n1 row29a339n2

theorem row29a335n6 : Block 29 335 6 :=
  @merge 29 335 3 3 row29a335n3 row29a338n3

theorem row29a330n11 : Block 29 330 11 :=
  @merge 29 330 5 6 row29a330n5 row29a335n6

theorem s29a341u7 : After 29 341 7 21 :=
  after_end 341 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a341u7)

theorem s29a341u0 : After 29 341 0 28 :=
  after_step 341 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a341u0) s29a341u7

theorem row29a341n1 : Block 29 341 1 :=
  after_row 341 28 (by decide) s29a341u0

theorem s29a342u7 : After 29 342 7 21 :=
  after_end 342 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a342u7)

theorem s29a342u0 : After 29 342 0 28 :=
  after_step 342 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a342u0) s29a342u7

theorem row29a342n1 : Block 29 342 1 :=
  after_row 342 28 (by decide) s29a342u0

theorem row29a341n2 : Block 29 341 2 :=
  @merge 29 341 1 1 row29a341n1 row29a342n1

theorem s29a343u7 : After 29 343 7 21 :=
  after_end 343 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a343u7)

theorem s29a343u0 : After 29 343 0 28 :=
  after_step 343 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a343u0) s29a343u7

theorem row29a343n1 : Block 29 343 1 :=
  after_row 343 28 (by decide) s29a343u0

theorem s29a344u7 : After 29 344 7 21 :=
  after_end 344 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a344u7)

theorem s29a344u0 : After 29 344 0 28 :=
  after_step 344 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a344u0) s29a344u7

theorem row29a344n1 : Block 29 344 1 :=
  after_row 344 28 (by decide) s29a344u0

theorem s29a345u7 : After 29 345 7 21 :=
  after_end 345 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a345u7)

theorem s29a345u0 : After 29 345 0 28 :=
  after_step 345 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a345u0) s29a345u7

theorem row29a345n1 : Block 29 345 1 :=
  after_row 345 28 (by decide) s29a345u0

theorem row29a344n2 : Block 29 344 2 :=
  @merge 29 344 1 1 row29a344n1 row29a345n1

theorem row29a343n3 : Block 29 343 3 :=
  @merge 29 343 1 2 row29a343n1 row29a344n2

theorem row29a341n5 : Block 29 341 5 :=
  @merge 29 341 2 3 row29a341n2 row29a343n3

theorem s29a346u7 : After 29 346 7 21 :=
  after_end 346 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a346u7)

theorem s29a346u0 : After 29 346 0 28 :=
  after_step 346 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a346u0) s29a346u7

theorem row29a346n1 : Block 29 346 1 :=
  after_row 346 28 (by decide) s29a346u0

theorem s29a347u7 : After 29 347 7 21 :=
  after_end 347 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a347u7)

theorem s29a347u0 : After 29 347 0 28 :=
  after_step 347 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a347u0) s29a347u7

theorem row29a347n1 : Block 29 347 1 :=
  after_row 347 28 (by decide) s29a347u0

theorem s29a348u7 : After 29 348 7 21 :=
  after_end 348 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a348u7)

theorem s29a348u0 : After 29 348 0 28 :=
  after_step 348 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a348u0) s29a348u7

theorem row29a348n1 : Block 29 348 1 :=
  after_row 348 28 (by decide) s29a348u0

theorem row29a347n2 : Block 29 347 2 :=
  @merge 29 347 1 1 row29a347n1 row29a348n1

theorem row29a346n3 : Block 29 346 3 :=
  @merge 29 346 1 2 row29a346n1 row29a347n2

theorem s29a349u7 : After 29 349 7 21 :=
  after_end 349 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a349u7)

theorem s29a349u0 : After 29 349 0 28 :=
  after_step 349 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a349u0) s29a349u7

theorem row29a349n1 : Block 29 349 1 :=
  after_row 349 28 (by decide) s29a349u0

theorem s29a350u7 : After 29 350 7 21 :=
  after_end 350 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a350u7)

theorem s29a350u0 : After 29 350 0 28 :=
  after_step 350 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a350u0) s29a350u7

theorem row29a350n1 : Block 29 350 1 :=
  after_row 350 28 (by decide) s29a350u0

theorem s29a351u7 : After 29 351 7 21 :=
  after_end 351 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a351u7)

theorem s29a351u0 : After 29 351 0 28 :=
  after_step 351 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a351u0) s29a351u7

theorem row29a351n1 : Block 29 351 1 :=
  after_row 351 28 (by decide) s29a351u0

theorem row29a350n2 : Block 29 350 2 :=
  @merge 29 350 1 1 row29a350n1 row29a351n1

theorem row29a349n3 : Block 29 349 3 :=
  @merge 29 349 1 2 row29a349n1 row29a350n2

theorem row29a346n6 : Block 29 346 6 :=
  @merge 29 346 3 3 row29a346n3 row29a349n3

theorem row29a341n11 : Block 29 341 11 :=
  @merge 29 341 5 6 row29a341n5 row29a346n6

theorem row29a330n22 : Block 29 330 22 :=
  @merge 29 330 11 11 row29a330n11 row29a341n11

theorem s29a352u7 : After 29 352 7 21 :=
  after_end 352 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a352u7)

theorem s29a352u0 : After 29 352 0 28 :=
  after_step 352 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a352u0) s29a352u7

theorem row29a352n1 : Block 29 352 1 :=
  after_row 352 28 (by decide) s29a352u0

theorem s29a353u7 : After 29 353 7 21 :=
  after_end 353 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a353u7)

theorem s29a353u0 : After 29 353 0 28 :=
  after_step 353 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a353u0) s29a353u7

theorem row29a353n1 : Block 29 353 1 :=
  after_row 353 28 (by decide) s29a353u0

theorem row29a352n2 : Block 29 352 2 :=
  @merge 29 352 1 1 row29a352n1 row29a353n1

theorem s29a354u7 : After 29 354 7 21 :=
  after_end 354 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a354u7)

theorem s29a354u0 : After 29 354 0 28 :=
  after_step 354 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a354u0) s29a354u7

theorem row29a354n1 : Block 29 354 1 :=
  after_row 354 28 (by decide) s29a354u0

theorem s29a355u7 : After 29 355 7 21 :=
  after_end 355 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a355u7)

theorem s29a355u0 : After 29 355 0 28 :=
  after_step 355 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a355u0) s29a355u7

theorem row29a355n1 : Block 29 355 1 :=
  after_row 355 28 (by decide) s29a355u0

theorem s29a356u7 : After 29 356 7 21 :=
  after_end 356 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a356u7)

theorem s29a356u0 : After 29 356 0 28 :=
  after_step 356 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a356u0) s29a356u7

theorem row29a356n1 : Block 29 356 1 :=
  after_row 356 28 (by decide) s29a356u0

theorem row29a355n2 : Block 29 355 2 :=
  @merge 29 355 1 1 row29a355n1 row29a356n1

theorem row29a354n3 : Block 29 354 3 :=
  @merge 29 354 1 2 row29a354n1 row29a355n2

theorem row29a352n5 : Block 29 352 5 :=
  @merge 29 352 2 3 row29a352n2 row29a354n3

theorem s29a357u7 : After 29 357 7 21 :=
  after_end 357 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a357u7)

theorem s29a357u0 : After 29 357 0 28 :=
  after_step 357 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a357u0) s29a357u7

theorem row29a357n1 : Block 29 357 1 :=
  after_row 357 28 (by decide) s29a357u0

theorem s29a358u7 : After 29 358 7 21 :=
  after_end 358 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a358u7)

theorem s29a358u0 : After 29 358 0 28 :=
  after_step 358 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a358u0) s29a358u7

theorem row29a358n1 : Block 29 358 1 :=
  after_row 358 28 (by decide) s29a358u0

theorem s29a359u7 : After 29 359 7 21 :=
  after_end 359 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a359u7)

theorem s29a359u0 : After 29 359 0 28 :=
  after_step 359 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a359u0) s29a359u7

theorem row29a359n1 : Block 29 359 1 :=
  after_row 359 28 (by decide) s29a359u0

theorem row29a358n2 : Block 29 358 2 :=
  @merge 29 358 1 1 row29a358n1 row29a359n1

theorem row29a357n3 : Block 29 357 3 :=
  @merge 29 357 1 2 row29a357n1 row29a358n2

theorem s29a360u7 : After 29 360 7 21 :=
  after_end 360 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a360u7)

theorem s29a360u0 : After 29 360 0 28 :=
  after_step 360 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a360u0) s29a360u7

theorem row29a360n1 : Block 29 360 1 :=
  after_row 360 28 (by decide) s29a360u0

theorem s29a361u7 : After 29 361 7 21 :=
  after_end 361 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a361u7)

theorem s29a361u0 : After 29 361 0 28 :=
  after_step 361 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a361u0) s29a361u7

theorem row29a361n1 : Block 29 361 1 :=
  after_row 361 28 (by decide) s29a361u0

theorem s29a362u7 : After 29 362 7 21 :=
  after_end 362 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a362u7)

theorem s29a362u0 : After 29 362 0 28 :=
  after_step 362 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a362u0) s29a362u7

theorem row29a362n1 : Block 29 362 1 :=
  after_row 362 28 (by decide) s29a362u0

theorem row29a361n2 : Block 29 361 2 :=
  @merge 29 361 1 1 row29a361n1 row29a362n1

theorem row29a360n3 : Block 29 360 3 :=
  @merge 29 360 1 2 row29a360n1 row29a361n2

theorem row29a357n6 : Block 29 357 6 :=
  @merge 29 357 3 3 row29a357n3 row29a360n3

theorem row29a352n11 : Block 29 352 11 :=
  @merge 29 352 5 6 row29a352n5 row29a357n6

theorem s29a363u7 : After 29 363 7 21 :=
  after_end 363 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a363u7)

theorem s29a363u0 : After 29 363 0 28 :=
  after_step 363 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a363u0) s29a363u7

theorem row29a363n1 : Block 29 363 1 :=
  after_row 363 28 (by decide) s29a363u0

theorem s29a364u7 : After 29 364 7 21 :=
  after_end 364 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a364u7)

theorem s29a364u0 : After 29 364 0 28 :=
  after_step 364 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a364u0) s29a364u7

theorem row29a364n1 : Block 29 364 1 :=
  after_row 364 28 (by decide) s29a364u0

theorem s29a365u7 : After 29 365 7 21 :=
  after_end 365 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a365u7)

theorem s29a365u0 : After 29 365 0 28 :=
  after_step 365 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a365u0) s29a365u7

theorem row29a365n1 : Block 29 365 1 :=
  after_row 365 28 (by decide) s29a365u0

theorem row29a364n2 : Block 29 364 2 :=
  @merge 29 364 1 1 row29a364n1 row29a365n1

theorem row29a363n3 : Block 29 363 3 :=
  @merge 29 363 1 2 row29a363n1 row29a364n2

theorem s29a366u7 : After 29 366 7 21 :=
  after_end 366 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a366u7)

theorem s29a366u0 : After 29 366 0 28 :=
  after_step 366 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a366u0) s29a366u7

theorem row29a366n1 : Block 29 366 1 :=
  after_row 366 28 (by decide) s29a366u0

theorem s29a367u7 : After 29 367 7 21 :=
  after_end 367 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a367u7)

theorem s29a367u0 : After 29 367 0 28 :=
  after_step 367 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a367u0) s29a367u7

theorem row29a367n1 : Block 29 367 1 :=
  after_row 367 28 (by decide) s29a367u0

theorem s29a368u7 : After 29 368 7 21 :=
  after_end 368 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a368u7)

theorem s29a368u0 : After 29 368 0 28 :=
  after_step 368 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a368u0) s29a368u7

theorem row29a368n1 : Block 29 368 1 :=
  after_row 368 28 (by decide) s29a368u0

theorem row29a367n2 : Block 29 367 2 :=
  @merge 29 367 1 1 row29a367n1 row29a368n1

theorem row29a366n3 : Block 29 366 3 :=
  @merge 29 366 1 2 row29a366n1 row29a367n2

theorem row29a363n6 : Block 29 363 6 :=
  @merge 29 363 3 3 row29a363n3 row29a366n3

theorem s29a369u7 : After 29 369 7 21 :=
  after_end 369 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a369u7)

theorem s29a369u0 : After 29 369 0 28 :=
  after_step 369 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a369u0) s29a369u7

theorem row29a369n1 : Block 29 369 1 :=
  after_row 369 28 (by decide) s29a369u0

theorem s29a370u7 : After 29 370 7 21 :=
  after_end 370 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a370u7)

theorem s29a370u0 : After 29 370 0 28 :=
  after_step 370 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a370u0) s29a370u7

theorem row29a370n1 : Block 29 370 1 :=
  after_row 370 28 (by decide) s29a370u0

theorem s29a371u7 : After 29 371 7 21 :=
  after_end 371 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a371u7)

theorem s29a371u0 : After 29 371 0 28 :=
  after_step 371 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a371u0) s29a371u7

theorem row29a371n1 : Block 29 371 1 :=
  after_row 371 28 (by decide) s29a371u0

theorem row29a370n2 : Block 29 370 2 :=
  @merge 29 370 1 1 row29a370n1 row29a371n1

theorem row29a369n3 : Block 29 369 3 :=
  @merge 29 369 1 2 row29a369n1 row29a370n2

theorem s29a372u7 : After 29 372 7 21 :=
  after_end 372 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a372u7)

theorem s29a372u0 : After 29 372 0 28 :=
  after_step 372 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a372u0) s29a372u7

theorem row29a372n1 : Block 29 372 1 :=
  after_row 372 28 (by decide) s29a372u0

theorem s29a373u7 : After 29 373 7 21 :=
  after_end 373 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a373u7)

theorem s29a373u0 : After 29 373 0 28 :=
  after_step 373 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a373u0) s29a373u7

theorem row29a373n1 : Block 29 373 1 :=
  after_row 373 28 (by decide) s29a373u0

theorem s29a374u7 : After 29 374 7 21 :=
  after_end 374 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a374u7)

theorem s29a374u0 : After 29 374 0 28 :=
  after_step 374 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a374u0) s29a374u7

theorem row29a374n1 : Block 29 374 1 :=
  after_row 374 28 (by decide) s29a374u0

theorem row29a373n2 : Block 29 373 2 :=
  @merge 29 373 1 1 row29a373n1 row29a374n1

theorem row29a372n3 : Block 29 372 3 :=
  @merge 29 372 1 2 row29a372n1 row29a373n2

theorem row29a369n6 : Block 29 369 6 :=
  @merge 29 369 3 3 row29a369n3 row29a372n3

theorem row29a363n12 : Block 29 363 12 :=
  @merge 29 363 6 6 row29a363n6 row29a369n6

theorem row29a352n23 : Block 29 352 23 :=
  @merge 29 352 11 12 row29a352n11 row29a363n12

theorem row29a330n45 : Block 29 330 45 :=
  @merge 29 330 22 23 row29a330n22 row29a352n23

theorem s29a375u7 : After 29 375 7 21 :=
  after_end 375 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a375u7)

theorem s29a375u0 : After 29 375 0 28 :=
  after_step 375 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a375u0) s29a375u7

theorem row29a375n1 : Block 29 375 1 :=
  after_row 375 28 (by decide) s29a375u0

theorem s29a376u7 : After 29 376 7 21 :=
  after_end 376 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a376u7)

theorem s29a376u0 : After 29 376 0 28 :=
  after_step 376 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a376u0) s29a376u7

theorem row29a376n1 : Block 29 376 1 :=
  after_row 376 28 (by decide) s29a376u0

theorem row29a375n2 : Block 29 375 2 :=
  @merge 29 375 1 1 row29a375n1 row29a376n1

theorem s29a377u7 : After 29 377 7 21 :=
  after_end 377 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a377u7)

theorem s29a377u0 : After 29 377 0 28 :=
  after_step 377 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a377u0) s29a377u7

theorem row29a377n1 : Block 29 377 1 :=
  after_row 377 28 (by decide) s29a377u0

theorem s29a378u7 : After 29 378 7 21 :=
  after_end 378 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a378u7)

theorem s29a378u0 : After 29 378 0 28 :=
  after_step 378 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a378u0) s29a378u7

theorem row29a378n1 : Block 29 378 1 :=
  after_row 378 28 (by decide) s29a378u0

theorem row29a377n2 : Block 29 377 2 :=
  @merge 29 377 1 1 row29a377n1 row29a378n1

theorem row29a375n4 : Block 29 375 4 :=
  @merge 29 375 2 2 row29a375n2 row29a377n2

theorem s29a379u7 : After 29 379 7 21 :=
  after_end 379 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a379u7)

theorem s29a379u0 : After 29 379 0 28 :=
  after_step 379 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a379u0) s29a379u7

theorem row29a379n1 : Block 29 379 1 :=
  after_row 379 28 (by decide) s29a379u0

theorem s29a380u7 : After 29 380 7 21 :=
  after_end 380 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a380u7)

theorem s29a380u0 : After 29 380 0 28 :=
  after_step 380 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a380u0) s29a380u7

theorem row29a380n1 : Block 29 380 1 :=
  after_row 380 28 (by decide) s29a380u0

theorem row29a379n2 : Block 29 379 2 :=
  @merge 29 379 1 1 row29a379n1 row29a380n1

theorem s29a381u7 : After 29 381 7 21 :=
  after_end 381 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a381u7)

theorem s29a381u0 : After 29 381 0 28 :=
  after_step 381 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a381u0) s29a381u7

theorem row29a381n1 : Block 29 381 1 :=
  after_row 381 28 (by decide) s29a381u0

theorem s29a382u7 : After 29 382 7 21 :=
  after_end 382 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a382u7)

theorem s29a382u0 : After 29 382 0 28 :=
  after_step 382 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a382u0) s29a382u7

theorem row29a382n1 : Block 29 382 1 :=
  after_row 382 28 (by decide) s29a382u0

theorem row29a381n2 : Block 29 381 2 :=
  @merge 29 381 1 1 row29a381n1 row29a382n1

theorem row29a379n4 : Block 29 379 4 :=
  @merge 29 379 2 2 row29a379n2 row29a381n2

theorem row29a375n8 : Block 29 375 8 :=
  @merge 29 375 4 4 row29a375n4 row29a379n4

theorem s29a383u7 : After 29 383 7 21 :=
  after_end 383 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a383u7)

theorem s29a383u0 : After 29 383 0 28 :=
  after_step 383 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a383u0) s29a383u7

theorem row29a383n1 : Block 29 383 1 :=
  after_row 383 28 (by decide) s29a383u0

theorem s29a384u7 : After 29 384 7 21 :=
  after_end 384 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a384u7)

theorem s29a384u0 : After 29 384 0 28 :=
  after_step 384 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a384u0) s29a384u7

theorem row29a384n1 : Block 29 384 1 :=
  after_row 384 28 (by decide) s29a384u0

theorem row29a383n2 : Block 29 383 2 :=
  @merge 29 383 1 1 row29a383n1 row29a384n1

theorem s29a385u7 : After 29 385 7 21 :=
  after_end 385 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a385u7)

theorem s29a385u0 : After 29 385 0 28 :=
  after_step 385 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a385u0) s29a385u7

theorem row29a385n1 : Block 29 385 1 :=
  after_row 385 28 (by decide) s29a385u0

theorem s29a386u7 : After 29 386 7 21 :=
  after_end 386 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a386u7)

theorem s29a386u0 : After 29 386 0 28 :=
  after_step 386 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a386u0) s29a386u7

theorem row29a386n1 : Block 29 386 1 :=
  after_row 386 28 (by decide) s29a386u0

theorem row29a385n2 : Block 29 385 2 :=
  @merge 29 385 1 1 row29a385n1 row29a386n1

theorem row29a383n4 : Block 29 383 4 :=
  @merge 29 383 2 2 row29a383n2 row29a385n2

theorem s29a387u7 : After 29 387 7 21 :=
  after_end 387 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a387u7)

theorem s29a387u0 : After 29 387 0 28 :=
  after_step 387 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a387u0) s29a387u7

theorem row29a387n1 : Block 29 387 1 :=
  after_row 387 28 (by decide) s29a387u0

theorem s29a388u7 : After 29 388 7 21 :=
  after_end 388 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a388u7)

theorem s29a388u0 : After 29 388 0 28 :=
  after_step 388 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a388u0) s29a388u7

theorem row29a388n1 : Block 29 388 1 :=
  after_row 388 28 (by decide) s29a388u0

theorem row29a387n2 : Block 29 387 2 :=
  @merge 29 387 1 1 row29a387n1 row29a388n1

theorem s29a389u7 : After 29 389 7 21 :=
  after_end 389 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a389u7)

theorem s29a389u0 : After 29 389 0 28 :=
  after_step 389 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a389u0) s29a389u7

theorem row29a389n1 : Block 29 389 1 :=
  after_row 389 28 (by decide) s29a389u0

theorem s29a390u7 : After 29 390 7 21 :=
  after_end 390 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a390u7)

theorem s29a390u0 : After 29 390 0 28 :=
  after_step 390 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a390u0) s29a390u7

theorem row29a390n1 : Block 29 390 1 :=
  after_row 390 28 (by decide) s29a390u0

theorem row29a389n2 : Block 29 389 2 :=
  @merge 29 389 1 1 row29a389n1 row29a390n1

theorem row29a387n4 : Block 29 387 4 :=
  @merge 29 387 2 2 row29a387n2 row29a389n2

theorem row29a383n8 : Block 29 383 8 :=
  @merge 29 383 4 4 row29a383n4 row29a387n4

theorem row29a375n16 : Block 29 375 16 :=
  @merge 29 375 8 8 row29a375n8 row29a383n8

theorem s29a391u7 : After 29 391 7 21 :=
  after_end 391 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a391u7)

theorem s29a391u0 : After 29 391 0 28 :=
  after_step 391 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a391u0) s29a391u7

theorem row29a391n1 : Block 29 391 1 :=
  after_row 391 28 (by decide) s29a391u0

theorem s29a392u7 : After 29 392 7 21 :=
  after_end 392 7 21 (by decide) (by decide) (Light.liftFew Light.cs29a392u7)

theorem s29a392u0 : After 29 392 0 28 :=
  after_step 392 0 21 6 (by decide) (by decide) (Light.liftEarly Light.cs29a392u0) s29a392u7

theorem row29a392n1 : Block 29 392 1 :=
  after_row 392 28 (by decide) s29a392u0

theorem row29a391n2 : Block 29 391 2 :=
  @merge 29 391 1 1 row29a391n1 row29a392n1

theorem s29a393u6 : After 29 393 6 22 :=
  after_end 393 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a393u6)

theorem s29a393u0 : After 29 393 0 28 :=
  after_step 393 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a393u0) s29a393u6

theorem row29a393n1 : Block 29 393 1 :=
  after_row 393 28 (by decide) s29a393u0

theorem s29a394u6 : After 29 394 6 22 :=
  after_end 394 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a394u6)

theorem s29a394u0 : After 29 394 0 28 :=
  after_step 394 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a394u0) s29a394u6

theorem row29a394n1 : Block 29 394 1 :=
  after_row 394 28 (by decide) s29a394u0

theorem row29a393n2 : Block 29 393 2 :=
  @merge 29 393 1 1 row29a393n1 row29a394n1

theorem row29a391n4 : Block 29 391 4 :=
  @merge 29 391 2 2 row29a391n2 row29a393n2

theorem s29a395u6 : After 29 395 6 22 :=
  after_end 395 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a395u6)

theorem s29a395u0 : After 29 395 0 28 :=
  after_step 395 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a395u0) s29a395u6

theorem row29a395n1 : Block 29 395 1 :=
  after_row 395 28 (by decide) s29a395u0

theorem s29a396u6 : After 29 396 6 22 :=
  after_end 396 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a396u6)

theorem s29a396u0 : After 29 396 0 28 :=
  after_step 396 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a396u0) s29a396u6

theorem row29a396n1 : Block 29 396 1 :=
  after_row 396 28 (by decide) s29a396u0

theorem row29a395n2 : Block 29 395 2 :=
  @merge 29 395 1 1 row29a395n1 row29a396n1

theorem s29a397u6 : After 29 397 6 22 :=
  after_end 397 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a397u6)

theorem s29a397u0 : After 29 397 0 28 :=
  after_step 397 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a397u0) s29a397u6

theorem row29a397n1 : Block 29 397 1 :=
  after_row 397 28 (by decide) s29a397u0

theorem s29a398u6 : After 29 398 6 22 :=
  after_end 398 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a398u6)

theorem s29a398u0 : After 29 398 0 28 :=
  after_step 398 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a398u0) s29a398u6

theorem row29a398n1 : Block 29 398 1 :=
  after_row 398 28 (by decide) s29a398u0

theorem row29a397n2 : Block 29 397 2 :=
  @merge 29 397 1 1 row29a397n1 row29a398n1

theorem row29a395n4 : Block 29 395 4 :=
  @merge 29 395 2 2 row29a395n2 row29a397n2

theorem row29a391n8 : Block 29 391 8 :=
  @merge 29 391 4 4 row29a391n4 row29a395n4

theorem s29a399u6 : After 29 399 6 22 :=
  after_end 399 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a399u6)

theorem s29a399u0 : After 29 399 0 28 :=
  after_step 399 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a399u0) s29a399u6

theorem row29a399n1 : Block 29 399 1 :=
  after_row 399 28 (by decide) s29a399u0

theorem s29a400u6 : After 29 400 6 22 :=
  after_end 400 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a400u6)

theorem s29a400u0 : After 29 400 0 28 :=
  after_step 400 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a400u0) s29a400u6

theorem row29a400n1 : Block 29 400 1 :=
  after_row 400 28 (by decide) s29a400u0

theorem row29a399n2 : Block 29 399 2 :=
  @merge 29 399 1 1 row29a399n1 row29a400n1

theorem s29a401u6 : After 29 401 6 22 :=
  after_end 401 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a401u6)

theorem s29a401u0 : After 29 401 0 28 :=
  after_step 401 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a401u0) s29a401u6

theorem row29a401n1 : Block 29 401 1 :=
  after_row 401 28 (by decide) s29a401u0

theorem s29a402u6 : After 29 402 6 22 :=
  after_end 402 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a402u6)

theorem s29a402u0 : After 29 402 0 28 :=
  after_step 402 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a402u0) s29a402u6

theorem row29a402n1 : Block 29 402 1 :=
  after_row 402 28 (by decide) s29a402u0

theorem row29a401n2 : Block 29 401 2 :=
  @merge 29 401 1 1 row29a401n1 row29a402n1

theorem row29a399n4 : Block 29 399 4 :=
  @merge 29 399 2 2 row29a399n2 row29a401n2

theorem s29a403u6 : After 29 403 6 22 :=
  after_end 403 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a403u6)

theorem s29a403u0 : After 29 403 0 28 :=
  after_step 403 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a403u0) s29a403u6

theorem row29a403n1 : Block 29 403 1 :=
  after_row 403 28 (by decide) s29a403u0

theorem s29a404u6 : After 29 404 6 22 :=
  after_end 404 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a404u6)

theorem s29a404u0 : After 29 404 0 28 :=
  after_step 404 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a404u0) s29a404u6

theorem row29a404n1 : Block 29 404 1 :=
  after_row 404 28 (by decide) s29a404u0

theorem row29a403n2 : Block 29 403 2 :=
  @merge 29 403 1 1 row29a403n1 row29a404n1

theorem s29a405u6 : After 29 405 6 22 :=
  after_end 405 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a405u6)

theorem s29a405u0 : After 29 405 0 28 :=
  after_step 405 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a405u0) s29a405u6

theorem row29a405n1 : Block 29 405 1 :=
  after_row 405 28 (by decide) s29a405u0

theorem s29a406u6 : After 29 406 6 22 :=
  after_end 406 6 22 (by decide) (by decide) (Light.liftFew Light.cs29a406u6)

theorem s29a406u0 : After 29 406 0 28 :=
  after_step 406 0 22 5 (by decide) (by decide) (Light.liftEarly Light.cs29a406u0) s29a406u6

theorem row29a406n1 : Block 29 406 1 :=
  after_row 406 28 (by decide) s29a406u0

theorem row29a405n2 : Block 29 405 2 :=
  @merge 29 405 1 1 row29a405n1 row29a406n1

theorem row29a403n4 : Block 29 403 4 :=
  @merge 29 403 2 2 row29a403n2 row29a405n2

theorem row29a399n8 : Block 29 399 8 :=
  @merge 29 399 4 4 row29a399n4 row29a403n4

theorem row29a391n16 : Block 29 391 16 :=
  @merge 29 391 8 8 row29a391n8 row29a399n8

theorem row29a375n32 : Block 29 375 32 :=
  @merge 29 375 16 16 row29a375n16 row29a391n16

theorem row29a60n90 : Block 29 60 90 :=
  @merge 29 60 45 45 row29a60n45 row29a105n45

theorem row29a150n90 : Block 29 150 90 :=
  @merge 29 150 45 45 row29a150n45 row29a195n45

theorem row29a60n180 : Block 29 60 180 :=
  @merge 29 60 90 90 row29a60n90 row29a150n90

theorem row29a240n90 : Block 29 240 90 :=
  @merge 29 240 45 45 row29a240n45 row29a285n45

theorem row29a330n77 : Block 29 330 77 :=
  @merge 29 330 45 32 row29a330n45 row29a375n32

theorem row29a240n167 : Block 29 240 167 :=
  @merge 29 240 90 77 row29a240n90 row29a330n77

theorem row29a60n347 : Block 29 60 347 :=
  @merge 29 60 180 167 row29a60n180 row29a240n167

end PathPeriods.SearchBatch
