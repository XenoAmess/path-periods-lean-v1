module

public import PathPeriods.LightProof
public import PathPeriods.DataM31A64N35
public import PathPeriods.DataM31A99N35
public import PathPeriods.DataM31A134N35
public import PathPeriods.DataM31A169N35
public import PathPeriods.DataM31A204N35
public import PathPeriods.DataM31A239N35
public import PathPeriods.DataM31A274N35
public import PathPeriods.DataM31A309N35
public import PathPeriods.DataM31A344N35
public import PathPeriods.DataM31A379N35
public import PathPeriods.DataM31A414N21

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s31a64u0 : After 31 64 0 30 :=
  after_end 64 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a64u0)

theorem row31a64n1 : Block 31 64 1 :=
  after_row 64 30 (by decide) s31a64u0

theorem s31a65u0 : After 31 65 0 30 :=
  after_end 65 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a65u0)

theorem row31a65n1 : Block 31 65 1 :=
  after_row 65 30 (by decide) s31a65u0

theorem row31a64n2 : Block 31 64 2 :=
  @merge 31 64 1 1 row31a64n1 row31a65n1

theorem s31a66u0 : After 31 66 0 30 :=
  after_end 66 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a66u0)

theorem row31a66n1 : Block 31 66 1 :=
  after_row 66 30 (by decide) s31a66u0

theorem s31a67u0 : After 31 67 0 30 :=
  after_end 67 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a67u0)

theorem row31a67n1 : Block 31 67 1 :=
  after_row 67 30 (by decide) s31a67u0

theorem row31a66n2 : Block 31 66 2 :=
  @merge 31 66 1 1 row31a66n1 row31a67n1

theorem row31a64n4 : Block 31 64 4 :=
  @merge 31 64 2 2 row31a64n2 row31a66n2

theorem s31a68u0 : After 31 68 0 30 :=
  after_end 68 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a68u0)

theorem row31a68n1 : Block 31 68 1 :=
  after_row 68 30 (by decide) s31a68u0

theorem s31a69u0 : After 31 69 0 30 :=
  after_end 69 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a69u0)

theorem row31a69n1 : Block 31 69 1 :=
  after_row 69 30 (by decide) s31a69u0

theorem row31a68n2 : Block 31 68 2 :=
  @merge 31 68 1 1 row31a68n1 row31a69n1

theorem s31a70u0 : After 31 70 0 30 :=
  after_end 70 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a70u0)

theorem row31a70n1 : Block 31 70 1 :=
  after_row 70 30 (by decide) s31a70u0

theorem s31a71u0 : After 31 71 0 30 :=
  after_end 71 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a71u0)

theorem row31a71n1 : Block 31 71 1 :=
  after_row 71 30 (by decide) s31a71u0

theorem row31a70n2 : Block 31 70 2 :=
  @merge 31 70 1 1 row31a70n1 row31a71n1

theorem row31a68n4 : Block 31 68 4 :=
  @merge 31 68 2 2 row31a68n2 row31a70n2

theorem row31a64n8 : Block 31 64 8 :=
  @merge 31 64 4 4 row31a64n4 row31a68n4

theorem s31a72u0 : After 31 72 0 30 :=
  after_end 72 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a72u0)

theorem row31a72n1 : Block 31 72 1 :=
  after_row 72 30 (by decide) s31a72u0

theorem s31a73u0 : After 31 73 0 30 :=
  after_end 73 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a73u0)

theorem row31a73n1 : Block 31 73 1 :=
  after_row 73 30 (by decide) s31a73u0

theorem row31a72n2 : Block 31 72 2 :=
  @merge 31 72 1 1 row31a72n1 row31a73n1

theorem s31a74u0 : After 31 74 0 30 :=
  after_end 74 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a74u0)

theorem row31a74n1 : Block 31 74 1 :=
  after_row 74 30 (by decide) s31a74u0

theorem s31a75u0 : After 31 75 0 30 :=
  after_end 75 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a75u0)

theorem row31a75n1 : Block 31 75 1 :=
  after_row 75 30 (by decide) s31a75u0

theorem row31a74n2 : Block 31 74 2 :=
  @merge 31 74 1 1 row31a74n1 row31a75n1

theorem row31a72n4 : Block 31 72 4 :=
  @merge 31 72 2 2 row31a72n2 row31a74n2

theorem s31a76u0 : After 31 76 0 30 :=
  after_end 76 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a76u0)

theorem row31a76n1 : Block 31 76 1 :=
  after_row 76 30 (by decide) s31a76u0

theorem s31a77u0 : After 31 77 0 30 :=
  after_end 77 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a77u0)

theorem row31a77n1 : Block 31 77 1 :=
  after_row 77 30 (by decide) s31a77u0

theorem row31a76n2 : Block 31 76 2 :=
  @merge 31 76 1 1 row31a76n1 row31a77n1

theorem s31a78u0 : After 31 78 0 30 :=
  after_end 78 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a78u0)

theorem row31a78n1 : Block 31 78 1 :=
  after_row 78 30 (by decide) s31a78u0

theorem s31a79u0 : After 31 79 0 30 :=
  after_end 79 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a79u0)

theorem row31a79n1 : Block 31 79 1 :=
  after_row 79 30 (by decide) s31a79u0

theorem s31a80u0 : After 31 80 0 30 :=
  after_end 80 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a80u0)

theorem row31a80n1 : Block 31 80 1 :=
  after_row 80 30 (by decide) s31a80u0

theorem row31a79n2 : Block 31 79 2 :=
  @merge 31 79 1 1 row31a79n1 row31a80n1

theorem row31a78n3 : Block 31 78 3 :=
  @merge 31 78 1 2 row31a78n1 row31a79n2

theorem row31a76n5 : Block 31 76 5 :=
  @merge 31 76 2 3 row31a76n2 row31a78n3

theorem row31a72n9 : Block 31 72 9 :=
  @merge 31 72 4 5 row31a72n4 row31a76n5

theorem row31a64n17 : Block 31 64 17 :=
  @merge 31 64 8 9 row31a64n8 row31a72n9

theorem s31a81u0 : After 31 81 0 30 :=
  after_end 81 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a81u0)

theorem row31a81n1 : Block 31 81 1 :=
  after_row 81 30 (by decide) s31a81u0

theorem s31a82u0 : After 31 82 0 30 :=
  after_end 82 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a82u0)

theorem row31a82n1 : Block 31 82 1 :=
  after_row 82 30 (by decide) s31a82u0

theorem row31a81n2 : Block 31 81 2 :=
  @merge 31 81 1 1 row31a81n1 row31a82n1

theorem s31a83u0 : After 31 83 0 30 :=
  after_end 83 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a83u0)

theorem row31a83n1 : Block 31 83 1 :=
  after_row 83 30 (by decide) s31a83u0

theorem s31a84u0 : After 31 84 0 30 :=
  after_end 84 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a84u0)

theorem row31a84n1 : Block 31 84 1 :=
  after_row 84 30 (by decide) s31a84u0

theorem row31a83n2 : Block 31 83 2 :=
  @merge 31 83 1 1 row31a83n1 row31a84n1

theorem row31a81n4 : Block 31 81 4 :=
  @merge 31 81 2 2 row31a81n2 row31a83n2

theorem s31a85u0 : After 31 85 0 30 :=
  after_end 85 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a85u0)

theorem row31a85n1 : Block 31 85 1 :=
  after_row 85 30 (by decide) s31a85u0

theorem s31a86u0 : After 31 86 0 30 :=
  after_end 86 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a86u0)

theorem row31a86n1 : Block 31 86 1 :=
  after_row 86 30 (by decide) s31a86u0

theorem row31a85n2 : Block 31 85 2 :=
  @merge 31 85 1 1 row31a85n1 row31a86n1

theorem s31a87u0 : After 31 87 0 30 :=
  after_end 87 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a87u0)

theorem row31a87n1 : Block 31 87 1 :=
  after_row 87 30 (by decide) s31a87u0

theorem s31a88u0 : After 31 88 0 30 :=
  after_end 88 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a88u0)

theorem row31a88n1 : Block 31 88 1 :=
  after_row 88 30 (by decide) s31a88u0

theorem s31a89u0 : After 31 89 0 30 :=
  after_end 89 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a89u0)

theorem row31a89n1 : Block 31 89 1 :=
  after_row 89 30 (by decide) s31a89u0

theorem row31a88n2 : Block 31 88 2 :=
  @merge 31 88 1 1 row31a88n1 row31a89n1

theorem row31a87n3 : Block 31 87 3 :=
  @merge 31 87 1 2 row31a87n1 row31a88n2

theorem row31a85n5 : Block 31 85 5 :=
  @merge 31 85 2 3 row31a85n2 row31a87n3

theorem row31a81n9 : Block 31 81 9 :=
  @merge 31 81 4 5 row31a81n4 row31a85n5

theorem s31a90u0 : After 31 90 0 30 :=
  after_end 90 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a90u0)

theorem row31a90n1 : Block 31 90 1 :=
  after_row 90 30 (by decide) s31a90u0

theorem s31a91u0 : After 31 91 0 30 :=
  after_end 91 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a91u0)

theorem row31a91n1 : Block 31 91 1 :=
  after_row 91 30 (by decide) s31a91u0

theorem row31a90n2 : Block 31 90 2 :=
  @merge 31 90 1 1 row31a90n1 row31a91n1

theorem s31a92u0 : After 31 92 0 30 :=
  after_end 92 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a92u0)

theorem row31a92n1 : Block 31 92 1 :=
  after_row 92 30 (by decide) s31a92u0

theorem s31a93u0 : After 31 93 0 30 :=
  after_end 93 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a93u0)

theorem row31a93n1 : Block 31 93 1 :=
  after_row 93 30 (by decide) s31a93u0

theorem row31a92n2 : Block 31 92 2 :=
  @merge 31 92 1 1 row31a92n1 row31a93n1

theorem row31a90n4 : Block 31 90 4 :=
  @merge 31 90 2 2 row31a90n2 row31a92n2

theorem s31a94u0 : After 31 94 0 30 :=
  after_end 94 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a94u0)

theorem row31a94n1 : Block 31 94 1 :=
  after_row 94 30 (by decide) s31a94u0

theorem s31a95u0 : After 31 95 0 30 :=
  after_end 95 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a95u0)

theorem row31a95n1 : Block 31 95 1 :=
  after_row 95 30 (by decide) s31a95u0

theorem row31a94n2 : Block 31 94 2 :=
  @merge 31 94 1 1 row31a94n1 row31a95n1

theorem s31a96u0 : After 31 96 0 30 :=
  after_end 96 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a96u0)

theorem row31a96n1 : Block 31 96 1 :=
  after_row 96 30 (by decide) s31a96u0

theorem s31a97u0 : After 31 97 0 30 :=
  after_end 97 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a97u0)

theorem row31a97n1 : Block 31 97 1 :=
  after_row 97 30 (by decide) s31a97u0

theorem s31a98u0 : After 31 98 0 30 :=
  after_end 98 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a98u0)

theorem row31a98n1 : Block 31 98 1 :=
  after_row 98 30 (by decide) s31a98u0

theorem row31a97n2 : Block 31 97 2 :=
  @merge 31 97 1 1 row31a97n1 row31a98n1

theorem row31a96n3 : Block 31 96 3 :=
  @merge 31 96 1 2 row31a96n1 row31a97n2

theorem row31a94n5 : Block 31 94 5 :=
  @merge 31 94 2 3 row31a94n2 row31a96n3

theorem row31a90n9 : Block 31 90 9 :=
  @merge 31 90 4 5 row31a90n4 row31a94n5

theorem row31a81n18 : Block 31 81 18 :=
  @merge 31 81 9 9 row31a81n9 row31a90n9

theorem row31a64n35 : Block 31 64 35 :=
  @merge 31 64 17 18 row31a64n17 row31a81n18

theorem s31a99u0 : After 31 99 0 30 :=
  after_end 99 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a99u0)

theorem row31a99n1 : Block 31 99 1 :=
  after_row 99 30 (by decide) s31a99u0

theorem s31a100u0 : After 31 100 0 30 :=
  after_end 100 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a100u0)

theorem row31a100n1 : Block 31 100 1 :=
  after_row 100 30 (by decide) s31a100u0

theorem row31a99n2 : Block 31 99 2 :=
  @merge 31 99 1 1 row31a99n1 row31a100n1

theorem s31a101u0 : After 31 101 0 30 :=
  after_end 101 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a101u0)

theorem row31a101n1 : Block 31 101 1 :=
  after_row 101 30 (by decide) s31a101u0

theorem s31a102u0 : After 31 102 0 30 :=
  after_end 102 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a102u0)

theorem row31a102n1 : Block 31 102 1 :=
  after_row 102 30 (by decide) s31a102u0

theorem row31a101n2 : Block 31 101 2 :=
  @merge 31 101 1 1 row31a101n1 row31a102n1

theorem row31a99n4 : Block 31 99 4 :=
  @merge 31 99 2 2 row31a99n2 row31a101n2

theorem s31a103u0 : After 31 103 0 30 :=
  after_end 103 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a103u0)

theorem row31a103n1 : Block 31 103 1 :=
  after_row 103 30 (by decide) s31a103u0

theorem s31a104u0 : After 31 104 0 30 :=
  after_end 104 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a104u0)

theorem row31a104n1 : Block 31 104 1 :=
  after_row 104 30 (by decide) s31a104u0

theorem row31a103n2 : Block 31 103 2 :=
  @merge 31 103 1 1 row31a103n1 row31a104n1

theorem s31a105u0 : After 31 105 0 30 :=
  after_end 105 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a105u0)

theorem row31a105n1 : Block 31 105 1 :=
  after_row 105 30 (by decide) s31a105u0

theorem s31a106u0 : After 31 106 0 30 :=
  after_end 106 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a106u0)

theorem row31a106n1 : Block 31 106 1 :=
  after_row 106 30 (by decide) s31a106u0

theorem row31a105n2 : Block 31 105 2 :=
  @merge 31 105 1 1 row31a105n1 row31a106n1

theorem row31a103n4 : Block 31 103 4 :=
  @merge 31 103 2 2 row31a103n2 row31a105n2

theorem row31a99n8 : Block 31 99 8 :=
  @merge 31 99 4 4 row31a99n4 row31a103n4

theorem s31a107u0 : After 31 107 0 30 :=
  after_end 107 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a107u0)

theorem row31a107n1 : Block 31 107 1 :=
  after_row 107 30 (by decide) s31a107u0

theorem s31a108u0 : After 31 108 0 30 :=
  after_end 108 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a108u0)

theorem row31a108n1 : Block 31 108 1 :=
  after_row 108 30 (by decide) s31a108u0

theorem row31a107n2 : Block 31 107 2 :=
  @merge 31 107 1 1 row31a107n1 row31a108n1

theorem s31a109u0 : After 31 109 0 30 :=
  after_end 109 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a109u0)

theorem row31a109n1 : Block 31 109 1 :=
  after_row 109 30 (by decide) s31a109u0

theorem s31a110u0 : After 31 110 0 30 :=
  after_end 110 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a110u0)

theorem row31a110n1 : Block 31 110 1 :=
  after_row 110 30 (by decide) s31a110u0

theorem row31a109n2 : Block 31 109 2 :=
  @merge 31 109 1 1 row31a109n1 row31a110n1

theorem row31a107n4 : Block 31 107 4 :=
  @merge 31 107 2 2 row31a107n2 row31a109n2

theorem s31a111u0 : After 31 111 0 30 :=
  after_end 111 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a111u0)

theorem row31a111n1 : Block 31 111 1 :=
  after_row 111 30 (by decide) s31a111u0

theorem s31a112u0 : After 31 112 0 30 :=
  after_end 112 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a112u0)

theorem row31a112n1 : Block 31 112 1 :=
  after_row 112 30 (by decide) s31a112u0

theorem row31a111n2 : Block 31 111 2 :=
  @merge 31 111 1 1 row31a111n1 row31a112n1

theorem s31a113u0 : After 31 113 0 30 :=
  after_end 113 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a113u0)

theorem row31a113n1 : Block 31 113 1 :=
  after_row 113 30 (by decide) s31a113u0

theorem s31a114u0 : After 31 114 0 30 :=
  after_end 114 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a114u0)

theorem row31a114n1 : Block 31 114 1 :=
  after_row 114 30 (by decide) s31a114u0

theorem s31a115u0 : After 31 115 0 30 :=
  after_end 115 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a115u0)

theorem row31a115n1 : Block 31 115 1 :=
  after_row 115 30 (by decide) s31a115u0

theorem row31a114n2 : Block 31 114 2 :=
  @merge 31 114 1 1 row31a114n1 row31a115n1

theorem row31a113n3 : Block 31 113 3 :=
  @merge 31 113 1 2 row31a113n1 row31a114n2

theorem row31a111n5 : Block 31 111 5 :=
  @merge 31 111 2 3 row31a111n2 row31a113n3

theorem row31a107n9 : Block 31 107 9 :=
  @merge 31 107 4 5 row31a107n4 row31a111n5

theorem row31a99n17 : Block 31 99 17 :=
  @merge 31 99 8 9 row31a99n8 row31a107n9

theorem s31a116u0 : After 31 116 0 30 :=
  after_end 116 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a116u0)

theorem row31a116n1 : Block 31 116 1 :=
  after_row 116 30 (by decide) s31a116u0

theorem s31a117u0 : After 31 117 0 30 :=
  after_end 117 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a117u0)

theorem row31a117n1 : Block 31 117 1 :=
  after_row 117 30 (by decide) s31a117u0

theorem row31a116n2 : Block 31 116 2 :=
  @merge 31 116 1 1 row31a116n1 row31a117n1

theorem s31a118u0 : After 31 118 0 30 :=
  after_end 118 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a118u0)

theorem row31a118n1 : Block 31 118 1 :=
  after_row 118 30 (by decide) s31a118u0

theorem s31a119u0 : After 31 119 0 30 :=
  after_end 119 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a119u0)

theorem row31a119n1 : Block 31 119 1 :=
  after_row 119 30 (by decide) s31a119u0

theorem row31a118n2 : Block 31 118 2 :=
  @merge 31 118 1 1 row31a118n1 row31a119n1

theorem row31a116n4 : Block 31 116 4 :=
  @merge 31 116 2 2 row31a116n2 row31a118n2

theorem s31a120u0 : After 31 120 0 30 :=
  after_end 120 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a120u0)

theorem row31a120n1 : Block 31 120 1 :=
  after_row 120 30 (by decide) s31a120u0

theorem s31a121u0 : After 31 121 0 30 :=
  after_end 121 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a121u0)

theorem row31a121n1 : Block 31 121 1 :=
  after_row 121 30 (by decide) s31a121u0

theorem row31a120n2 : Block 31 120 2 :=
  @merge 31 120 1 1 row31a120n1 row31a121n1

theorem s31a122u0 : After 31 122 0 30 :=
  after_end 122 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a122u0)

theorem row31a122n1 : Block 31 122 1 :=
  after_row 122 30 (by decide) s31a122u0

theorem s31a123u0 : After 31 123 0 30 :=
  after_end 123 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a123u0)

theorem row31a123n1 : Block 31 123 1 :=
  after_row 123 30 (by decide) s31a123u0

theorem s31a124u0 : After 31 124 0 30 :=
  after_end 124 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a124u0)

theorem row31a124n1 : Block 31 124 1 :=
  after_row 124 30 (by decide) s31a124u0

theorem row31a123n2 : Block 31 123 2 :=
  @merge 31 123 1 1 row31a123n1 row31a124n1

theorem row31a122n3 : Block 31 122 3 :=
  @merge 31 122 1 2 row31a122n1 row31a123n2

theorem row31a120n5 : Block 31 120 5 :=
  @merge 31 120 2 3 row31a120n2 row31a122n3

theorem row31a116n9 : Block 31 116 9 :=
  @merge 31 116 4 5 row31a116n4 row31a120n5

theorem s31a125u0 : After 31 125 0 30 :=
  after_end 125 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a125u0)

theorem row31a125n1 : Block 31 125 1 :=
  after_row 125 30 (by decide) s31a125u0

theorem s31a126u0 : After 31 126 0 30 :=
  after_end 126 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a126u0)

theorem row31a126n1 : Block 31 126 1 :=
  after_row 126 30 (by decide) s31a126u0

theorem row31a125n2 : Block 31 125 2 :=
  @merge 31 125 1 1 row31a125n1 row31a126n1

theorem s31a127u0 : After 31 127 0 30 :=
  after_end 127 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a127u0)

theorem row31a127n1 : Block 31 127 1 :=
  after_row 127 30 (by decide) s31a127u0

theorem s31a128u0 : After 31 128 0 30 :=
  after_end 128 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a128u0)

theorem row31a128n1 : Block 31 128 1 :=
  after_row 128 30 (by decide) s31a128u0

theorem row31a127n2 : Block 31 127 2 :=
  @merge 31 127 1 1 row31a127n1 row31a128n1

theorem row31a125n4 : Block 31 125 4 :=
  @merge 31 125 2 2 row31a125n2 row31a127n2

theorem s31a129u0 : After 31 129 0 30 :=
  after_end 129 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a129u0)

theorem row31a129n1 : Block 31 129 1 :=
  after_row 129 30 (by decide) s31a129u0

theorem s31a130u0 : After 31 130 0 30 :=
  after_end 130 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a130u0)

theorem row31a130n1 : Block 31 130 1 :=
  after_row 130 30 (by decide) s31a130u0

theorem row31a129n2 : Block 31 129 2 :=
  @merge 31 129 1 1 row31a129n1 row31a130n1

theorem s31a131u0 : After 31 131 0 30 :=
  after_end 131 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a131u0)

theorem row31a131n1 : Block 31 131 1 :=
  after_row 131 30 (by decide) s31a131u0

theorem s31a132u0 : After 31 132 0 30 :=
  after_end 132 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a132u0)

theorem row31a132n1 : Block 31 132 1 :=
  after_row 132 30 (by decide) s31a132u0

theorem s31a133u0 : After 31 133 0 30 :=
  after_end 133 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a133u0)

theorem row31a133n1 : Block 31 133 1 :=
  after_row 133 30 (by decide) s31a133u0

theorem row31a132n2 : Block 31 132 2 :=
  @merge 31 132 1 1 row31a132n1 row31a133n1

theorem row31a131n3 : Block 31 131 3 :=
  @merge 31 131 1 2 row31a131n1 row31a132n2

theorem row31a129n5 : Block 31 129 5 :=
  @merge 31 129 2 3 row31a129n2 row31a131n3

theorem row31a125n9 : Block 31 125 9 :=
  @merge 31 125 4 5 row31a125n4 row31a129n5

theorem row31a116n18 : Block 31 116 18 :=
  @merge 31 116 9 9 row31a116n9 row31a125n9

theorem row31a99n35 : Block 31 99 35 :=
  @merge 31 99 17 18 row31a99n17 row31a116n18

theorem s31a134u0 : After 31 134 0 30 :=
  after_end 134 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a134u0)

theorem row31a134n1 : Block 31 134 1 :=
  after_row 134 30 (by decide) s31a134u0

theorem s31a135u0 : After 31 135 0 30 :=
  after_end 135 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a135u0)

theorem row31a135n1 : Block 31 135 1 :=
  after_row 135 30 (by decide) s31a135u0

theorem row31a134n2 : Block 31 134 2 :=
  @merge 31 134 1 1 row31a134n1 row31a135n1

theorem s31a136u0 : After 31 136 0 30 :=
  after_end 136 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a136u0)

theorem row31a136n1 : Block 31 136 1 :=
  after_row 136 30 (by decide) s31a136u0

theorem s31a137u0 : After 31 137 0 30 :=
  after_end 137 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a137u0)

theorem row31a137n1 : Block 31 137 1 :=
  after_row 137 30 (by decide) s31a137u0

theorem row31a136n2 : Block 31 136 2 :=
  @merge 31 136 1 1 row31a136n1 row31a137n1

theorem row31a134n4 : Block 31 134 4 :=
  @merge 31 134 2 2 row31a134n2 row31a136n2

theorem s31a138u0 : After 31 138 0 30 :=
  after_end 138 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a138u0)

theorem row31a138n1 : Block 31 138 1 :=
  after_row 138 30 (by decide) s31a138u0

theorem s31a139u0 : After 31 139 0 30 :=
  after_end 139 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a139u0)

theorem row31a139n1 : Block 31 139 1 :=
  after_row 139 30 (by decide) s31a139u0

theorem row31a138n2 : Block 31 138 2 :=
  @merge 31 138 1 1 row31a138n1 row31a139n1

theorem s31a140u0 : After 31 140 0 30 :=
  after_end 140 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a140u0)

theorem row31a140n1 : Block 31 140 1 :=
  after_row 140 30 (by decide) s31a140u0

theorem s31a141u0 : After 31 141 0 30 :=
  after_end 141 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a141u0)

theorem row31a141n1 : Block 31 141 1 :=
  after_row 141 30 (by decide) s31a141u0

theorem row31a140n2 : Block 31 140 2 :=
  @merge 31 140 1 1 row31a140n1 row31a141n1

theorem row31a138n4 : Block 31 138 4 :=
  @merge 31 138 2 2 row31a138n2 row31a140n2

theorem row31a134n8 : Block 31 134 8 :=
  @merge 31 134 4 4 row31a134n4 row31a138n4

theorem s31a142u0 : After 31 142 0 30 :=
  after_end 142 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a142u0)

theorem row31a142n1 : Block 31 142 1 :=
  after_row 142 30 (by decide) s31a142u0

theorem s31a143u0 : After 31 143 0 30 :=
  after_end 143 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a143u0)

theorem row31a143n1 : Block 31 143 1 :=
  after_row 143 30 (by decide) s31a143u0

theorem row31a142n2 : Block 31 142 2 :=
  @merge 31 142 1 1 row31a142n1 row31a143n1

theorem s31a144u0 : After 31 144 0 30 :=
  after_end 144 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a144u0)

theorem row31a144n1 : Block 31 144 1 :=
  after_row 144 30 (by decide) s31a144u0

theorem s31a145u0 : After 31 145 0 30 :=
  after_end 145 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a145u0)

theorem row31a145n1 : Block 31 145 1 :=
  after_row 145 30 (by decide) s31a145u0

theorem row31a144n2 : Block 31 144 2 :=
  @merge 31 144 1 1 row31a144n1 row31a145n1

theorem row31a142n4 : Block 31 142 4 :=
  @merge 31 142 2 2 row31a142n2 row31a144n2

theorem s31a146u0 : After 31 146 0 30 :=
  after_end 146 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a146u0)

theorem row31a146n1 : Block 31 146 1 :=
  after_row 146 30 (by decide) s31a146u0

theorem s31a147u0 : After 31 147 0 30 :=
  after_end 147 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a147u0)

theorem row31a147n1 : Block 31 147 1 :=
  after_row 147 30 (by decide) s31a147u0

theorem row31a146n2 : Block 31 146 2 :=
  @merge 31 146 1 1 row31a146n1 row31a147n1

theorem s31a148u0 : After 31 148 0 30 :=
  after_end 148 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a148u0)

theorem row31a148n1 : Block 31 148 1 :=
  after_row 148 30 (by decide) s31a148u0

theorem s31a149u0 : After 31 149 0 30 :=
  after_end 149 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a149u0)

theorem row31a149n1 : Block 31 149 1 :=
  after_row 149 30 (by decide) s31a149u0

theorem s31a150u0 : After 31 150 0 30 :=
  after_end 150 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a150u0)

theorem row31a150n1 : Block 31 150 1 :=
  after_row 150 30 (by decide) s31a150u0

theorem row31a149n2 : Block 31 149 2 :=
  @merge 31 149 1 1 row31a149n1 row31a150n1

theorem row31a148n3 : Block 31 148 3 :=
  @merge 31 148 1 2 row31a148n1 row31a149n2

theorem row31a146n5 : Block 31 146 5 :=
  @merge 31 146 2 3 row31a146n2 row31a148n3

theorem row31a142n9 : Block 31 142 9 :=
  @merge 31 142 4 5 row31a142n4 row31a146n5

theorem row31a134n17 : Block 31 134 17 :=
  @merge 31 134 8 9 row31a134n8 row31a142n9

theorem s31a151u0 : After 31 151 0 30 :=
  after_end 151 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a151u0)

theorem row31a151n1 : Block 31 151 1 :=
  after_row 151 30 (by decide) s31a151u0

theorem s31a152u0 : After 31 152 0 30 :=
  after_end 152 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a152u0)

theorem row31a152n1 : Block 31 152 1 :=
  after_row 152 30 (by decide) s31a152u0

theorem row31a151n2 : Block 31 151 2 :=
  @merge 31 151 1 1 row31a151n1 row31a152n1

theorem s31a153u0 : After 31 153 0 30 :=
  after_end 153 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a153u0)

theorem row31a153n1 : Block 31 153 1 :=
  after_row 153 30 (by decide) s31a153u0

theorem s31a154u0 : After 31 154 0 30 :=
  after_end 154 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a154u0)

theorem row31a154n1 : Block 31 154 1 :=
  after_row 154 30 (by decide) s31a154u0

theorem row31a153n2 : Block 31 153 2 :=
  @merge 31 153 1 1 row31a153n1 row31a154n1

theorem row31a151n4 : Block 31 151 4 :=
  @merge 31 151 2 2 row31a151n2 row31a153n2

theorem s31a155u0 : After 31 155 0 30 :=
  after_end 155 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a155u0)

theorem row31a155n1 : Block 31 155 1 :=
  after_row 155 30 (by decide) s31a155u0

theorem s31a156u0 : After 31 156 0 30 :=
  after_end 156 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a156u0)

theorem row31a156n1 : Block 31 156 1 :=
  after_row 156 30 (by decide) s31a156u0

theorem row31a155n2 : Block 31 155 2 :=
  @merge 31 155 1 1 row31a155n1 row31a156n1

theorem s31a157u0 : After 31 157 0 30 :=
  after_end 157 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a157u0)

theorem row31a157n1 : Block 31 157 1 :=
  after_row 157 30 (by decide) s31a157u0

theorem s31a158u0 : After 31 158 0 30 :=
  after_end 158 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a158u0)

theorem row31a158n1 : Block 31 158 1 :=
  after_row 158 30 (by decide) s31a158u0

theorem s31a159u0 : After 31 159 0 30 :=
  after_end 159 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a159u0)

theorem row31a159n1 : Block 31 159 1 :=
  after_row 159 30 (by decide) s31a159u0

theorem row31a158n2 : Block 31 158 2 :=
  @merge 31 158 1 1 row31a158n1 row31a159n1

theorem row31a157n3 : Block 31 157 3 :=
  @merge 31 157 1 2 row31a157n1 row31a158n2

theorem row31a155n5 : Block 31 155 5 :=
  @merge 31 155 2 3 row31a155n2 row31a157n3

theorem row31a151n9 : Block 31 151 9 :=
  @merge 31 151 4 5 row31a151n4 row31a155n5

theorem s31a160u0 : After 31 160 0 30 :=
  after_end 160 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a160u0)

theorem row31a160n1 : Block 31 160 1 :=
  after_row 160 30 (by decide) s31a160u0

theorem s31a161u0 : After 31 161 0 30 :=
  after_end 161 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a161u0)

theorem row31a161n1 : Block 31 161 1 :=
  after_row 161 30 (by decide) s31a161u0

theorem row31a160n2 : Block 31 160 2 :=
  @merge 31 160 1 1 row31a160n1 row31a161n1

theorem s31a162u0 : After 31 162 0 30 :=
  after_end 162 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a162u0)

theorem row31a162n1 : Block 31 162 1 :=
  after_row 162 30 (by decide) s31a162u0

theorem s31a163u0 : After 31 163 0 30 :=
  after_end 163 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a163u0)

theorem row31a163n1 : Block 31 163 1 :=
  after_row 163 30 (by decide) s31a163u0

theorem row31a162n2 : Block 31 162 2 :=
  @merge 31 162 1 1 row31a162n1 row31a163n1

theorem row31a160n4 : Block 31 160 4 :=
  @merge 31 160 2 2 row31a160n2 row31a162n2

theorem s31a164u0 : After 31 164 0 30 :=
  after_end 164 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a164u0)

theorem row31a164n1 : Block 31 164 1 :=
  after_row 164 30 (by decide) s31a164u0

theorem s31a165u0 : After 31 165 0 30 :=
  after_end 165 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a165u0)

theorem row31a165n1 : Block 31 165 1 :=
  after_row 165 30 (by decide) s31a165u0

theorem row31a164n2 : Block 31 164 2 :=
  @merge 31 164 1 1 row31a164n1 row31a165n1

theorem s31a166u0 : After 31 166 0 30 :=
  after_end 166 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a166u0)

theorem row31a166n1 : Block 31 166 1 :=
  after_row 166 30 (by decide) s31a166u0

theorem s31a167u0 : After 31 167 0 30 :=
  after_end 167 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a167u0)

theorem row31a167n1 : Block 31 167 1 :=
  after_row 167 30 (by decide) s31a167u0

theorem s31a168u0 : After 31 168 0 30 :=
  after_end 168 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a168u0)

theorem row31a168n1 : Block 31 168 1 :=
  after_row 168 30 (by decide) s31a168u0

theorem row31a167n2 : Block 31 167 2 :=
  @merge 31 167 1 1 row31a167n1 row31a168n1

theorem row31a166n3 : Block 31 166 3 :=
  @merge 31 166 1 2 row31a166n1 row31a167n2

theorem row31a164n5 : Block 31 164 5 :=
  @merge 31 164 2 3 row31a164n2 row31a166n3

theorem row31a160n9 : Block 31 160 9 :=
  @merge 31 160 4 5 row31a160n4 row31a164n5

theorem row31a151n18 : Block 31 151 18 :=
  @merge 31 151 9 9 row31a151n9 row31a160n9

theorem row31a134n35 : Block 31 134 35 :=
  @merge 31 134 17 18 row31a134n17 row31a151n18

theorem s31a169u0 : After 31 169 0 30 :=
  after_end 169 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a169u0)

theorem row31a169n1 : Block 31 169 1 :=
  after_row 169 30 (by decide) s31a169u0

theorem s31a170u0 : After 31 170 0 30 :=
  after_end 170 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a170u0)

theorem row31a170n1 : Block 31 170 1 :=
  after_row 170 30 (by decide) s31a170u0

theorem row31a169n2 : Block 31 169 2 :=
  @merge 31 169 1 1 row31a169n1 row31a170n1

theorem s31a171u0 : After 31 171 0 30 :=
  after_end 171 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a171u0)

theorem row31a171n1 : Block 31 171 1 :=
  after_row 171 30 (by decide) s31a171u0

theorem s31a172u0 : After 31 172 0 30 :=
  after_end 172 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a172u0)

theorem row31a172n1 : Block 31 172 1 :=
  after_row 172 30 (by decide) s31a172u0

theorem row31a171n2 : Block 31 171 2 :=
  @merge 31 171 1 1 row31a171n1 row31a172n1

theorem row31a169n4 : Block 31 169 4 :=
  @merge 31 169 2 2 row31a169n2 row31a171n2

theorem s31a173u0 : After 31 173 0 30 :=
  after_end 173 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a173u0)

theorem row31a173n1 : Block 31 173 1 :=
  after_row 173 30 (by decide) s31a173u0

theorem s31a174u0 : After 31 174 0 30 :=
  after_end 174 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a174u0)

theorem row31a174n1 : Block 31 174 1 :=
  after_row 174 30 (by decide) s31a174u0

theorem row31a173n2 : Block 31 173 2 :=
  @merge 31 173 1 1 row31a173n1 row31a174n1

theorem s31a175u0 : After 31 175 0 30 :=
  after_end 175 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a175u0)

theorem row31a175n1 : Block 31 175 1 :=
  after_row 175 30 (by decide) s31a175u0

theorem s31a176u0 : After 31 176 0 30 :=
  after_end 176 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a176u0)

theorem row31a176n1 : Block 31 176 1 :=
  after_row 176 30 (by decide) s31a176u0

theorem row31a175n2 : Block 31 175 2 :=
  @merge 31 175 1 1 row31a175n1 row31a176n1

theorem row31a173n4 : Block 31 173 4 :=
  @merge 31 173 2 2 row31a173n2 row31a175n2

theorem row31a169n8 : Block 31 169 8 :=
  @merge 31 169 4 4 row31a169n4 row31a173n4

theorem s31a177u0 : After 31 177 0 30 :=
  after_end 177 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a177u0)

theorem row31a177n1 : Block 31 177 1 :=
  after_row 177 30 (by decide) s31a177u0

theorem s31a178u0 : After 31 178 0 30 :=
  after_end 178 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a178u0)

theorem row31a178n1 : Block 31 178 1 :=
  after_row 178 30 (by decide) s31a178u0

theorem row31a177n2 : Block 31 177 2 :=
  @merge 31 177 1 1 row31a177n1 row31a178n1

theorem s31a179u0 : After 31 179 0 30 :=
  after_end 179 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a179u0)

theorem row31a179n1 : Block 31 179 1 :=
  after_row 179 30 (by decide) s31a179u0

theorem s31a180u0 : After 31 180 0 30 :=
  after_end 180 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a180u0)

theorem row31a180n1 : Block 31 180 1 :=
  after_row 180 30 (by decide) s31a180u0

theorem row31a179n2 : Block 31 179 2 :=
  @merge 31 179 1 1 row31a179n1 row31a180n1

theorem row31a177n4 : Block 31 177 4 :=
  @merge 31 177 2 2 row31a177n2 row31a179n2

theorem s31a181u0 : After 31 181 0 30 :=
  after_end 181 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a181u0)

theorem row31a181n1 : Block 31 181 1 :=
  after_row 181 30 (by decide) s31a181u0

theorem s31a182u0 : After 31 182 0 30 :=
  after_end 182 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a182u0)

theorem row31a182n1 : Block 31 182 1 :=
  after_row 182 30 (by decide) s31a182u0

theorem row31a181n2 : Block 31 181 2 :=
  @merge 31 181 1 1 row31a181n1 row31a182n1

theorem s31a183u0 : After 31 183 0 30 :=
  after_end 183 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a183u0)

theorem row31a183n1 : Block 31 183 1 :=
  after_row 183 30 (by decide) s31a183u0

theorem s31a184u0 : After 31 184 0 30 :=
  after_end 184 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a184u0)

theorem row31a184n1 : Block 31 184 1 :=
  after_row 184 30 (by decide) s31a184u0

theorem s31a185u0 : After 31 185 0 30 :=
  after_end 185 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a185u0)

theorem row31a185n1 : Block 31 185 1 :=
  after_row 185 30 (by decide) s31a185u0

theorem row31a184n2 : Block 31 184 2 :=
  @merge 31 184 1 1 row31a184n1 row31a185n1

theorem row31a183n3 : Block 31 183 3 :=
  @merge 31 183 1 2 row31a183n1 row31a184n2

theorem row31a181n5 : Block 31 181 5 :=
  @merge 31 181 2 3 row31a181n2 row31a183n3

theorem row31a177n9 : Block 31 177 9 :=
  @merge 31 177 4 5 row31a177n4 row31a181n5

theorem row31a169n17 : Block 31 169 17 :=
  @merge 31 169 8 9 row31a169n8 row31a177n9

theorem s31a186u0 : After 31 186 0 30 :=
  after_end 186 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a186u0)

theorem row31a186n1 : Block 31 186 1 :=
  after_row 186 30 (by decide) s31a186u0

theorem s31a187u0 : After 31 187 0 30 :=
  after_end 187 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a187u0)

theorem row31a187n1 : Block 31 187 1 :=
  after_row 187 30 (by decide) s31a187u0

theorem row31a186n2 : Block 31 186 2 :=
  @merge 31 186 1 1 row31a186n1 row31a187n1

theorem s31a188u0 : After 31 188 0 30 :=
  after_end 188 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a188u0)

theorem row31a188n1 : Block 31 188 1 :=
  after_row 188 30 (by decide) s31a188u0

theorem s31a189u0 : After 31 189 0 30 :=
  after_end 189 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a189u0)

theorem row31a189n1 : Block 31 189 1 :=
  after_row 189 30 (by decide) s31a189u0

theorem row31a188n2 : Block 31 188 2 :=
  @merge 31 188 1 1 row31a188n1 row31a189n1

theorem row31a186n4 : Block 31 186 4 :=
  @merge 31 186 2 2 row31a186n2 row31a188n2

theorem s31a190u0 : After 31 190 0 30 :=
  after_end 190 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a190u0)

theorem row31a190n1 : Block 31 190 1 :=
  after_row 190 30 (by decide) s31a190u0

theorem s31a191u0 : After 31 191 0 30 :=
  after_end 191 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a191u0)

theorem row31a191n1 : Block 31 191 1 :=
  after_row 191 30 (by decide) s31a191u0

theorem row31a190n2 : Block 31 190 2 :=
  @merge 31 190 1 1 row31a190n1 row31a191n1

theorem s31a192u0 : After 31 192 0 30 :=
  after_end 192 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a192u0)

theorem row31a192n1 : Block 31 192 1 :=
  after_row 192 30 (by decide) s31a192u0

theorem s31a193u0 : After 31 193 0 30 :=
  after_end 193 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a193u0)

theorem row31a193n1 : Block 31 193 1 :=
  after_row 193 30 (by decide) s31a193u0

theorem s31a194u0 : After 31 194 0 30 :=
  after_end 194 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a194u0)

theorem row31a194n1 : Block 31 194 1 :=
  after_row 194 30 (by decide) s31a194u0

theorem row31a193n2 : Block 31 193 2 :=
  @merge 31 193 1 1 row31a193n1 row31a194n1

theorem row31a192n3 : Block 31 192 3 :=
  @merge 31 192 1 2 row31a192n1 row31a193n2

theorem row31a190n5 : Block 31 190 5 :=
  @merge 31 190 2 3 row31a190n2 row31a192n3

theorem row31a186n9 : Block 31 186 9 :=
  @merge 31 186 4 5 row31a186n4 row31a190n5

theorem s31a195u0 : After 31 195 0 30 :=
  after_end 195 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a195u0)

theorem row31a195n1 : Block 31 195 1 :=
  after_row 195 30 (by decide) s31a195u0

theorem s31a196u0 : After 31 196 0 30 :=
  after_end 196 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a196u0)

theorem row31a196n1 : Block 31 196 1 :=
  after_row 196 30 (by decide) s31a196u0

theorem row31a195n2 : Block 31 195 2 :=
  @merge 31 195 1 1 row31a195n1 row31a196n1

theorem s31a197u0 : After 31 197 0 30 :=
  after_end 197 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a197u0)

theorem row31a197n1 : Block 31 197 1 :=
  after_row 197 30 (by decide) s31a197u0

theorem s31a198u0 : After 31 198 0 30 :=
  after_end 198 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a198u0)

theorem row31a198n1 : Block 31 198 1 :=
  after_row 198 30 (by decide) s31a198u0

theorem row31a197n2 : Block 31 197 2 :=
  @merge 31 197 1 1 row31a197n1 row31a198n1

theorem row31a195n4 : Block 31 195 4 :=
  @merge 31 195 2 2 row31a195n2 row31a197n2

theorem s31a199u0 : After 31 199 0 30 :=
  after_end 199 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a199u0)

theorem row31a199n1 : Block 31 199 1 :=
  after_row 199 30 (by decide) s31a199u0

theorem s31a200u0 : After 31 200 0 30 :=
  after_end 200 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a200u0)

theorem row31a200n1 : Block 31 200 1 :=
  after_row 200 30 (by decide) s31a200u0

theorem row31a199n2 : Block 31 199 2 :=
  @merge 31 199 1 1 row31a199n1 row31a200n1

theorem s31a201u0 : After 31 201 0 30 :=
  after_end 201 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a201u0)

theorem row31a201n1 : Block 31 201 1 :=
  after_row 201 30 (by decide) s31a201u0

theorem s31a202u0 : After 31 202 0 30 :=
  after_end 202 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a202u0)

theorem row31a202n1 : Block 31 202 1 :=
  after_row 202 30 (by decide) s31a202u0

theorem s31a203u0 : After 31 203 0 30 :=
  after_end 203 0 30 (by decide) (by decide) (Light.liftFew Light.cs31a203u0)

theorem row31a203n1 : Block 31 203 1 :=
  after_row 203 30 (by decide) s31a203u0

theorem row31a202n2 : Block 31 202 2 :=
  @merge 31 202 1 1 row31a202n1 row31a203n1

theorem row31a201n3 : Block 31 201 3 :=
  @merge 31 201 1 2 row31a201n1 row31a202n2

theorem row31a199n5 : Block 31 199 5 :=
  @merge 31 199 2 3 row31a199n2 row31a201n3

theorem row31a195n9 : Block 31 195 9 :=
  @merge 31 195 4 5 row31a195n4 row31a199n5

theorem row31a186n18 : Block 31 186 18 :=
  @merge 31 186 9 9 row31a186n9 row31a195n9

theorem row31a169n35 : Block 31 169 35 :=
  @merge 31 169 17 18 row31a169n17 row31a186n18

theorem s31a204u10 : After 31 204 10 20 :=
  after_end 204 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a204u10)

theorem s31a204u0 : After 31 204 0 30 :=
  after_step 204 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a204u0) s31a204u10

theorem row31a204n1 : Block 31 204 1 :=
  after_row 204 30 (by decide) s31a204u0

theorem s31a205u10 : After 31 205 10 20 :=
  after_end 205 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a205u10)

theorem s31a205u0 : After 31 205 0 30 :=
  after_step 205 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a205u0) s31a205u10

theorem row31a205n1 : Block 31 205 1 :=
  after_row 205 30 (by decide) s31a205u0

theorem row31a204n2 : Block 31 204 2 :=
  @merge 31 204 1 1 row31a204n1 row31a205n1

theorem s31a206u10 : After 31 206 10 20 :=
  after_end 206 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a206u10)

theorem s31a206u0 : After 31 206 0 30 :=
  after_step 206 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a206u0) s31a206u10

theorem row31a206n1 : Block 31 206 1 :=
  after_row 206 30 (by decide) s31a206u0

theorem s31a207u10 : After 31 207 10 20 :=
  after_end 207 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a207u10)

theorem s31a207u0 : After 31 207 0 30 :=
  after_step 207 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a207u0) s31a207u10

theorem row31a207n1 : Block 31 207 1 :=
  after_row 207 30 (by decide) s31a207u0

theorem row31a206n2 : Block 31 206 2 :=
  @merge 31 206 1 1 row31a206n1 row31a207n1

theorem row31a204n4 : Block 31 204 4 :=
  @merge 31 204 2 2 row31a204n2 row31a206n2

theorem s31a208u10 : After 31 208 10 20 :=
  after_end 208 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a208u10)

theorem s31a208u0 : After 31 208 0 30 :=
  after_step 208 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a208u0) s31a208u10

theorem row31a208n1 : Block 31 208 1 :=
  after_row 208 30 (by decide) s31a208u0

theorem s31a209u10 : After 31 209 10 20 :=
  after_end 209 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a209u10)

theorem s31a209u0 : After 31 209 0 30 :=
  after_step 209 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a209u0) s31a209u10

theorem row31a209n1 : Block 31 209 1 :=
  after_row 209 30 (by decide) s31a209u0

theorem row31a208n2 : Block 31 208 2 :=
  @merge 31 208 1 1 row31a208n1 row31a209n1

theorem s31a210u10 : After 31 210 10 20 :=
  after_end 210 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a210u10)

theorem s31a210u0 : After 31 210 0 30 :=
  after_step 210 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a210u0) s31a210u10

theorem row31a210n1 : Block 31 210 1 :=
  after_row 210 30 (by decide) s31a210u0

theorem s31a211u10 : After 31 211 10 20 :=
  after_end 211 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a211u10)

theorem s31a211u0 : After 31 211 0 30 :=
  after_step 211 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a211u0) s31a211u10

theorem row31a211n1 : Block 31 211 1 :=
  after_row 211 30 (by decide) s31a211u0

theorem row31a210n2 : Block 31 210 2 :=
  @merge 31 210 1 1 row31a210n1 row31a211n1

theorem row31a208n4 : Block 31 208 4 :=
  @merge 31 208 2 2 row31a208n2 row31a210n2

theorem row31a204n8 : Block 31 204 8 :=
  @merge 31 204 4 4 row31a204n4 row31a208n4

theorem s31a212u10 : After 31 212 10 20 :=
  after_end 212 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a212u10)

theorem s31a212u0 : After 31 212 0 30 :=
  after_step 212 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a212u0) s31a212u10

theorem row31a212n1 : Block 31 212 1 :=
  after_row 212 30 (by decide) s31a212u0

theorem s31a213u10 : After 31 213 10 20 :=
  after_end 213 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a213u10)

theorem s31a213u0 : After 31 213 0 30 :=
  after_step 213 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a213u0) s31a213u10

theorem row31a213n1 : Block 31 213 1 :=
  after_row 213 30 (by decide) s31a213u0

theorem row31a212n2 : Block 31 212 2 :=
  @merge 31 212 1 1 row31a212n1 row31a213n1

theorem s31a214u10 : After 31 214 10 20 :=
  after_end 214 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a214u10)

theorem s31a214u0 : After 31 214 0 30 :=
  after_step 214 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a214u0) s31a214u10

theorem row31a214n1 : Block 31 214 1 :=
  after_row 214 30 (by decide) s31a214u0

theorem s31a215u10 : After 31 215 10 20 :=
  after_end 215 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a215u10)

theorem s31a215u0 : After 31 215 0 30 :=
  after_step 215 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a215u0) s31a215u10

theorem row31a215n1 : Block 31 215 1 :=
  after_row 215 30 (by decide) s31a215u0

theorem row31a214n2 : Block 31 214 2 :=
  @merge 31 214 1 1 row31a214n1 row31a215n1

theorem row31a212n4 : Block 31 212 4 :=
  @merge 31 212 2 2 row31a212n2 row31a214n2

theorem s31a216u10 : After 31 216 10 20 :=
  after_end 216 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a216u10)

theorem s31a216u0 : After 31 216 0 30 :=
  after_step 216 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a216u0) s31a216u10

theorem row31a216n1 : Block 31 216 1 :=
  after_row 216 30 (by decide) s31a216u0

theorem s31a217u10 : After 31 217 10 20 :=
  after_end 217 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a217u10)

theorem s31a217u0 : After 31 217 0 30 :=
  after_step 217 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a217u0) s31a217u10

theorem row31a217n1 : Block 31 217 1 :=
  after_row 217 30 (by decide) s31a217u0

theorem row31a216n2 : Block 31 216 2 :=
  @merge 31 216 1 1 row31a216n1 row31a217n1

theorem s31a218u10 : After 31 218 10 20 :=
  after_end 218 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a218u10)

theorem s31a218u0 : After 31 218 0 30 :=
  after_step 218 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a218u0) s31a218u10

theorem row31a218n1 : Block 31 218 1 :=
  after_row 218 30 (by decide) s31a218u0

theorem s31a219u10 : After 31 219 10 20 :=
  after_end 219 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a219u10)

theorem s31a219u0 : After 31 219 0 30 :=
  after_step 219 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a219u0) s31a219u10

theorem row31a219n1 : Block 31 219 1 :=
  after_row 219 30 (by decide) s31a219u0

theorem s31a220u10 : After 31 220 10 20 :=
  after_end 220 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a220u10)

theorem s31a220u0 : After 31 220 0 30 :=
  after_step 220 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a220u0) s31a220u10

theorem row31a220n1 : Block 31 220 1 :=
  after_row 220 30 (by decide) s31a220u0

theorem row31a219n2 : Block 31 219 2 :=
  @merge 31 219 1 1 row31a219n1 row31a220n1

theorem row31a218n3 : Block 31 218 3 :=
  @merge 31 218 1 2 row31a218n1 row31a219n2

theorem row31a216n5 : Block 31 216 5 :=
  @merge 31 216 2 3 row31a216n2 row31a218n3

theorem row31a212n9 : Block 31 212 9 :=
  @merge 31 212 4 5 row31a212n4 row31a216n5

theorem row31a204n17 : Block 31 204 17 :=
  @merge 31 204 8 9 row31a204n8 row31a212n9

theorem s31a221u10 : After 31 221 10 20 :=
  after_end 221 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a221u10)

theorem s31a221u0 : After 31 221 0 30 :=
  after_step 221 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a221u0) s31a221u10

theorem row31a221n1 : Block 31 221 1 :=
  after_row 221 30 (by decide) s31a221u0

theorem s31a222u10 : After 31 222 10 20 :=
  after_end 222 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a222u10)

theorem s31a222u0 : After 31 222 0 30 :=
  after_step 222 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a222u0) s31a222u10

theorem row31a222n1 : Block 31 222 1 :=
  after_row 222 30 (by decide) s31a222u0

theorem row31a221n2 : Block 31 221 2 :=
  @merge 31 221 1 1 row31a221n1 row31a222n1

theorem s31a223u10 : After 31 223 10 20 :=
  after_end 223 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a223u10)

theorem s31a223u0 : After 31 223 0 30 :=
  after_step 223 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a223u0) s31a223u10

theorem row31a223n1 : Block 31 223 1 :=
  after_row 223 30 (by decide) s31a223u0

theorem s31a224u10 : After 31 224 10 20 :=
  after_end 224 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a224u10)

theorem s31a224u0 : After 31 224 0 30 :=
  after_step 224 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a224u0) s31a224u10

theorem row31a224n1 : Block 31 224 1 :=
  after_row 224 30 (by decide) s31a224u0

theorem row31a223n2 : Block 31 223 2 :=
  @merge 31 223 1 1 row31a223n1 row31a224n1

theorem row31a221n4 : Block 31 221 4 :=
  @merge 31 221 2 2 row31a221n2 row31a223n2

theorem s31a225u10 : After 31 225 10 20 :=
  after_end 225 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a225u10)

theorem s31a225u0 : After 31 225 0 30 :=
  after_step 225 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a225u0) s31a225u10

theorem row31a225n1 : Block 31 225 1 :=
  after_row 225 30 (by decide) s31a225u0

theorem s31a226u10 : After 31 226 10 20 :=
  after_end 226 10 20 (by decide) (by decide) (Light.liftFew Light.cs31a226u10)

theorem s31a226u0 : After 31 226 0 30 :=
  after_step 226 0 20 9 (by decide) (by decide) (Light.liftEarly Light.cs31a226u0) s31a226u10

theorem row31a226n1 : Block 31 226 1 :=
  after_row 226 30 (by decide) s31a226u0

theorem row31a225n2 : Block 31 225 2 :=
  @merge 31 225 1 1 row31a225n1 row31a226n1

theorem s31a227u9 : After 31 227 9 21 :=
  after_end 227 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a227u9)

theorem s31a227u0 : After 31 227 0 30 :=
  after_step 227 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a227u0) s31a227u9

theorem row31a227n1 : Block 31 227 1 :=
  after_row 227 30 (by decide) s31a227u0

theorem s31a228u9 : After 31 228 9 21 :=
  after_end 228 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a228u9)

theorem s31a228u0 : After 31 228 0 30 :=
  after_step 228 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a228u0) s31a228u9

theorem row31a228n1 : Block 31 228 1 :=
  after_row 228 30 (by decide) s31a228u0

theorem s31a229u9 : After 31 229 9 21 :=
  after_end 229 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a229u9)

theorem s31a229u0 : After 31 229 0 30 :=
  after_step 229 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a229u0) s31a229u9

theorem row31a229n1 : Block 31 229 1 :=
  after_row 229 30 (by decide) s31a229u0

theorem row31a228n2 : Block 31 228 2 :=
  @merge 31 228 1 1 row31a228n1 row31a229n1

theorem row31a227n3 : Block 31 227 3 :=
  @merge 31 227 1 2 row31a227n1 row31a228n2

theorem row31a225n5 : Block 31 225 5 :=
  @merge 31 225 2 3 row31a225n2 row31a227n3

theorem row31a221n9 : Block 31 221 9 :=
  @merge 31 221 4 5 row31a221n4 row31a225n5

theorem s31a230u9 : After 31 230 9 21 :=
  after_end 230 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a230u9)

theorem s31a230u0 : After 31 230 0 30 :=
  after_step 230 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a230u0) s31a230u9

theorem row31a230n1 : Block 31 230 1 :=
  after_row 230 30 (by decide) s31a230u0

theorem s31a231u9 : After 31 231 9 21 :=
  after_end 231 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a231u9)

theorem s31a231u0 : After 31 231 0 30 :=
  after_step 231 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a231u0) s31a231u9

theorem row31a231n1 : Block 31 231 1 :=
  after_row 231 30 (by decide) s31a231u0

theorem row31a230n2 : Block 31 230 2 :=
  @merge 31 230 1 1 row31a230n1 row31a231n1

theorem s31a232u9 : After 31 232 9 21 :=
  after_end 232 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a232u9)

theorem s31a232u0 : After 31 232 0 30 :=
  after_step 232 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a232u0) s31a232u9

theorem row31a232n1 : Block 31 232 1 :=
  after_row 232 30 (by decide) s31a232u0

theorem s31a233u9 : After 31 233 9 21 :=
  after_end 233 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a233u9)

theorem s31a233u0 : After 31 233 0 30 :=
  after_step 233 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a233u0) s31a233u9

theorem row31a233n1 : Block 31 233 1 :=
  after_row 233 30 (by decide) s31a233u0

theorem row31a232n2 : Block 31 232 2 :=
  @merge 31 232 1 1 row31a232n1 row31a233n1

theorem row31a230n4 : Block 31 230 4 :=
  @merge 31 230 2 2 row31a230n2 row31a232n2

theorem s31a234u9 : After 31 234 9 21 :=
  after_end 234 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a234u9)

theorem s31a234u0 : After 31 234 0 30 :=
  after_step 234 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a234u0) s31a234u9

theorem row31a234n1 : Block 31 234 1 :=
  after_row 234 30 (by decide) s31a234u0

theorem s31a235u9 : After 31 235 9 21 :=
  after_end 235 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a235u9)

theorem s31a235u0 : After 31 235 0 30 :=
  after_step 235 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a235u0) s31a235u9

theorem row31a235n1 : Block 31 235 1 :=
  after_row 235 30 (by decide) s31a235u0

theorem row31a234n2 : Block 31 234 2 :=
  @merge 31 234 1 1 row31a234n1 row31a235n1

theorem s31a236u9 : After 31 236 9 21 :=
  after_end 236 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a236u9)

theorem s31a236u0 : After 31 236 0 30 :=
  after_step 236 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a236u0) s31a236u9

theorem row31a236n1 : Block 31 236 1 :=
  after_row 236 30 (by decide) s31a236u0

theorem s31a237u9 : After 31 237 9 21 :=
  after_end 237 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a237u9)

theorem s31a237u0 : After 31 237 0 30 :=
  after_step 237 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a237u0) s31a237u9

theorem row31a237n1 : Block 31 237 1 :=
  after_row 237 30 (by decide) s31a237u0

theorem s31a238u9 : After 31 238 9 21 :=
  after_end 238 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a238u9)

theorem s31a238u0 : After 31 238 0 30 :=
  after_step 238 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a238u0) s31a238u9

theorem row31a238n1 : Block 31 238 1 :=
  after_row 238 30 (by decide) s31a238u0

theorem row31a237n2 : Block 31 237 2 :=
  @merge 31 237 1 1 row31a237n1 row31a238n1

theorem row31a236n3 : Block 31 236 3 :=
  @merge 31 236 1 2 row31a236n1 row31a237n2

theorem row31a234n5 : Block 31 234 5 :=
  @merge 31 234 2 3 row31a234n2 row31a236n3

theorem row31a230n9 : Block 31 230 9 :=
  @merge 31 230 4 5 row31a230n4 row31a234n5

theorem row31a221n18 : Block 31 221 18 :=
  @merge 31 221 9 9 row31a221n9 row31a230n9

theorem row31a204n35 : Block 31 204 35 :=
  @merge 31 204 17 18 row31a204n17 row31a221n18

theorem s31a239u9 : After 31 239 9 21 :=
  after_end 239 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a239u9)

theorem s31a239u0 : After 31 239 0 30 :=
  after_step 239 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a239u0) s31a239u9

theorem row31a239n1 : Block 31 239 1 :=
  after_row 239 30 (by decide) s31a239u0

theorem s31a240u9 : After 31 240 9 21 :=
  after_end 240 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a240u9)

theorem s31a240u0 : After 31 240 0 30 :=
  after_step 240 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a240u0) s31a240u9

theorem row31a240n1 : Block 31 240 1 :=
  after_row 240 30 (by decide) s31a240u0

theorem row31a239n2 : Block 31 239 2 :=
  @merge 31 239 1 1 row31a239n1 row31a240n1

theorem s31a241u9 : After 31 241 9 21 :=
  after_end 241 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a241u9)

theorem s31a241u0 : After 31 241 0 30 :=
  after_step 241 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a241u0) s31a241u9

theorem row31a241n1 : Block 31 241 1 :=
  after_row 241 30 (by decide) s31a241u0

theorem s31a242u9 : After 31 242 9 21 :=
  after_end 242 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a242u9)

theorem s31a242u0 : After 31 242 0 30 :=
  after_step 242 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a242u0) s31a242u9

theorem row31a242n1 : Block 31 242 1 :=
  after_row 242 30 (by decide) s31a242u0

theorem row31a241n2 : Block 31 241 2 :=
  @merge 31 241 1 1 row31a241n1 row31a242n1

theorem row31a239n4 : Block 31 239 4 :=
  @merge 31 239 2 2 row31a239n2 row31a241n2

theorem s31a243u9 : After 31 243 9 21 :=
  after_end 243 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a243u9)

theorem s31a243u0 : After 31 243 0 30 :=
  after_step 243 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a243u0) s31a243u9

theorem row31a243n1 : Block 31 243 1 :=
  after_row 243 30 (by decide) s31a243u0

theorem s31a244u9 : After 31 244 9 21 :=
  after_end 244 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a244u9)

theorem s31a244u0 : After 31 244 0 30 :=
  after_step 244 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a244u0) s31a244u9

theorem row31a244n1 : Block 31 244 1 :=
  after_row 244 30 (by decide) s31a244u0

theorem row31a243n2 : Block 31 243 2 :=
  @merge 31 243 1 1 row31a243n1 row31a244n1

theorem s31a245u9 : After 31 245 9 21 :=
  after_end 245 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a245u9)

theorem s31a245u0 : After 31 245 0 30 :=
  after_step 245 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a245u0) s31a245u9

theorem row31a245n1 : Block 31 245 1 :=
  after_row 245 30 (by decide) s31a245u0

theorem s31a246u9 : After 31 246 9 21 :=
  after_end 246 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a246u9)

theorem s31a246u0 : After 31 246 0 30 :=
  after_step 246 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a246u0) s31a246u9

theorem row31a246n1 : Block 31 246 1 :=
  after_row 246 30 (by decide) s31a246u0

theorem row31a245n2 : Block 31 245 2 :=
  @merge 31 245 1 1 row31a245n1 row31a246n1

theorem row31a243n4 : Block 31 243 4 :=
  @merge 31 243 2 2 row31a243n2 row31a245n2

theorem row31a239n8 : Block 31 239 8 :=
  @merge 31 239 4 4 row31a239n4 row31a243n4

theorem s31a247u9 : After 31 247 9 21 :=
  after_end 247 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a247u9)

theorem s31a247u0 : After 31 247 0 30 :=
  after_step 247 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a247u0) s31a247u9

theorem row31a247n1 : Block 31 247 1 :=
  after_row 247 30 (by decide) s31a247u0

theorem s31a248u9 : After 31 248 9 21 :=
  after_end 248 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a248u9)

theorem s31a248u0 : After 31 248 0 30 :=
  after_step 248 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a248u0) s31a248u9

theorem row31a248n1 : Block 31 248 1 :=
  after_row 248 30 (by decide) s31a248u0

theorem row31a247n2 : Block 31 247 2 :=
  @merge 31 247 1 1 row31a247n1 row31a248n1

theorem s31a249u9 : After 31 249 9 21 :=
  after_end 249 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a249u9)

theorem s31a249u0 : After 31 249 0 30 :=
  after_step 249 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a249u0) s31a249u9

theorem row31a249n1 : Block 31 249 1 :=
  after_row 249 30 (by decide) s31a249u0

theorem s31a250u9 : After 31 250 9 21 :=
  after_end 250 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a250u9)

theorem s31a250u0 : After 31 250 0 30 :=
  after_step 250 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a250u0) s31a250u9

theorem row31a250n1 : Block 31 250 1 :=
  after_row 250 30 (by decide) s31a250u0

theorem row31a249n2 : Block 31 249 2 :=
  @merge 31 249 1 1 row31a249n1 row31a250n1

theorem row31a247n4 : Block 31 247 4 :=
  @merge 31 247 2 2 row31a247n2 row31a249n2

theorem s31a251u9 : After 31 251 9 21 :=
  after_end 251 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a251u9)

theorem s31a251u0 : After 31 251 0 30 :=
  after_step 251 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a251u0) s31a251u9

theorem row31a251n1 : Block 31 251 1 :=
  after_row 251 30 (by decide) s31a251u0

theorem s31a252u9 : After 31 252 9 21 :=
  after_end 252 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a252u9)

theorem s31a252u0 : After 31 252 0 30 :=
  after_step 252 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a252u0) s31a252u9

theorem row31a252n1 : Block 31 252 1 :=
  after_row 252 30 (by decide) s31a252u0

theorem row31a251n2 : Block 31 251 2 :=
  @merge 31 251 1 1 row31a251n1 row31a252n1

theorem s31a253u9 : After 31 253 9 21 :=
  after_end 253 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a253u9)

theorem s31a253u0 : After 31 253 0 30 :=
  after_step 253 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a253u0) s31a253u9

theorem row31a253n1 : Block 31 253 1 :=
  after_row 253 30 (by decide) s31a253u0

theorem s31a254u9 : After 31 254 9 21 :=
  after_end 254 9 21 (by decide) (by decide) (Light.liftFew Light.cs31a254u9)

theorem s31a254u0 : After 31 254 0 30 :=
  after_step 254 0 21 8 (by decide) (by decide) (Light.liftEarly Light.cs31a254u0) s31a254u9

theorem row31a254n1 : Block 31 254 1 :=
  after_row 254 30 (by decide) s31a254u0

theorem s31a255u8 : After 31 255 8 22 :=
  after_end 255 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a255u8)

theorem s31a255u0 : After 31 255 0 30 :=
  after_step 255 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a255u0) s31a255u8

theorem row31a255n1 : Block 31 255 1 :=
  after_row 255 30 (by decide) s31a255u0

theorem row31a254n2 : Block 31 254 2 :=
  @merge 31 254 1 1 row31a254n1 row31a255n1

theorem row31a253n3 : Block 31 253 3 :=
  @merge 31 253 1 2 row31a253n1 row31a254n2

theorem row31a251n5 : Block 31 251 5 :=
  @merge 31 251 2 3 row31a251n2 row31a253n3

theorem row31a247n9 : Block 31 247 9 :=
  @merge 31 247 4 5 row31a247n4 row31a251n5

theorem row31a239n17 : Block 31 239 17 :=
  @merge 31 239 8 9 row31a239n8 row31a247n9

theorem s31a256u8 : After 31 256 8 22 :=
  after_end 256 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a256u8)

theorem s31a256u0 : After 31 256 0 30 :=
  after_step 256 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a256u0) s31a256u8

theorem row31a256n1 : Block 31 256 1 :=
  after_row 256 30 (by decide) s31a256u0

theorem s31a257u8 : After 31 257 8 22 :=
  after_end 257 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a257u8)

theorem s31a257u0 : After 31 257 0 30 :=
  after_step 257 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a257u0) s31a257u8

theorem row31a257n1 : Block 31 257 1 :=
  after_row 257 30 (by decide) s31a257u0

theorem row31a256n2 : Block 31 256 2 :=
  @merge 31 256 1 1 row31a256n1 row31a257n1

theorem s31a258u8 : After 31 258 8 22 :=
  after_end 258 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a258u8)

theorem s31a258u0 : After 31 258 0 30 :=
  after_step 258 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a258u0) s31a258u8

theorem row31a258n1 : Block 31 258 1 :=
  after_row 258 30 (by decide) s31a258u0

theorem s31a259u8 : After 31 259 8 22 :=
  after_end 259 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a259u8)

theorem s31a259u0 : After 31 259 0 30 :=
  after_step 259 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a259u0) s31a259u8

theorem row31a259n1 : Block 31 259 1 :=
  after_row 259 30 (by decide) s31a259u0

theorem row31a258n2 : Block 31 258 2 :=
  @merge 31 258 1 1 row31a258n1 row31a259n1

theorem row31a256n4 : Block 31 256 4 :=
  @merge 31 256 2 2 row31a256n2 row31a258n2

theorem s31a260u8 : After 31 260 8 22 :=
  after_end 260 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a260u8)

theorem s31a260u0 : After 31 260 0 30 :=
  after_step 260 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a260u0) s31a260u8

theorem row31a260n1 : Block 31 260 1 :=
  after_row 260 30 (by decide) s31a260u0

theorem s31a261u8 : After 31 261 8 22 :=
  after_end 261 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a261u8)

theorem s31a261u0 : After 31 261 0 30 :=
  after_step 261 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a261u0) s31a261u8

theorem row31a261n1 : Block 31 261 1 :=
  after_row 261 30 (by decide) s31a261u0

theorem row31a260n2 : Block 31 260 2 :=
  @merge 31 260 1 1 row31a260n1 row31a261n1

theorem s31a262u8 : After 31 262 8 22 :=
  after_end 262 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a262u8)

theorem s31a262u0 : After 31 262 0 30 :=
  after_step 262 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a262u0) s31a262u8

theorem row31a262n1 : Block 31 262 1 :=
  after_row 262 30 (by decide) s31a262u0

theorem s31a263u8 : After 31 263 8 22 :=
  after_end 263 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a263u8)

theorem s31a263u0 : After 31 263 0 30 :=
  after_step 263 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a263u0) s31a263u8

theorem row31a263n1 : Block 31 263 1 :=
  after_row 263 30 (by decide) s31a263u0

theorem s31a264u8 : After 31 264 8 22 :=
  after_end 264 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a264u8)

theorem s31a264u0 : After 31 264 0 30 :=
  after_step 264 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a264u0) s31a264u8

theorem row31a264n1 : Block 31 264 1 :=
  after_row 264 30 (by decide) s31a264u0

theorem row31a263n2 : Block 31 263 2 :=
  @merge 31 263 1 1 row31a263n1 row31a264n1

theorem row31a262n3 : Block 31 262 3 :=
  @merge 31 262 1 2 row31a262n1 row31a263n2

theorem row31a260n5 : Block 31 260 5 :=
  @merge 31 260 2 3 row31a260n2 row31a262n3

theorem row31a256n9 : Block 31 256 9 :=
  @merge 31 256 4 5 row31a256n4 row31a260n5

theorem s31a265u8 : After 31 265 8 22 :=
  after_end 265 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a265u8)

theorem s31a265u0 : After 31 265 0 30 :=
  after_step 265 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a265u0) s31a265u8

theorem row31a265n1 : Block 31 265 1 :=
  after_row 265 30 (by decide) s31a265u0

theorem s31a266u8 : After 31 266 8 22 :=
  after_end 266 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a266u8)

theorem s31a266u0 : After 31 266 0 30 :=
  after_step 266 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a266u0) s31a266u8

theorem row31a266n1 : Block 31 266 1 :=
  after_row 266 30 (by decide) s31a266u0

theorem row31a265n2 : Block 31 265 2 :=
  @merge 31 265 1 1 row31a265n1 row31a266n1

theorem s31a267u8 : After 31 267 8 22 :=
  after_end 267 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a267u8)

theorem s31a267u0 : After 31 267 0 30 :=
  after_step 267 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a267u0) s31a267u8

theorem row31a267n1 : Block 31 267 1 :=
  after_row 267 30 (by decide) s31a267u0

theorem s31a268u8 : After 31 268 8 22 :=
  after_end 268 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a268u8)

theorem s31a268u0 : After 31 268 0 30 :=
  after_step 268 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a268u0) s31a268u8

theorem row31a268n1 : Block 31 268 1 :=
  after_row 268 30 (by decide) s31a268u0

theorem row31a267n2 : Block 31 267 2 :=
  @merge 31 267 1 1 row31a267n1 row31a268n1

theorem row31a265n4 : Block 31 265 4 :=
  @merge 31 265 2 2 row31a265n2 row31a267n2

theorem s31a269u8 : After 31 269 8 22 :=
  after_end 269 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a269u8)

theorem s31a269u0 : After 31 269 0 30 :=
  after_step 269 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a269u0) s31a269u8

theorem row31a269n1 : Block 31 269 1 :=
  after_row 269 30 (by decide) s31a269u0

theorem s31a270u8 : After 31 270 8 22 :=
  after_end 270 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a270u8)

theorem s31a270u0 : After 31 270 0 30 :=
  after_step 270 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a270u0) s31a270u8

theorem row31a270n1 : Block 31 270 1 :=
  after_row 270 30 (by decide) s31a270u0

theorem row31a269n2 : Block 31 269 2 :=
  @merge 31 269 1 1 row31a269n1 row31a270n1

theorem s31a271u8 : After 31 271 8 22 :=
  after_end 271 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a271u8)

theorem s31a271u0 : After 31 271 0 30 :=
  after_step 271 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a271u0) s31a271u8

theorem row31a271n1 : Block 31 271 1 :=
  after_row 271 30 (by decide) s31a271u0

theorem s31a272u8 : After 31 272 8 22 :=
  after_end 272 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a272u8)

theorem s31a272u0 : After 31 272 0 30 :=
  after_step 272 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a272u0) s31a272u8

theorem row31a272n1 : Block 31 272 1 :=
  after_row 272 30 (by decide) s31a272u0

theorem s31a273u8 : After 31 273 8 22 :=
  after_end 273 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a273u8)

theorem s31a273u0 : After 31 273 0 30 :=
  after_step 273 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a273u0) s31a273u8

theorem row31a273n1 : Block 31 273 1 :=
  after_row 273 30 (by decide) s31a273u0

theorem row31a272n2 : Block 31 272 2 :=
  @merge 31 272 1 1 row31a272n1 row31a273n1

theorem row31a271n3 : Block 31 271 3 :=
  @merge 31 271 1 2 row31a271n1 row31a272n2

theorem row31a269n5 : Block 31 269 5 :=
  @merge 31 269 2 3 row31a269n2 row31a271n3

theorem row31a265n9 : Block 31 265 9 :=
  @merge 31 265 4 5 row31a265n4 row31a269n5

theorem row31a256n18 : Block 31 256 18 :=
  @merge 31 256 9 9 row31a256n9 row31a265n9

theorem row31a239n35 : Block 31 239 35 :=
  @merge 31 239 17 18 row31a239n17 row31a256n18

theorem s31a274u8 : After 31 274 8 22 :=
  after_end 274 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a274u8)

theorem s31a274u0 : After 31 274 0 30 :=
  after_step 274 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a274u0) s31a274u8

theorem row31a274n1 : Block 31 274 1 :=
  after_row 274 30 (by decide) s31a274u0

theorem s31a275u8 : After 31 275 8 22 :=
  after_end 275 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a275u8)

theorem s31a275u0 : After 31 275 0 30 :=
  after_step 275 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a275u0) s31a275u8

theorem row31a275n1 : Block 31 275 1 :=
  after_row 275 30 (by decide) s31a275u0

theorem row31a274n2 : Block 31 274 2 :=
  @merge 31 274 1 1 row31a274n1 row31a275n1

theorem s31a276u8 : After 31 276 8 22 :=
  after_end 276 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a276u8)

theorem s31a276u0 : After 31 276 0 30 :=
  after_step 276 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a276u0) s31a276u8

theorem row31a276n1 : Block 31 276 1 :=
  after_row 276 30 (by decide) s31a276u0

theorem s31a277u8 : After 31 277 8 22 :=
  after_end 277 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a277u8)

theorem s31a277u0 : After 31 277 0 30 :=
  after_step 277 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a277u0) s31a277u8

theorem row31a277n1 : Block 31 277 1 :=
  after_row 277 30 (by decide) s31a277u0

theorem row31a276n2 : Block 31 276 2 :=
  @merge 31 276 1 1 row31a276n1 row31a277n1

theorem row31a274n4 : Block 31 274 4 :=
  @merge 31 274 2 2 row31a274n2 row31a276n2

theorem s31a278u8 : After 31 278 8 22 :=
  after_end 278 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a278u8)

theorem s31a278u0 : After 31 278 0 30 :=
  after_step 278 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a278u0) s31a278u8

theorem row31a278n1 : Block 31 278 1 :=
  after_row 278 30 (by decide) s31a278u0

theorem s31a279u8 : After 31 279 8 22 :=
  after_end 279 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a279u8)

theorem s31a279u0 : After 31 279 0 30 :=
  after_step 279 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a279u0) s31a279u8

theorem row31a279n1 : Block 31 279 1 :=
  after_row 279 30 (by decide) s31a279u0

theorem row31a278n2 : Block 31 278 2 :=
  @merge 31 278 1 1 row31a278n1 row31a279n1

theorem s31a280u8 : After 31 280 8 22 :=
  after_end 280 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a280u8)

theorem s31a280u0 : After 31 280 0 30 :=
  after_step 280 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a280u0) s31a280u8

theorem row31a280n1 : Block 31 280 1 :=
  after_row 280 30 (by decide) s31a280u0

theorem s31a281u8 : After 31 281 8 22 :=
  after_end 281 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a281u8)

theorem s31a281u0 : After 31 281 0 30 :=
  after_step 281 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a281u0) s31a281u8

theorem row31a281n1 : Block 31 281 1 :=
  after_row 281 30 (by decide) s31a281u0

theorem row31a280n2 : Block 31 280 2 :=
  @merge 31 280 1 1 row31a280n1 row31a281n1

theorem row31a278n4 : Block 31 278 4 :=
  @merge 31 278 2 2 row31a278n2 row31a280n2

theorem row31a274n8 : Block 31 274 8 :=
  @merge 31 274 4 4 row31a274n4 row31a278n4

theorem s31a282u8 : After 31 282 8 22 :=
  after_end 282 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a282u8)

theorem s31a282u0 : After 31 282 0 30 :=
  after_step 282 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a282u0) s31a282u8

theorem row31a282n1 : Block 31 282 1 :=
  after_row 282 30 (by decide) s31a282u0

theorem s31a283u8 : After 31 283 8 22 :=
  after_end 283 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a283u8)

theorem s31a283u0 : After 31 283 0 30 :=
  after_step 283 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a283u0) s31a283u8

theorem row31a283n1 : Block 31 283 1 :=
  after_row 283 30 (by decide) s31a283u0

theorem row31a282n2 : Block 31 282 2 :=
  @merge 31 282 1 1 row31a282n1 row31a283n1

theorem s31a284u8 : After 31 284 8 22 :=
  after_end 284 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a284u8)

theorem s31a284u0 : After 31 284 0 30 :=
  after_step 284 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a284u0) s31a284u8

theorem row31a284n1 : Block 31 284 1 :=
  after_row 284 30 (by decide) s31a284u0

theorem s31a285u8 : After 31 285 8 22 :=
  after_end 285 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a285u8)

theorem s31a285u0 : After 31 285 0 30 :=
  after_step 285 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a285u0) s31a285u8

theorem row31a285n1 : Block 31 285 1 :=
  after_row 285 30 (by decide) s31a285u0

theorem row31a284n2 : Block 31 284 2 :=
  @merge 31 284 1 1 row31a284n1 row31a285n1

theorem row31a282n4 : Block 31 282 4 :=
  @merge 31 282 2 2 row31a282n2 row31a284n2

theorem s31a286u8 : After 31 286 8 22 :=
  after_end 286 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a286u8)

theorem s31a286u0 : After 31 286 0 30 :=
  after_step 286 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a286u0) s31a286u8

theorem row31a286n1 : Block 31 286 1 :=
  after_row 286 30 (by decide) s31a286u0

theorem s31a287u8 : After 31 287 8 22 :=
  after_end 287 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a287u8)

theorem s31a287u0 : After 31 287 0 30 :=
  after_step 287 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a287u0) s31a287u8

theorem row31a287n1 : Block 31 287 1 :=
  after_row 287 30 (by decide) s31a287u0

theorem row31a286n2 : Block 31 286 2 :=
  @merge 31 286 1 1 row31a286n1 row31a287n1

theorem s31a288u8 : After 31 288 8 22 :=
  after_end 288 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a288u8)

theorem s31a288u0 : After 31 288 0 30 :=
  after_step 288 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a288u0) s31a288u8

theorem row31a288n1 : Block 31 288 1 :=
  after_row 288 30 (by decide) s31a288u0

theorem s31a289u8 : After 31 289 8 22 :=
  after_end 289 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a289u8)

theorem s31a289u0 : After 31 289 0 30 :=
  after_step 289 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a289u0) s31a289u8

theorem row31a289n1 : Block 31 289 1 :=
  after_row 289 30 (by decide) s31a289u0

theorem s31a290u8 : After 31 290 8 22 :=
  after_end 290 8 22 (by decide) (by decide) (Light.liftFew Light.cs31a290u8)

theorem s31a290u0 : After 31 290 0 30 :=
  after_step 290 0 22 7 (by decide) (by decide) (Light.liftEarly Light.cs31a290u0) s31a290u8

theorem row31a290n1 : Block 31 290 1 :=
  after_row 290 30 (by decide) s31a290u0

theorem row31a289n2 : Block 31 289 2 :=
  @merge 31 289 1 1 row31a289n1 row31a290n1

theorem row31a288n3 : Block 31 288 3 :=
  @merge 31 288 1 2 row31a288n1 row31a289n2

theorem row31a286n5 : Block 31 286 5 :=
  @merge 31 286 2 3 row31a286n2 row31a288n3

theorem row31a282n9 : Block 31 282 9 :=
  @merge 31 282 4 5 row31a282n4 row31a286n5

theorem row31a274n17 : Block 31 274 17 :=
  @merge 31 274 8 9 row31a274n8 row31a282n9

theorem s31a291u7 : After 31 291 7 23 :=
  after_end 291 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a291u7)

theorem s31a291u0 : After 31 291 0 30 :=
  after_step 291 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a291u0) s31a291u7

theorem row31a291n1 : Block 31 291 1 :=
  after_row 291 30 (by decide) s31a291u0

theorem s31a292u7 : After 31 292 7 23 :=
  after_end 292 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a292u7)

theorem s31a292u0 : After 31 292 0 30 :=
  after_step 292 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a292u0) s31a292u7

theorem row31a292n1 : Block 31 292 1 :=
  after_row 292 30 (by decide) s31a292u0

theorem row31a291n2 : Block 31 291 2 :=
  @merge 31 291 1 1 row31a291n1 row31a292n1

theorem s31a293u7 : After 31 293 7 23 :=
  after_end 293 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a293u7)

theorem s31a293u0 : After 31 293 0 30 :=
  after_step 293 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a293u0) s31a293u7

theorem row31a293n1 : Block 31 293 1 :=
  after_row 293 30 (by decide) s31a293u0

theorem s31a294u7 : After 31 294 7 23 :=
  after_end 294 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a294u7)

theorem s31a294u0 : After 31 294 0 30 :=
  after_step 294 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a294u0) s31a294u7

theorem row31a294n1 : Block 31 294 1 :=
  after_row 294 30 (by decide) s31a294u0

theorem row31a293n2 : Block 31 293 2 :=
  @merge 31 293 1 1 row31a293n1 row31a294n1

theorem row31a291n4 : Block 31 291 4 :=
  @merge 31 291 2 2 row31a291n2 row31a293n2

theorem s31a295u7 : After 31 295 7 23 :=
  after_end 295 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a295u7)

theorem s31a295u0 : After 31 295 0 30 :=
  after_step 295 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a295u0) s31a295u7

theorem row31a295n1 : Block 31 295 1 :=
  after_row 295 30 (by decide) s31a295u0

theorem s31a296u7 : After 31 296 7 23 :=
  after_end 296 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a296u7)

theorem s31a296u0 : After 31 296 0 30 :=
  after_step 296 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a296u0) s31a296u7

theorem row31a296n1 : Block 31 296 1 :=
  after_row 296 30 (by decide) s31a296u0

theorem row31a295n2 : Block 31 295 2 :=
  @merge 31 295 1 1 row31a295n1 row31a296n1

theorem s31a297u7 : After 31 297 7 23 :=
  after_end 297 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a297u7)

theorem s31a297u0 : After 31 297 0 30 :=
  after_step 297 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a297u0) s31a297u7

theorem row31a297n1 : Block 31 297 1 :=
  after_row 297 30 (by decide) s31a297u0

theorem s31a298u7 : After 31 298 7 23 :=
  after_end 298 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a298u7)

theorem s31a298u0 : After 31 298 0 30 :=
  after_step 298 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a298u0) s31a298u7

theorem row31a298n1 : Block 31 298 1 :=
  after_row 298 30 (by decide) s31a298u0

theorem s31a299u7 : After 31 299 7 23 :=
  after_end 299 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a299u7)

theorem s31a299u0 : After 31 299 0 30 :=
  after_step 299 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a299u0) s31a299u7

theorem row31a299n1 : Block 31 299 1 :=
  after_row 299 30 (by decide) s31a299u0

theorem row31a298n2 : Block 31 298 2 :=
  @merge 31 298 1 1 row31a298n1 row31a299n1

theorem row31a297n3 : Block 31 297 3 :=
  @merge 31 297 1 2 row31a297n1 row31a298n2

theorem row31a295n5 : Block 31 295 5 :=
  @merge 31 295 2 3 row31a295n2 row31a297n3

theorem row31a291n9 : Block 31 291 9 :=
  @merge 31 291 4 5 row31a291n4 row31a295n5

theorem s31a300u7 : After 31 300 7 23 :=
  after_end 300 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a300u7)

theorem s31a300u0 : After 31 300 0 30 :=
  after_step 300 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a300u0) s31a300u7

theorem row31a300n1 : Block 31 300 1 :=
  after_row 300 30 (by decide) s31a300u0

theorem s31a301u7 : After 31 301 7 23 :=
  after_end 301 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a301u7)

theorem s31a301u0 : After 31 301 0 30 :=
  after_step 301 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a301u0) s31a301u7

theorem row31a301n1 : Block 31 301 1 :=
  after_row 301 30 (by decide) s31a301u0

theorem row31a300n2 : Block 31 300 2 :=
  @merge 31 300 1 1 row31a300n1 row31a301n1

theorem s31a302u7 : After 31 302 7 23 :=
  after_end 302 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a302u7)

theorem s31a302u0 : After 31 302 0 30 :=
  after_step 302 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a302u0) s31a302u7

theorem row31a302n1 : Block 31 302 1 :=
  after_row 302 30 (by decide) s31a302u0

theorem s31a303u7 : After 31 303 7 23 :=
  after_end 303 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a303u7)

theorem s31a303u0 : After 31 303 0 30 :=
  after_step 303 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a303u0) s31a303u7

theorem row31a303n1 : Block 31 303 1 :=
  after_row 303 30 (by decide) s31a303u0

theorem row31a302n2 : Block 31 302 2 :=
  @merge 31 302 1 1 row31a302n1 row31a303n1

theorem row31a300n4 : Block 31 300 4 :=
  @merge 31 300 2 2 row31a300n2 row31a302n2

theorem s31a304u7 : After 31 304 7 23 :=
  after_end 304 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a304u7)

theorem s31a304u0 : After 31 304 0 30 :=
  after_step 304 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a304u0) s31a304u7

theorem row31a304n1 : Block 31 304 1 :=
  after_row 304 30 (by decide) s31a304u0

theorem s31a305u7 : After 31 305 7 23 :=
  after_end 305 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a305u7)

theorem s31a305u0 : After 31 305 0 30 :=
  after_step 305 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a305u0) s31a305u7

theorem row31a305n1 : Block 31 305 1 :=
  after_row 305 30 (by decide) s31a305u0

theorem row31a304n2 : Block 31 304 2 :=
  @merge 31 304 1 1 row31a304n1 row31a305n1

theorem s31a306u7 : After 31 306 7 23 :=
  after_end 306 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a306u7)

theorem s31a306u0 : After 31 306 0 30 :=
  after_step 306 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a306u0) s31a306u7

theorem row31a306n1 : Block 31 306 1 :=
  after_row 306 30 (by decide) s31a306u0

theorem s31a307u7 : After 31 307 7 23 :=
  after_end 307 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a307u7)

theorem s31a307u0 : After 31 307 0 30 :=
  after_step 307 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a307u0) s31a307u7

theorem row31a307n1 : Block 31 307 1 :=
  after_row 307 30 (by decide) s31a307u0

theorem s31a308u7 : After 31 308 7 23 :=
  after_end 308 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a308u7)

theorem s31a308u0 : After 31 308 0 30 :=
  after_step 308 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a308u0) s31a308u7

theorem row31a308n1 : Block 31 308 1 :=
  after_row 308 30 (by decide) s31a308u0

theorem row31a307n2 : Block 31 307 2 :=
  @merge 31 307 1 1 row31a307n1 row31a308n1

theorem row31a306n3 : Block 31 306 3 :=
  @merge 31 306 1 2 row31a306n1 row31a307n2

theorem row31a304n5 : Block 31 304 5 :=
  @merge 31 304 2 3 row31a304n2 row31a306n3

theorem row31a300n9 : Block 31 300 9 :=
  @merge 31 300 4 5 row31a300n4 row31a304n5

theorem row31a291n18 : Block 31 291 18 :=
  @merge 31 291 9 9 row31a291n9 row31a300n9

theorem row31a274n35 : Block 31 274 35 :=
  @merge 31 274 17 18 row31a274n17 row31a291n18

theorem s31a309u7 : After 31 309 7 23 :=
  after_end 309 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a309u7)

theorem s31a309u0 : After 31 309 0 30 :=
  after_step 309 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a309u0) s31a309u7

theorem row31a309n1 : Block 31 309 1 :=
  after_row 309 30 (by decide) s31a309u0

theorem s31a310u7 : After 31 310 7 23 :=
  after_end 310 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a310u7)

theorem s31a310u0 : After 31 310 0 30 :=
  after_step 310 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a310u0) s31a310u7

theorem row31a310n1 : Block 31 310 1 :=
  after_row 310 30 (by decide) s31a310u0

theorem row31a309n2 : Block 31 309 2 :=
  @merge 31 309 1 1 row31a309n1 row31a310n1

theorem s31a311u7 : After 31 311 7 23 :=
  after_end 311 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a311u7)

theorem s31a311u0 : After 31 311 0 30 :=
  after_step 311 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a311u0) s31a311u7

theorem row31a311n1 : Block 31 311 1 :=
  after_row 311 30 (by decide) s31a311u0

theorem s31a312u7 : After 31 312 7 23 :=
  after_end 312 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a312u7)

theorem s31a312u0 : After 31 312 0 30 :=
  after_step 312 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a312u0) s31a312u7

theorem row31a312n1 : Block 31 312 1 :=
  after_row 312 30 (by decide) s31a312u0

theorem row31a311n2 : Block 31 311 2 :=
  @merge 31 311 1 1 row31a311n1 row31a312n1

theorem row31a309n4 : Block 31 309 4 :=
  @merge 31 309 2 2 row31a309n2 row31a311n2

theorem s31a313u7 : After 31 313 7 23 :=
  after_end 313 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a313u7)

theorem s31a313u0 : After 31 313 0 30 :=
  after_step 313 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a313u0) s31a313u7

theorem row31a313n1 : Block 31 313 1 :=
  after_row 313 30 (by decide) s31a313u0

theorem s31a314u7 : After 31 314 7 23 :=
  after_end 314 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a314u7)

theorem s31a314u0 : After 31 314 0 30 :=
  after_step 314 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a314u0) s31a314u7

theorem row31a314n1 : Block 31 314 1 :=
  after_row 314 30 (by decide) s31a314u0

theorem row31a313n2 : Block 31 313 2 :=
  @merge 31 313 1 1 row31a313n1 row31a314n1

theorem s31a315u7 : After 31 315 7 23 :=
  after_end 315 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a315u7)

theorem s31a315u0 : After 31 315 0 30 :=
  after_step 315 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a315u0) s31a315u7

theorem row31a315n1 : Block 31 315 1 :=
  after_row 315 30 (by decide) s31a315u0

theorem s31a316u7 : After 31 316 7 23 :=
  after_end 316 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a316u7)

theorem s31a316u0 : After 31 316 0 30 :=
  after_step 316 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a316u0) s31a316u7

theorem row31a316n1 : Block 31 316 1 :=
  after_row 316 30 (by decide) s31a316u0

theorem row31a315n2 : Block 31 315 2 :=
  @merge 31 315 1 1 row31a315n1 row31a316n1

theorem row31a313n4 : Block 31 313 4 :=
  @merge 31 313 2 2 row31a313n2 row31a315n2

theorem row31a309n8 : Block 31 309 8 :=
  @merge 31 309 4 4 row31a309n4 row31a313n4

theorem s31a317u7 : After 31 317 7 23 :=
  after_end 317 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a317u7)

theorem s31a317u0 : After 31 317 0 30 :=
  after_step 317 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a317u0) s31a317u7

theorem row31a317n1 : Block 31 317 1 :=
  after_row 317 30 (by decide) s31a317u0

theorem s31a318u7 : After 31 318 7 23 :=
  after_end 318 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a318u7)

theorem s31a318u0 : After 31 318 0 30 :=
  after_step 318 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a318u0) s31a318u7

theorem row31a318n1 : Block 31 318 1 :=
  after_row 318 30 (by decide) s31a318u0

theorem row31a317n2 : Block 31 317 2 :=
  @merge 31 317 1 1 row31a317n1 row31a318n1

theorem s31a319u7 : After 31 319 7 23 :=
  after_end 319 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a319u7)

theorem s31a319u0 : After 31 319 0 30 :=
  after_step 319 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a319u0) s31a319u7

theorem row31a319n1 : Block 31 319 1 :=
  after_row 319 30 (by decide) s31a319u0

theorem s31a320u7 : After 31 320 7 23 :=
  after_end 320 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a320u7)

theorem s31a320u0 : After 31 320 0 30 :=
  after_step 320 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a320u0) s31a320u7

theorem row31a320n1 : Block 31 320 1 :=
  after_row 320 30 (by decide) s31a320u0

theorem row31a319n2 : Block 31 319 2 :=
  @merge 31 319 1 1 row31a319n1 row31a320n1

theorem row31a317n4 : Block 31 317 4 :=
  @merge 31 317 2 2 row31a317n2 row31a319n2

theorem s31a321u7 : After 31 321 7 23 :=
  after_end 321 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a321u7)

theorem s31a321u0 : After 31 321 0 30 :=
  after_step 321 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a321u0) s31a321u7

theorem row31a321n1 : Block 31 321 1 :=
  after_row 321 30 (by decide) s31a321u0

theorem s31a322u7 : After 31 322 7 23 :=
  after_end 322 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a322u7)

theorem s31a322u0 : After 31 322 0 30 :=
  after_step 322 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a322u0) s31a322u7

theorem row31a322n1 : Block 31 322 1 :=
  after_row 322 30 (by decide) s31a322u0

theorem row31a321n2 : Block 31 321 2 :=
  @merge 31 321 1 1 row31a321n1 row31a322n1

theorem s31a323u7 : After 31 323 7 23 :=
  after_end 323 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a323u7)

theorem s31a323u0 : After 31 323 0 30 :=
  after_step 323 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a323u0) s31a323u7

theorem row31a323n1 : Block 31 323 1 :=
  after_row 323 30 (by decide) s31a323u0

theorem s31a324u7 : After 31 324 7 23 :=
  after_end 324 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a324u7)

theorem s31a324u0 : After 31 324 0 30 :=
  after_step 324 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a324u0) s31a324u7

theorem row31a324n1 : Block 31 324 1 :=
  after_row 324 30 (by decide) s31a324u0

theorem s31a325u7 : After 31 325 7 23 :=
  after_end 325 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a325u7)

theorem s31a325u0 : After 31 325 0 30 :=
  after_step 325 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a325u0) s31a325u7

theorem row31a325n1 : Block 31 325 1 :=
  after_row 325 30 (by decide) s31a325u0

theorem row31a324n2 : Block 31 324 2 :=
  @merge 31 324 1 1 row31a324n1 row31a325n1

theorem row31a323n3 : Block 31 323 3 :=
  @merge 31 323 1 2 row31a323n1 row31a324n2

theorem row31a321n5 : Block 31 321 5 :=
  @merge 31 321 2 3 row31a321n2 row31a323n3

theorem row31a317n9 : Block 31 317 9 :=
  @merge 31 317 4 5 row31a317n4 row31a321n5

theorem row31a309n17 : Block 31 309 17 :=
  @merge 31 309 8 9 row31a309n8 row31a317n9

theorem s31a326u7 : After 31 326 7 23 :=
  after_end 326 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a326u7)

theorem s31a326u0 : After 31 326 0 30 :=
  after_step 326 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a326u0) s31a326u7

theorem row31a326n1 : Block 31 326 1 :=
  after_row 326 30 (by decide) s31a326u0

theorem s31a327u7 : After 31 327 7 23 :=
  after_end 327 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a327u7)

theorem s31a327u0 : After 31 327 0 30 :=
  after_step 327 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a327u0) s31a327u7

theorem row31a327n1 : Block 31 327 1 :=
  after_row 327 30 (by decide) s31a327u0

theorem row31a326n2 : Block 31 326 2 :=
  @merge 31 326 1 1 row31a326n1 row31a327n1

theorem s31a328u7 : After 31 328 7 23 :=
  after_end 328 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a328u7)

theorem s31a328u0 : After 31 328 0 30 :=
  after_step 328 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a328u0) s31a328u7

theorem row31a328n1 : Block 31 328 1 :=
  after_row 328 30 (by decide) s31a328u0

theorem s31a329u7 : After 31 329 7 23 :=
  after_end 329 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a329u7)

theorem s31a329u0 : After 31 329 0 30 :=
  after_step 329 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a329u0) s31a329u7

theorem row31a329n1 : Block 31 329 1 :=
  after_row 329 30 (by decide) s31a329u0

theorem row31a328n2 : Block 31 328 2 :=
  @merge 31 328 1 1 row31a328n1 row31a329n1

theorem row31a326n4 : Block 31 326 4 :=
  @merge 31 326 2 2 row31a326n2 row31a328n2

theorem s31a330u7 : After 31 330 7 23 :=
  after_end 330 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a330u7)

theorem s31a330u0 : After 31 330 0 30 :=
  after_step 330 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a330u0) s31a330u7

theorem row31a330n1 : Block 31 330 1 :=
  after_row 330 30 (by decide) s31a330u0

theorem s31a331u7 : After 31 331 7 23 :=
  after_end 331 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a331u7)

theorem s31a331u0 : After 31 331 0 30 :=
  after_step 331 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a331u0) s31a331u7

theorem row31a331n1 : Block 31 331 1 :=
  after_row 331 30 (by decide) s31a331u0

theorem row31a330n2 : Block 31 330 2 :=
  @merge 31 330 1 1 row31a330n1 row31a331n1

theorem s31a332u7 : After 31 332 7 23 :=
  after_end 332 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a332u7)

theorem s31a332u0 : After 31 332 0 30 :=
  after_step 332 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a332u0) s31a332u7

theorem row31a332n1 : Block 31 332 1 :=
  after_row 332 30 (by decide) s31a332u0

theorem s31a333u7 : After 31 333 7 23 :=
  after_end 333 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a333u7)

theorem s31a333u0 : After 31 333 0 30 :=
  after_step 333 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a333u0) s31a333u7

theorem row31a333n1 : Block 31 333 1 :=
  after_row 333 30 (by decide) s31a333u0

theorem s31a334u7 : After 31 334 7 23 :=
  after_end 334 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a334u7)

theorem s31a334u0 : After 31 334 0 30 :=
  after_step 334 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a334u0) s31a334u7

theorem row31a334n1 : Block 31 334 1 :=
  after_row 334 30 (by decide) s31a334u0

theorem row31a333n2 : Block 31 333 2 :=
  @merge 31 333 1 1 row31a333n1 row31a334n1

theorem row31a332n3 : Block 31 332 3 :=
  @merge 31 332 1 2 row31a332n1 row31a333n2

theorem row31a330n5 : Block 31 330 5 :=
  @merge 31 330 2 3 row31a330n2 row31a332n3

theorem row31a326n9 : Block 31 326 9 :=
  @merge 31 326 4 5 row31a326n4 row31a330n5

theorem s31a335u7 : After 31 335 7 23 :=
  after_end 335 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a335u7)

theorem s31a335u0 : After 31 335 0 30 :=
  after_step 335 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a335u0) s31a335u7

theorem row31a335n1 : Block 31 335 1 :=
  after_row 335 30 (by decide) s31a335u0

theorem s31a336u7 : After 31 336 7 23 :=
  after_end 336 7 23 (by decide) (by decide) (Light.liftFew Light.cs31a336u7)

theorem s31a336u0 : After 31 336 0 30 :=
  after_step 336 0 23 6 (by decide) (by decide) (Light.liftEarly Light.cs31a336u0) s31a336u7

theorem row31a336n1 : Block 31 336 1 :=
  after_row 336 30 (by decide) s31a336u0

theorem row31a335n2 : Block 31 335 2 :=
  @merge 31 335 1 1 row31a335n1 row31a336n1

theorem s31a337u14 : After 31 337 14 16 :=
  after_end 337 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a337u14)

theorem s31a337u6 : After 31 337 6 24 :=
  after_step 337 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a337u6) s31a337u14

theorem s31a337u0 : After 31 337 0 30 :=
  after_step 337 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a337u0) s31a337u6

theorem row31a337n1 : Block 31 337 1 :=
  after_row 337 30 (by decide) s31a337u0

theorem s31a338u14 : After 31 338 14 16 :=
  after_end 338 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a338u14)

theorem s31a338u6 : After 31 338 6 24 :=
  after_step 338 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a338u6) s31a338u14

theorem s31a338u0 : After 31 338 0 30 :=
  after_step 338 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a338u0) s31a338u6

theorem row31a338n1 : Block 31 338 1 :=
  after_row 338 30 (by decide) s31a338u0

theorem row31a337n2 : Block 31 337 2 :=
  @merge 31 337 1 1 row31a337n1 row31a338n1

theorem row31a335n4 : Block 31 335 4 :=
  @merge 31 335 2 2 row31a335n2 row31a337n2

theorem s31a339u14 : After 31 339 14 16 :=
  after_end 339 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a339u14)

theorem s31a339u6 : After 31 339 6 24 :=
  after_step 339 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a339u6) s31a339u14

theorem s31a339u0 : After 31 339 0 30 :=
  after_step 339 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a339u0) s31a339u6

theorem row31a339n1 : Block 31 339 1 :=
  after_row 339 30 (by decide) s31a339u0

theorem s31a340u14 : After 31 340 14 16 :=
  after_end 340 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a340u14)

theorem s31a340u6 : After 31 340 6 24 :=
  after_step 340 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a340u6) s31a340u14

theorem s31a340u0 : After 31 340 0 30 :=
  after_step 340 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a340u0) s31a340u6

theorem row31a340n1 : Block 31 340 1 :=
  after_row 340 30 (by decide) s31a340u0

theorem row31a339n2 : Block 31 339 2 :=
  @merge 31 339 1 1 row31a339n1 row31a340n1

theorem s31a341u14 : After 31 341 14 16 :=
  after_end 341 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a341u14)

theorem s31a341u6 : After 31 341 6 24 :=
  after_step 341 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a341u6) s31a341u14

theorem s31a341u0 : After 31 341 0 30 :=
  after_step 341 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a341u0) s31a341u6

theorem row31a341n1 : Block 31 341 1 :=
  after_row 341 30 (by decide) s31a341u0

theorem s31a342u14 : After 31 342 14 16 :=
  after_end 342 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a342u14)

theorem s31a342u6 : After 31 342 6 24 :=
  after_step 342 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a342u6) s31a342u14

theorem s31a342u0 : After 31 342 0 30 :=
  after_step 342 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a342u0) s31a342u6

theorem row31a342n1 : Block 31 342 1 :=
  after_row 342 30 (by decide) s31a342u0

theorem s31a343u14 : After 31 343 14 16 :=
  after_end 343 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a343u14)

theorem s31a343u6 : After 31 343 6 24 :=
  after_step 343 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a343u6) s31a343u14

theorem s31a343u0 : After 31 343 0 30 :=
  after_step 343 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a343u0) s31a343u6

theorem row31a343n1 : Block 31 343 1 :=
  after_row 343 30 (by decide) s31a343u0

theorem row31a342n2 : Block 31 342 2 :=
  @merge 31 342 1 1 row31a342n1 row31a343n1

theorem row31a341n3 : Block 31 341 3 :=
  @merge 31 341 1 2 row31a341n1 row31a342n2

theorem row31a339n5 : Block 31 339 5 :=
  @merge 31 339 2 3 row31a339n2 row31a341n3

theorem row31a335n9 : Block 31 335 9 :=
  @merge 31 335 4 5 row31a335n4 row31a339n5

theorem row31a326n18 : Block 31 326 18 :=
  @merge 31 326 9 9 row31a326n9 row31a335n9

theorem row31a309n35 : Block 31 309 35 :=
  @merge 31 309 17 18 row31a309n17 row31a326n18

theorem s31a344u14 : After 31 344 14 16 :=
  after_end 344 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a344u14)

theorem s31a344u6 : After 31 344 6 24 :=
  after_step 344 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a344u6) s31a344u14

theorem s31a344u0 : After 31 344 0 30 :=
  after_step 344 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a344u0) s31a344u6

theorem row31a344n1 : Block 31 344 1 :=
  after_row 344 30 (by decide) s31a344u0

theorem s31a345u14 : After 31 345 14 16 :=
  after_end 345 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a345u14)

theorem s31a345u6 : After 31 345 6 24 :=
  after_step 345 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a345u6) s31a345u14

theorem s31a345u0 : After 31 345 0 30 :=
  after_step 345 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a345u0) s31a345u6

theorem row31a345n1 : Block 31 345 1 :=
  after_row 345 30 (by decide) s31a345u0

theorem row31a344n2 : Block 31 344 2 :=
  @merge 31 344 1 1 row31a344n1 row31a345n1

theorem s31a346u14 : After 31 346 14 16 :=
  after_end 346 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a346u14)

theorem s31a346u6 : After 31 346 6 24 :=
  after_step 346 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a346u6) s31a346u14

theorem s31a346u0 : After 31 346 0 30 :=
  after_step 346 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a346u0) s31a346u6

theorem row31a346n1 : Block 31 346 1 :=
  after_row 346 30 (by decide) s31a346u0

theorem s31a347u14 : After 31 347 14 16 :=
  after_end 347 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a347u14)

theorem s31a347u6 : After 31 347 6 24 :=
  after_step 347 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a347u6) s31a347u14

theorem s31a347u0 : After 31 347 0 30 :=
  after_step 347 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a347u0) s31a347u6

theorem row31a347n1 : Block 31 347 1 :=
  after_row 347 30 (by decide) s31a347u0

theorem row31a346n2 : Block 31 346 2 :=
  @merge 31 346 1 1 row31a346n1 row31a347n1

theorem row31a344n4 : Block 31 344 4 :=
  @merge 31 344 2 2 row31a344n2 row31a346n2

theorem s31a348u14 : After 31 348 14 16 :=
  after_end 348 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a348u14)

theorem s31a348u6 : After 31 348 6 24 :=
  after_step 348 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a348u6) s31a348u14

theorem s31a348u0 : After 31 348 0 30 :=
  after_step 348 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a348u0) s31a348u6

theorem row31a348n1 : Block 31 348 1 :=
  after_row 348 30 (by decide) s31a348u0

theorem s31a349u14 : After 31 349 14 16 :=
  after_end 349 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a349u14)

theorem s31a349u6 : After 31 349 6 24 :=
  after_step 349 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a349u6) s31a349u14

theorem s31a349u0 : After 31 349 0 30 :=
  after_step 349 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a349u0) s31a349u6

theorem row31a349n1 : Block 31 349 1 :=
  after_row 349 30 (by decide) s31a349u0

theorem row31a348n2 : Block 31 348 2 :=
  @merge 31 348 1 1 row31a348n1 row31a349n1

theorem s31a350u14 : After 31 350 14 16 :=
  after_end 350 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a350u14)

theorem s31a350u6 : After 31 350 6 24 :=
  after_step 350 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a350u6) s31a350u14

theorem s31a350u0 : After 31 350 0 30 :=
  after_step 350 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a350u0) s31a350u6

theorem row31a350n1 : Block 31 350 1 :=
  after_row 350 30 (by decide) s31a350u0

theorem s31a351u14 : After 31 351 14 16 :=
  after_end 351 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a351u14)

theorem s31a351u6 : After 31 351 6 24 :=
  after_step 351 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a351u6) s31a351u14

theorem s31a351u0 : After 31 351 0 30 :=
  after_step 351 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a351u0) s31a351u6

theorem row31a351n1 : Block 31 351 1 :=
  after_row 351 30 (by decide) s31a351u0

theorem row31a350n2 : Block 31 350 2 :=
  @merge 31 350 1 1 row31a350n1 row31a351n1

theorem row31a348n4 : Block 31 348 4 :=
  @merge 31 348 2 2 row31a348n2 row31a350n2

theorem row31a344n8 : Block 31 344 8 :=
  @merge 31 344 4 4 row31a344n4 row31a348n4

theorem s31a352u14 : After 31 352 14 16 :=
  after_end 352 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a352u14)

theorem s31a352u6 : After 31 352 6 24 :=
  after_step 352 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a352u6) s31a352u14

theorem s31a352u0 : After 31 352 0 30 :=
  after_step 352 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a352u0) s31a352u6

theorem row31a352n1 : Block 31 352 1 :=
  after_row 352 30 (by decide) s31a352u0

theorem s31a353u14 : After 31 353 14 16 :=
  after_end 353 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a353u14)

theorem s31a353u6 : After 31 353 6 24 :=
  after_step 353 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a353u6) s31a353u14

theorem s31a353u0 : After 31 353 0 30 :=
  after_step 353 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a353u0) s31a353u6

theorem row31a353n1 : Block 31 353 1 :=
  after_row 353 30 (by decide) s31a353u0

theorem row31a352n2 : Block 31 352 2 :=
  @merge 31 352 1 1 row31a352n1 row31a353n1

theorem s31a354u14 : After 31 354 14 16 :=
  after_end 354 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a354u14)

theorem s31a354u6 : After 31 354 6 24 :=
  after_step 354 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a354u6) s31a354u14

theorem s31a354u0 : After 31 354 0 30 :=
  after_step 354 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a354u0) s31a354u6

theorem row31a354n1 : Block 31 354 1 :=
  after_row 354 30 (by decide) s31a354u0

theorem s31a355u14 : After 31 355 14 16 :=
  after_end 355 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a355u14)

theorem s31a355u6 : After 31 355 6 24 :=
  after_step 355 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a355u6) s31a355u14

theorem s31a355u0 : After 31 355 0 30 :=
  after_step 355 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a355u0) s31a355u6

theorem row31a355n1 : Block 31 355 1 :=
  after_row 355 30 (by decide) s31a355u0

theorem row31a354n2 : Block 31 354 2 :=
  @merge 31 354 1 1 row31a354n1 row31a355n1

theorem row31a352n4 : Block 31 352 4 :=
  @merge 31 352 2 2 row31a352n2 row31a354n2

theorem s31a356u14 : After 31 356 14 16 :=
  after_end 356 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a356u14)

theorem s31a356u6 : After 31 356 6 24 :=
  after_step 356 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a356u6) s31a356u14

theorem s31a356u0 : After 31 356 0 30 :=
  after_step 356 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a356u0) s31a356u6

theorem row31a356n1 : Block 31 356 1 :=
  after_row 356 30 (by decide) s31a356u0

theorem s31a357u14 : After 31 357 14 16 :=
  after_end 357 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a357u14)

theorem s31a357u6 : After 31 357 6 24 :=
  after_step 357 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a357u6) s31a357u14

theorem s31a357u0 : After 31 357 0 30 :=
  after_step 357 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a357u0) s31a357u6

theorem row31a357n1 : Block 31 357 1 :=
  after_row 357 30 (by decide) s31a357u0

theorem row31a356n2 : Block 31 356 2 :=
  @merge 31 356 1 1 row31a356n1 row31a357n1

theorem s31a358u14 : After 31 358 14 16 :=
  after_end 358 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a358u14)

theorem s31a358u6 : After 31 358 6 24 :=
  after_step 358 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a358u6) s31a358u14

theorem s31a358u0 : After 31 358 0 30 :=
  after_step 358 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a358u0) s31a358u6

theorem row31a358n1 : Block 31 358 1 :=
  after_row 358 30 (by decide) s31a358u0

theorem s31a359u14 : After 31 359 14 16 :=
  after_end 359 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a359u14)

theorem s31a359u6 : After 31 359 6 24 :=
  after_step 359 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a359u6) s31a359u14

theorem s31a359u0 : After 31 359 0 30 :=
  after_step 359 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a359u0) s31a359u6

theorem row31a359n1 : Block 31 359 1 :=
  after_row 359 30 (by decide) s31a359u0

theorem s31a360u14 : After 31 360 14 16 :=
  after_end 360 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a360u14)

theorem s31a360u6 : After 31 360 6 24 :=
  after_step 360 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a360u6) s31a360u14

theorem s31a360u0 : After 31 360 0 30 :=
  after_step 360 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a360u0) s31a360u6

theorem row31a360n1 : Block 31 360 1 :=
  after_row 360 30 (by decide) s31a360u0

theorem row31a359n2 : Block 31 359 2 :=
  @merge 31 359 1 1 row31a359n1 row31a360n1

theorem row31a358n3 : Block 31 358 3 :=
  @merge 31 358 1 2 row31a358n1 row31a359n2

theorem row31a356n5 : Block 31 356 5 :=
  @merge 31 356 2 3 row31a356n2 row31a358n3

theorem row31a352n9 : Block 31 352 9 :=
  @merge 31 352 4 5 row31a352n4 row31a356n5

theorem row31a344n17 : Block 31 344 17 :=
  @merge 31 344 8 9 row31a344n8 row31a352n9

theorem s31a361u14 : After 31 361 14 16 :=
  after_end 361 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a361u14)

theorem s31a361u6 : After 31 361 6 24 :=
  after_step 361 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a361u6) s31a361u14

theorem s31a361u0 : After 31 361 0 30 :=
  after_step 361 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a361u0) s31a361u6

theorem row31a361n1 : Block 31 361 1 :=
  after_row 361 30 (by decide) s31a361u0

theorem s31a362u14 : After 31 362 14 16 :=
  after_end 362 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a362u14)

theorem s31a362u6 : After 31 362 6 24 :=
  after_step 362 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a362u6) s31a362u14

theorem s31a362u0 : After 31 362 0 30 :=
  after_step 362 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a362u0) s31a362u6

theorem row31a362n1 : Block 31 362 1 :=
  after_row 362 30 (by decide) s31a362u0

theorem row31a361n2 : Block 31 361 2 :=
  @merge 31 361 1 1 row31a361n1 row31a362n1

theorem s31a363u14 : After 31 363 14 16 :=
  after_end 363 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a363u14)

theorem s31a363u6 : After 31 363 6 24 :=
  after_step 363 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a363u6) s31a363u14

theorem s31a363u0 : After 31 363 0 30 :=
  after_step 363 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a363u0) s31a363u6

theorem row31a363n1 : Block 31 363 1 :=
  after_row 363 30 (by decide) s31a363u0

theorem s31a364u14 : After 31 364 14 16 :=
  after_end 364 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a364u14)

theorem s31a364u6 : After 31 364 6 24 :=
  after_step 364 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a364u6) s31a364u14

theorem s31a364u0 : After 31 364 0 30 :=
  after_step 364 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a364u0) s31a364u6

theorem row31a364n1 : Block 31 364 1 :=
  after_row 364 30 (by decide) s31a364u0

theorem row31a363n2 : Block 31 363 2 :=
  @merge 31 363 1 1 row31a363n1 row31a364n1

theorem row31a361n4 : Block 31 361 4 :=
  @merge 31 361 2 2 row31a361n2 row31a363n2

theorem s31a365u14 : After 31 365 14 16 :=
  after_end 365 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a365u14)

theorem s31a365u6 : After 31 365 6 24 :=
  after_step 365 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a365u6) s31a365u14

theorem s31a365u0 : After 31 365 0 30 :=
  after_step 365 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a365u0) s31a365u6

theorem row31a365n1 : Block 31 365 1 :=
  after_row 365 30 (by decide) s31a365u0

theorem s31a366u14 : After 31 366 14 16 :=
  after_end 366 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a366u14)

theorem s31a366u6 : After 31 366 6 24 :=
  after_step 366 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a366u6) s31a366u14

theorem s31a366u0 : After 31 366 0 30 :=
  after_step 366 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a366u0) s31a366u6

theorem row31a366n1 : Block 31 366 1 :=
  after_row 366 30 (by decide) s31a366u0

theorem row31a365n2 : Block 31 365 2 :=
  @merge 31 365 1 1 row31a365n1 row31a366n1

theorem s31a367u14 : After 31 367 14 16 :=
  after_end 367 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a367u14)

theorem s31a367u6 : After 31 367 6 24 :=
  after_step 367 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a367u6) s31a367u14

theorem s31a367u0 : After 31 367 0 30 :=
  after_step 367 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a367u0) s31a367u6

theorem row31a367n1 : Block 31 367 1 :=
  after_row 367 30 (by decide) s31a367u0

theorem s31a368u14 : After 31 368 14 16 :=
  after_end 368 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a368u14)

theorem s31a368u6 : After 31 368 6 24 :=
  after_step 368 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a368u6) s31a368u14

theorem s31a368u0 : After 31 368 0 30 :=
  after_step 368 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a368u0) s31a368u6

theorem row31a368n1 : Block 31 368 1 :=
  after_row 368 30 (by decide) s31a368u0

theorem s31a369u14 : After 31 369 14 16 :=
  after_end 369 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a369u14)

theorem s31a369u6 : After 31 369 6 24 :=
  after_step 369 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a369u6) s31a369u14

theorem s31a369u0 : After 31 369 0 30 :=
  after_step 369 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a369u0) s31a369u6

theorem row31a369n1 : Block 31 369 1 :=
  after_row 369 30 (by decide) s31a369u0

theorem row31a368n2 : Block 31 368 2 :=
  @merge 31 368 1 1 row31a368n1 row31a369n1

theorem row31a367n3 : Block 31 367 3 :=
  @merge 31 367 1 2 row31a367n1 row31a368n2

theorem row31a365n5 : Block 31 365 5 :=
  @merge 31 365 2 3 row31a365n2 row31a367n3

theorem row31a361n9 : Block 31 361 9 :=
  @merge 31 361 4 5 row31a361n4 row31a365n5

theorem s31a370u14 : After 31 370 14 16 :=
  after_end 370 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a370u14)

theorem s31a370u6 : After 31 370 6 24 :=
  after_step 370 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a370u6) s31a370u14

theorem s31a370u0 : After 31 370 0 30 :=
  after_step 370 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a370u0) s31a370u6

theorem row31a370n1 : Block 31 370 1 :=
  after_row 370 30 (by decide) s31a370u0

theorem s31a371u14 : After 31 371 14 16 :=
  after_end 371 14 16 (by decide) (by decide) (Light.liftFew Light.cs31a371u14)

theorem s31a371u6 : After 31 371 6 24 :=
  after_step 371 6 16 7 (by decide) (by decide) (Light.liftEarly Light.cs31a371u6) s31a371u14

theorem s31a371u0 : After 31 371 0 30 :=
  after_step 371 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a371u0) s31a371u6

theorem row31a371n1 : Block 31 371 1 :=
  after_row 371 30 (by decide) s31a371u0

theorem row31a370n2 : Block 31 370 2 :=
  @merge 31 370 1 1 row31a370n1 row31a371n1

theorem s31a372u13 : After 31 372 13 17 :=
  after_end 372 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a372u13)

theorem s31a372u6 : After 31 372 6 24 :=
  after_step 372 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a372u6) s31a372u13

theorem s31a372u0 : After 31 372 0 30 :=
  after_step 372 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a372u0) s31a372u6

theorem row31a372n1 : Block 31 372 1 :=
  after_row 372 30 (by decide) s31a372u0

theorem s31a373u13 : After 31 373 13 17 :=
  after_end 373 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a373u13)

theorem s31a373u6 : After 31 373 6 24 :=
  after_step 373 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a373u6) s31a373u13

theorem s31a373u0 : After 31 373 0 30 :=
  after_step 373 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a373u0) s31a373u6

theorem row31a373n1 : Block 31 373 1 :=
  after_row 373 30 (by decide) s31a373u0

theorem row31a372n2 : Block 31 372 2 :=
  @merge 31 372 1 1 row31a372n1 row31a373n1

theorem row31a370n4 : Block 31 370 4 :=
  @merge 31 370 2 2 row31a370n2 row31a372n2

theorem s31a374u13 : After 31 374 13 17 :=
  after_end 374 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a374u13)

theorem s31a374u6 : After 31 374 6 24 :=
  after_step 374 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a374u6) s31a374u13

theorem s31a374u0 : After 31 374 0 30 :=
  after_step 374 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a374u0) s31a374u6

theorem row31a374n1 : Block 31 374 1 :=
  after_row 374 30 (by decide) s31a374u0

theorem s31a375u13 : After 31 375 13 17 :=
  after_end 375 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a375u13)

theorem s31a375u6 : After 31 375 6 24 :=
  after_step 375 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a375u6) s31a375u13

theorem s31a375u0 : After 31 375 0 30 :=
  after_step 375 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a375u0) s31a375u6

theorem row31a375n1 : Block 31 375 1 :=
  after_row 375 30 (by decide) s31a375u0

theorem row31a374n2 : Block 31 374 2 :=
  @merge 31 374 1 1 row31a374n1 row31a375n1

theorem s31a376u13 : After 31 376 13 17 :=
  after_end 376 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a376u13)

theorem s31a376u6 : After 31 376 6 24 :=
  after_step 376 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a376u6) s31a376u13

theorem s31a376u0 : After 31 376 0 30 :=
  after_step 376 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a376u0) s31a376u6

theorem row31a376n1 : Block 31 376 1 :=
  after_row 376 30 (by decide) s31a376u0

theorem s31a377u13 : After 31 377 13 17 :=
  after_end 377 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a377u13)

theorem s31a377u6 : After 31 377 6 24 :=
  after_step 377 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a377u6) s31a377u13

theorem s31a377u0 : After 31 377 0 30 :=
  after_step 377 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a377u0) s31a377u6

theorem row31a377n1 : Block 31 377 1 :=
  after_row 377 30 (by decide) s31a377u0

theorem s31a378u13 : After 31 378 13 17 :=
  after_end 378 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a378u13)

theorem s31a378u6 : After 31 378 6 24 :=
  after_step 378 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a378u6) s31a378u13

theorem s31a378u0 : After 31 378 0 30 :=
  after_step 378 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a378u0) s31a378u6

theorem row31a378n1 : Block 31 378 1 :=
  after_row 378 30 (by decide) s31a378u0

theorem row31a377n2 : Block 31 377 2 :=
  @merge 31 377 1 1 row31a377n1 row31a378n1

theorem row31a376n3 : Block 31 376 3 :=
  @merge 31 376 1 2 row31a376n1 row31a377n2

theorem row31a374n5 : Block 31 374 5 :=
  @merge 31 374 2 3 row31a374n2 row31a376n3

theorem row31a370n9 : Block 31 370 9 :=
  @merge 31 370 4 5 row31a370n4 row31a374n5

theorem row31a361n18 : Block 31 361 18 :=
  @merge 31 361 9 9 row31a361n9 row31a370n9

theorem row31a344n35 : Block 31 344 35 :=
  @merge 31 344 17 18 row31a344n17 row31a361n18

theorem s31a379u13 : After 31 379 13 17 :=
  after_end 379 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a379u13)

theorem s31a379u6 : After 31 379 6 24 :=
  after_step 379 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a379u6) s31a379u13

theorem s31a379u0 : After 31 379 0 30 :=
  after_step 379 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a379u0) s31a379u6

theorem row31a379n1 : Block 31 379 1 :=
  after_row 379 30 (by decide) s31a379u0

theorem s31a380u13 : After 31 380 13 17 :=
  after_end 380 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a380u13)

theorem s31a380u6 : After 31 380 6 24 :=
  after_step 380 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a380u6) s31a380u13

theorem s31a380u0 : After 31 380 0 30 :=
  after_step 380 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a380u0) s31a380u6

theorem row31a380n1 : Block 31 380 1 :=
  after_row 380 30 (by decide) s31a380u0

theorem row31a379n2 : Block 31 379 2 :=
  @merge 31 379 1 1 row31a379n1 row31a380n1

theorem s31a381u13 : After 31 381 13 17 :=
  after_end 381 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a381u13)

theorem s31a381u6 : After 31 381 6 24 :=
  after_step 381 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a381u6) s31a381u13

theorem s31a381u0 : After 31 381 0 30 :=
  after_step 381 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a381u0) s31a381u6

theorem row31a381n1 : Block 31 381 1 :=
  after_row 381 30 (by decide) s31a381u0

theorem s31a382u13 : After 31 382 13 17 :=
  after_end 382 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a382u13)

theorem s31a382u6 : After 31 382 6 24 :=
  after_step 382 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a382u6) s31a382u13

theorem s31a382u0 : After 31 382 0 30 :=
  after_step 382 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a382u0) s31a382u6

theorem row31a382n1 : Block 31 382 1 :=
  after_row 382 30 (by decide) s31a382u0

theorem row31a381n2 : Block 31 381 2 :=
  @merge 31 381 1 1 row31a381n1 row31a382n1

theorem row31a379n4 : Block 31 379 4 :=
  @merge 31 379 2 2 row31a379n2 row31a381n2

theorem s31a383u13 : After 31 383 13 17 :=
  after_end 383 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a383u13)

theorem s31a383u6 : After 31 383 6 24 :=
  after_step 383 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a383u6) s31a383u13

theorem s31a383u0 : After 31 383 0 30 :=
  after_step 383 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a383u0) s31a383u6

theorem row31a383n1 : Block 31 383 1 :=
  after_row 383 30 (by decide) s31a383u0

theorem s31a384u13 : After 31 384 13 17 :=
  after_end 384 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a384u13)

theorem s31a384u6 : After 31 384 6 24 :=
  after_step 384 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a384u6) s31a384u13

theorem s31a384u0 : After 31 384 0 30 :=
  after_step 384 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a384u0) s31a384u6

theorem row31a384n1 : Block 31 384 1 :=
  after_row 384 30 (by decide) s31a384u0

theorem row31a383n2 : Block 31 383 2 :=
  @merge 31 383 1 1 row31a383n1 row31a384n1

theorem s31a385u13 : After 31 385 13 17 :=
  after_end 385 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a385u13)

theorem s31a385u6 : After 31 385 6 24 :=
  after_step 385 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a385u6) s31a385u13

theorem s31a385u0 : After 31 385 0 30 :=
  after_step 385 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a385u0) s31a385u6

theorem row31a385n1 : Block 31 385 1 :=
  after_row 385 30 (by decide) s31a385u0

theorem s31a386u13 : After 31 386 13 17 :=
  after_end 386 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a386u13)

theorem s31a386u6 : After 31 386 6 24 :=
  after_step 386 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a386u6) s31a386u13

theorem s31a386u0 : After 31 386 0 30 :=
  after_step 386 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a386u0) s31a386u6

theorem row31a386n1 : Block 31 386 1 :=
  after_row 386 30 (by decide) s31a386u0

theorem row31a385n2 : Block 31 385 2 :=
  @merge 31 385 1 1 row31a385n1 row31a386n1

theorem row31a383n4 : Block 31 383 4 :=
  @merge 31 383 2 2 row31a383n2 row31a385n2

theorem row31a379n8 : Block 31 379 8 :=
  @merge 31 379 4 4 row31a379n4 row31a383n4

theorem s31a387u13 : After 31 387 13 17 :=
  after_end 387 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a387u13)

theorem s31a387u6 : After 31 387 6 24 :=
  after_step 387 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a387u6) s31a387u13

theorem s31a387u0 : After 31 387 0 30 :=
  after_step 387 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a387u0) s31a387u6

theorem row31a387n1 : Block 31 387 1 :=
  after_row 387 30 (by decide) s31a387u0

theorem s31a388u13 : After 31 388 13 17 :=
  after_end 388 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a388u13)

theorem s31a388u6 : After 31 388 6 24 :=
  after_step 388 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a388u6) s31a388u13

theorem s31a388u0 : After 31 388 0 30 :=
  after_step 388 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a388u0) s31a388u6

theorem row31a388n1 : Block 31 388 1 :=
  after_row 388 30 (by decide) s31a388u0

theorem row31a387n2 : Block 31 387 2 :=
  @merge 31 387 1 1 row31a387n1 row31a388n1

theorem s31a389u13 : After 31 389 13 17 :=
  after_end 389 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a389u13)

theorem s31a389u6 : After 31 389 6 24 :=
  after_step 389 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a389u6) s31a389u13

theorem s31a389u0 : After 31 389 0 30 :=
  after_step 389 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a389u0) s31a389u6

theorem row31a389n1 : Block 31 389 1 :=
  after_row 389 30 (by decide) s31a389u0

theorem s31a390u13 : After 31 390 13 17 :=
  after_end 390 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a390u13)

theorem s31a390u6 : After 31 390 6 24 :=
  after_step 390 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a390u6) s31a390u13

theorem s31a390u0 : After 31 390 0 30 :=
  after_step 390 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a390u0) s31a390u6

theorem row31a390n1 : Block 31 390 1 :=
  after_row 390 30 (by decide) s31a390u0

theorem row31a389n2 : Block 31 389 2 :=
  @merge 31 389 1 1 row31a389n1 row31a390n1

theorem row31a387n4 : Block 31 387 4 :=
  @merge 31 387 2 2 row31a387n2 row31a389n2

theorem s31a391u13 : After 31 391 13 17 :=
  after_end 391 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a391u13)

theorem s31a391u6 : After 31 391 6 24 :=
  after_step 391 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a391u6) s31a391u13

theorem s31a391u0 : After 31 391 0 30 :=
  after_step 391 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a391u0) s31a391u6

theorem row31a391n1 : Block 31 391 1 :=
  after_row 391 30 (by decide) s31a391u0

theorem s31a392u13 : After 31 392 13 17 :=
  after_end 392 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a392u13)

theorem s31a392u6 : After 31 392 6 24 :=
  after_step 392 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a392u6) s31a392u13

theorem s31a392u0 : After 31 392 0 30 :=
  after_step 392 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a392u0) s31a392u6

theorem row31a392n1 : Block 31 392 1 :=
  after_row 392 30 (by decide) s31a392u0

theorem row31a391n2 : Block 31 391 2 :=
  @merge 31 391 1 1 row31a391n1 row31a392n1

theorem s31a393u13 : After 31 393 13 17 :=
  after_end 393 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a393u13)

theorem s31a393u6 : After 31 393 6 24 :=
  after_step 393 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a393u6) s31a393u13

theorem s31a393u0 : After 31 393 0 30 :=
  after_step 393 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a393u0) s31a393u6

theorem row31a393n1 : Block 31 393 1 :=
  after_row 393 30 (by decide) s31a393u0

theorem s31a394u13 : After 31 394 13 17 :=
  after_end 394 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a394u13)

theorem s31a394u6 : After 31 394 6 24 :=
  after_step 394 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a394u6) s31a394u13

theorem s31a394u0 : After 31 394 0 30 :=
  after_step 394 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a394u0) s31a394u6

theorem row31a394n1 : Block 31 394 1 :=
  after_row 394 30 (by decide) s31a394u0

theorem s31a395u13 : After 31 395 13 17 :=
  after_end 395 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a395u13)

theorem s31a395u6 : After 31 395 6 24 :=
  after_step 395 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a395u6) s31a395u13

theorem s31a395u0 : After 31 395 0 30 :=
  after_step 395 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a395u0) s31a395u6

theorem row31a395n1 : Block 31 395 1 :=
  after_row 395 30 (by decide) s31a395u0

theorem row31a394n2 : Block 31 394 2 :=
  @merge 31 394 1 1 row31a394n1 row31a395n1

theorem row31a393n3 : Block 31 393 3 :=
  @merge 31 393 1 2 row31a393n1 row31a394n2

theorem row31a391n5 : Block 31 391 5 :=
  @merge 31 391 2 3 row31a391n2 row31a393n3

theorem row31a387n9 : Block 31 387 9 :=
  @merge 31 387 4 5 row31a387n4 row31a391n5

theorem row31a379n17 : Block 31 379 17 :=
  @merge 31 379 8 9 row31a379n8 row31a387n9

theorem s31a396u13 : After 31 396 13 17 :=
  after_end 396 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a396u13)

theorem s31a396u6 : After 31 396 6 24 :=
  after_step 396 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a396u6) s31a396u13

theorem s31a396u0 : After 31 396 0 30 :=
  after_step 396 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a396u0) s31a396u6

theorem row31a396n1 : Block 31 396 1 :=
  after_row 396 30 (by decide) s31a396u0

theorem s31a397u13 : After 31 397 13 17 :=
  after_end 397 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a397u13)

theorem s31a397u6 : After 31 397 6 24 :=
  after_step 397 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a397u6) s31a397u13

theorem s31a397u0 : After 31 397 0 30 :=
  after_step 397 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a397u0) s31a397u6

theorem row31a397n1 : Block 31 397 1 :=
  after_row 397 30 (by decide) s31a397u0

theorem row31a396n2 : Block 31 396 2 :=
  @merge 31 396 1 1 row31a396n1 row31a397n1

theorem s31a398u13 : After 31 398 13 17 :=
  after_end 398 13 17 (by decide) (by decide) (Light.liftFew Light.cs31a398u13)

theorem s31a398u6 : After 31 398 6 24 :=
  after_step 398 6 17 6 (by decide) (by decide) (Light.liftEarly Light.cs31a398u6) s31a398u13

theorem s31a398u0 : After 31 398 0 30 :=
  after_step 398 0 24 5 (by decide) (by decide) (Light.liftEarly Light.cs31a398u0) s31a398u6

theorem row31a398n1 : Block 31 398 1 :=
  after_row 398 30 (by decide) s31a398u0

theorem s31a399u12 : After 31 399 12 18 :=
  after_end 399 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a399u12)

theorem s31a399u5 : After 31 399 5 25 :=
  after_step 399 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a399u5) s31a399u12

theorem s31a399u0 : After 31 399 0 30 :=
  after_step 399 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a399u0) s31a399u5

theorem row31a399n1 : Block 31 399 1 :=
  after_row 399 30 (by decide) s31a399u0

theorem row31a398n2 : Block 31 398 2 :=
  @merge 31 398 1 1 row31a398n1 row31a399n1

theorem row31a396n4 : Block 31 396 4 :=
  @merge 31 396 2 2 row31a396n2 row31a398n2

theorem s31a400u12 : After 31 400 12 18 :=
  after_end 400 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a400u12)

theorem s31a400u5 : After 31 400 5 25 :=
  after_step 400 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a400u5) s31a400u12

theorem s31a400u0 : After 31 400 0 30 :=
  after_step 400 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a400u0) s31a400u5

theorem row31a400n1 : Block 31 400 1 :=
  after_row 400 30 (by decide) s31a400u0

theorem s31a401u12 : After 31 401 12 18 :=
  after_end 401 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a401u12)

theorem s31a401u5 : After 31 401 5 25 :=
  after_step 401 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a401u5) s31a401u12

theorem s31a401u0 : After 31 401 0 30 :=
  after_step 401 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a401u0) s31a401u5

theorem row31a401n1 : Block 31 401 1 :=
  after_row 401 30 (by decide) s31a401u0

theorem row31a400n2 : Block 31 400 2 :=
  @merge 31 400 1 1 row31a400n1 row31a401n1

theorem s31a402u12 : After 31 402 12 18 :=
  after_end 402 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a402u12)

theorem s31a402u5 : After 31 402 5 25 :=
  after_step 402 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a402u5) s31a402u12

theorem s31a402u0 : After 31 402 0 30 :=
  after_step 402 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a402u0) s31a402u5

theorem row31a402n1 : Block 31 402 1 :=
  after_row 402 30 (by decide) s31a402u0

theorem s31a403u12 : After 31 403 12 18 :=
  after_end 403 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a403u12)

theorem s31a403u5 : After 31 403 5 25 :=
  after_step 403 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a403u5) s31a403u12

theorem s31a403u0 : After 31 403 0 30 :=
  after_step 403 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a403u0) s31a403u5

theorem row31a403n1 : Block 31 403 1 :=
  after_row 403 30 (by decide) s31a403u0

theorem s31a404u12 : After 31 404 12 18 :=
  after_end 404 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a404u12)

theorem s31a404u5 : After 31 404 5 25 :=
  after_step 404 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a404u5) s31a404u12

theorem s31a404u0 : After 31 404 0 30 :=
  after_step 404 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a404u0) s31a404u5

theorem row31a404n1 : Block 31 404 1 :=
  after_row 404 30 (by decide) s31a404u0

theorem row31a403n2 : Block 31 403 2 :=
  @merge 31 403 1 1 row31a403n1 row31a404n1

theorem row31a402n3 : Block 31 402 3 :=
  @merge 31 402 1 2 row31a402n1 row31a403n2

theorem row31a400n5 : Block 31 400 5 :=
  @merge 31 400 2 3 row31a400n2 row31a402n3

theorem row31a396n9 : Block 31 396 9 :=
  @merge 31 396 4 5 row31a396n4 row31a400n5

theorem s31a405u12 : After 31 405 12 18 :=
  after_end 405 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a405u12)

theorem s31a405u5 : After 31 405 5 25 :=
  after_step 405 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a405u5) s31a405u12

theorem s31a405u0 : After 31 405 0 30 :=
  after_step 405 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a405u0) s31a405u5

theorem row31a405n1 : Block 31 405 1 :=
  after_row 405 30 (by decide) s31a405u0

theorem s31a406u12 : After 31 406 12 18 :=
  after_end 406 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a406u12)

theorem s31a406u5 : After 31 406 5 25 :=
  after_step 406 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a406u5) s31a406u12

theorem s31a406u0 : After 31 406 0 30 :=
  after_step 406 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a406u0) s31a406u5

theorem row31a406n1 : Block 31 406 1 :=
  after_row 406 30 (by decide) s31a406u0

theorem row31a405n2 : Block 31 405 2 :=
  @merge 31 405 1 1 row31a405n1 row31a406n1

theorem s31a407u12 : After 31 407 12 18 :=
  after_end 407 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a407u12)

theorem s31a407u5 : After 31 407 5 25 :=
  after_step 407 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a407u5) s31a407u12

theorem s31a407u0 : After 31 407 0 30 :=
  after_step 407 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a407u0) s31a407u5

theorem row31a407n1 : Block 31 407 1 :=
  after_row 407 30 (by decide) s31a407u0

theorem s31a408u12 : After 31 408 12 18 :=
  after_end 408 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a408u12)

theorem s31a408u5 : After 31 408 5 25 :=
  after_step 408 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a408u5) s31a408u12

theorem s31a408u0 : After 31 408 0 30 :=
  after_step 408 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a408u0) s31a408u5

theorem row31a408n1 : Block 31 408 1 :=
  after_row 408 30 (by decide) s31a408u0

theorem row31a407n2 : Block 31 407 2 :=
  @merge 31 407 1 1 row31a407n1 row31a408n1

theorem row31a405n4 : Block 31 405 4 :=
  @merge 31 405 2 2 row31a405n2 row31a407n2

theorem s31a409u12 : After 31 409 12 18 :=
  after_end 409 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a409u12)

theorem s31a409u5 : After 31 409 5 25 :=
  after_step 409 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a409u5) s31a409u12

theorem s31a409u0 : After 31 409 0 30 :=
  after_step 409 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a409u0) s31a409u5

theorem row31a409n1 : Block 31 409 1 :=
  after_row 409 30 (by decide) s31a409u0

theorem s31a410u12 : After 31 410 12 18 :=
  after_end 410 12 18 (by decide) (by decide) (Light.liftFew Light.cs31a410u12)

theorem s31a410u5 : After 31 410 5 25 :=
  after_step 410 5 18 6 (by decide) (by decide) (Light.liftEarly Light.cs31a410u5) s31a410u12

theorem s31a410u0 : After 31 410 0 30 :=
  after_step 410 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a410u0) s31a410u5

theorem row31a410n1 : Block 31 410 1 :=
  after_row 410 30 (by decide) s31a410u0

theorem row31a409n2 : Block 31 409 2 :=
  @merge 31 409 1 1 row31a409n1 row31a410n1

theorem s31a411u11 : After 31 411 11 19 :=
  after_end 411 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a411u11)

theorem s31a411u5 : After 31 411 5 25 :=
  after_step 411 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a411u5) s31a411u11

theorem s31a411u0 : After 31 411 0 30 :=
  after_step 411 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a411u0) s31a411u5

theorem row31a411n1 : Block 31 411 1 :=
  after_row 411 30 (by decide) s31a411u0

theorem s31a412u11 : After 31 412 11 19 :=
  after_end 412 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a412u11)

theorem s31a412u5 : After 31 412 5 25 :=
  after_step 412 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a412u5) s31a412u11

theorem s31a412u0 : After 31 412 0 30 :=
  after_step 412 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a412u0) s31a412u5

theorem row31a412n1 : Block 31 412 1 :=
  after_row 412 30 (by decide) s31a412u0

theorem s31a413u11 : After 31 413 11 19 :=
  after_end 413 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a413u11)

theorem s31a413u5 : After 31 413 5 25 :=
  after_step 413 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a413u5) s31a413u11

theorem s31a413u0 : After 31 413 0 30 :=
  after_step 413 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a413u0) s31a413u5

theorem row31a413n1 : Block 31 413 1 :=
  after_row 413 30 (by decide) s31a413u0

theorem row31a412n2 : Block 31 412 2 :=
  @merge 31 412 1 1 row31a412n1 row31a413n1

theorem row31a411n3 : Block 31 411 3 :=
  @merge 31 411 1 2 row31a411n1 row31a412n2

theorem row31a409n5 : Block 31 409 5 :=
  @merge 31 409 2 3 row31a409n2 row31a411n3

theorem row31a405n9 : Block 31 405 9 :=
  @merge 31 405 4 5 row31a405n4 row31a409n5

theorem row31a396n18 : Block 31 396 18 :=
  @merge 31 396 9 9 row31a396n9 row31a405n9

theorem row31a379n35 : Block 31 379 35 :=
  @merge 31 379 17 18 row31a379n17 row31a396n18

theorem s31a414u11 : After 31 414 11 19 :=
  after_end 414 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a414u11)

theorem s31a414u5 : After 31 414 5 25 :=
  after_step 414 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a414u5) s31a414u11

theorem s31a414u0 : After 31 414 0 30 :=
  after_step 414 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a414u0) s31a414u5

theorem row31a414n1 : Block 31 414 1 :=
  after_row 414 30 (by decide) s31a414u0

theorem s31a415u11 : After 31 415 11 19 :=
  after_end 415 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a415u11)

theorem s31a415u5 : After 31 415 5 25 :=
  after_step 415 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a415u5) s31a415u11

theorem s31a415u0 : After 31 415 0 30 :=
  after_step 415 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a415u0) s31a415u5

theorem row31a415n1 : Block 31 415 1 :=
  after_row 415 30 (by decide) s31a415u0

theorem row31a414n2 : Block 31 414 2 :=
  @merge 31 414 1 1 row31a414n1 row31a415n1

theorem s31a416u11 : After 31 416 11 19 :=
  after_end 416 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a416u11)

theorem s31a416u5 : After 31 416 5 25 :=
  after_step 416 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a416u5) s31a416u11

theorem s31a416u0 : After 31 416 0 30 :=
  after_step 416 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a416u0) s31a416u5

theorem row31a416n1 : Block 31 416 1 :=
  after_row 416 30 (by decide) s31a416u0

theorem s31a417u11 : After 31 417 11 19 :=
  after_end 417 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a417u11)

theorem s31a417u5 : After 31 417 5 25 :=
  after_step 417 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a417u5) s31a417u11

theorem s31a417u0 : After 31 417 0 30 :=
  after_step 417 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a417u0) s31a417u5

theorem row31a417n1 : Block 31 417 1 :=
  after_row 417 30 (by decide) s31a417u0

theorem s31a418u11 : After 31 418 11 19 :=
  after_end 418 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a418u11)

theorem s31a418u5 : After 31 418 5 25 :=
  after_step 418 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a418u5) s31a418u11

theorem s31a418u0 : After 31 418 0 30 :=
  after_step 418 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a418u0) s31a418u5

theorem row31a418n1 : Block 31 418 1 :=
  after_row 418 30 (by decide) s31a418u0

theorem row31a417n2 : Block 31 417 2 :=
  @merge 31 417 1 1 row31a417n1 row31a418n1

theorem row31a416n3 : Block 31 416 3 :=
  @merge 31 416 1 2 row31a416n1 row31a417n2

theorem row31a414n5 : Block 31 414 5 :=
  @merge 31 414 2 3 row31a414n2 row31a416n3

theorem s31a419u11 : After 31 419 11 19 :=
  after_end 419 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a419u11)

theorem s31a419u5 : After 31 419 5 25 :=
  after_step 419 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a419u5) s31a419u11

theorem s31a419u0 : After 31 419 0 30 :=
  after_step 419 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a419u0) s31a419u5

theorem row31a419n1 : Block 31 419 1 :=
  after_row 419 30 (by decide) s31a419u0

theorem s31a420u11 : After 31 420 11 19 :=
  after_end 420 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a420u11)

theorem s31a420u5 : After 31 420 5 25 :=
  after_step 420 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a420u5) s31a420u11

theorem s31a420u0 : After 31 420 0 30 :=
  after_step 420 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a420u0) s31a420u5

theorem row31a420n1 : Block 31 420 1 :=
  after_row 420 30 (by decide) s31a420u0

theorem row31a419n2 : Block 31 419 2 :=
  @merge 31 419 1 1 row31a419n1 row31a420n1

theorem s31a421u11 : After 31 421 11 19 :=
  after_end 421 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a421u11)

theorem s31a421u5 : After 31 421 5 25 :=
  after_step 421 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a421u5) s31a421u11

theorem s31a421u0 : After 31 421 0 30 :=
  after_step 421 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a421u0) s31a421u5

theorem row31a421n1 : Block 31 421 1 :=
  after_row 421 30 (by decide) s31a421u0

theorem s31a422u11 : After 31 422 11 19 :=
  after_end 422 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a422u11)

theorem s31a422u5 : After 31 422 5 25 :=
  after_step 422 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a422u5) s31a422u11

theorem s31a422u0 : After 31 422 0 30 :=
  after_step 422 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a422u0) s31a422u5

theorem row31a422n1 : Block 31 422 1 :=
  after_row 422 30 (by decide) s31a422u0

theorem s31a423u11 : After 31 423 11 19 :=
  after_end 423 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a423u11)

theorem s31a423u5 : After 31 423 5 25 :=
  after_step 423 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a423u5) s31a423u11

theorem s31a423u0 : After 31 423 0 30 :=
  after_step 423 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a423u0) s31a423u5

theorem row31a423n1 : Block 31 423 1 :=
  after_row 423 30 (by decide) s31a423u0

theorem row31a422n2 : Block 31 422 2 :=
  @merge 31 422 1 1 row31a422n1 row31a423n1

theorem row31a421n3 : Block 31 421 3 :=
  @merge 31 421 1 2 row31a421n1 row31a422n2

theorem row31a419n5 : Block 31 419 5 :=
  @merge 31 419 2 3 row31a419n2 row31a421n3

theorem row31a414n10 : Block 31 414 10 :=
  @merge 31 414 5 5 row31a414n5 row31a419n5

theorem s31a424u11 : After 31 424 11 19 :=
  after_end 424 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a424u11)

theorem s31a424u5 : After 31 424 5 25 :=
  after_step 424 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a424u5) s31a424u11

theorem s31a424u0 : After 31 424 0 30 :=
  after_step 424 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a424u0) s31a424u5

theorem row31a424n1 : Block 31 424 1 :=
  after_row 424 30 (by decide) s31a424u0

theorem s31a425u11 : After 31 425 11 19 :=
  after_end 425 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a425u11)

theorem s31a425u5 : After 31 425 5 25 :=
  after_step 425 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a425u5) s31a425u11

theorem s31a425u0 : After 31 425 0 30 :=
  after_step 425 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a425u0) s31a425u5

theorem row31a425n1 : Block 31 425 1 :=
  after_row 425 30 (by decide) s31a425u0

theorem row31a424n2 : Block 31 424 2 :=
  @merge 31 424 1 1 row31a424n1 row31a425n1

theorem s31a426u11 : After 31 426 11 19 :=
  after_end 426 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a426u11)

theorem s31a426u5 : After 31 426 5 25 :=
  after_step 426 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a426u5) s31a426u11

theorem s31a426u0 : After 31 426 0 30 :=
  after_step 426 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a426u0) s31a426u5

theorem row31a426n1 : Block 31 426 1 :=
  after_row 426 30 (by decide) s31a426u0

theorem s31a427u11 : After 31 427 11 19 :=
  after_end 427 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a427u11)

theorem s31a427u5 : After 31 427 5 25 :=
  after_step 427 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a427u5) s31a427u11

theorem s31a427u0 : After 31 427 0 30 :=
  after_step 427 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a427u0) s31a427u5

theorem row31a427n1 : Block 31 427 1 :=
  after_row 427 30 (by decide) s31a427u0

theorem s31a428u11 : After 31 428 11 19 :=
  after_end 428 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a428u11)

theorem s31a428u5 : After 31 428 5 25 :=
  after_step 428 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a428u5) s31a428u11

theorem s31a428u0 : After 31 428 0 30 :=
  after_step 428 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a428u0) s31a428u5

theorem row31a428n1 : Block 31 428 1 :=
  after_row 428 30 (by decide) s31a428u0

theorem row31a427n2 : Block 31 427 2 :=
  @merge 31 427 1 1 row31a427n1 row31a428n1

theorem row31a426n3 : Block 31 426 3 :=
  @merge 31 426 1 2 row31a426n1 row31a427n2

theorem row31a424n5 : Block 31 424 5 :=
  @merge 31 424 2 3 row31a424n2 row31a426n3

theorem s31a429u11 : After 31 429 11 19 :=
  after_end 429 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a429u11)

theorem s31a429u5 : After 31 429 5 25 :=
  after_step 429 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a429u5) s31a429u11

theorem s31a429u0 : After 31 429 0 30 :=
  after_step 429 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a429u0) s31a429u5

theorem row31a429n1 : Block 31 429 1 :=
  after_row 429 30 (by decide) s31a429u0

theorem s31a430u11 : After 31 430 11 19 :=
  after_end 430 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a430u11)

theorem s31a430u5 : After 31 430 5 25 :=
  after_step 430 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a430u5) s31a430u11

theorem s31a430u0 : After 31 430 0 30 :=
  after_step 430 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a430u0) s31a430u5

theorem row31a430n1 : Block 31 430 1 :=
  after_row 430 30 (by decide) s31a430u0

theorem s31a431u11 : After 31 431 11 19 :=
  after_end 431 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a431u11)

theorem s31a431u5 : After 31 431 5 25 :=
  after_step 431 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a431u5) s31a431u11

theorem s31a431u0 : After 31 431 0 30 :=
  after_step 431 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a431u0) s31a431u5

theorem row31a431n1 : Block 31 431 1 :=
  after_row 431 30 (by decide) s31a431u0

theorem row31a430n2 : Block 31 430 2 :=
  @merge 31 430 1 1 row31a430n1 row31a431n1

theorem row31a429n3 : Block 31 429 3 :=
  @merge 31 429 1 2 row31a429n1 row31a430n2

theorem s31a432u11 : After 31 432 11 19 :=
  after_end 432 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a432u11)

theorem s31a432u5 : After 31 432 5 25 :=
  after_step 432 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a432u5) s31a432u11

theorem s31a432u0 : After 31 432 0 30 :=
  after_step 432 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a432u0) s31a432u5

theorem row31a432n1 : Block 31 432 1 :=
  after_row 432 30 (by decide) s31a432u0

theorem s31a433u11 : After 31 433 11 19 :=
  after_end 433 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a433u11)

theorem s31a433u5 : After 31 433 5 25 :=
  after_step 433 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a433u5) s31a433u11

theorem s31a433u0 : After 31 433 0 30 :=
  after_step 433 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a433u0) s31a433u5

theorem row31a433n1 : Block 31 433 1 :=
  after_row 433 30 (by decide) s31a433u0

theorem s31a434u11 : After 31 434 11 19 :=
  after_end 434 11 19 (by decide) (by decide) (Light.liftFew Light.cs31a434u11)

theorem s31a434u5 : After 31 434 5 25 :=
  after_step 434 5 19 5 (by decide) (by decide) (Light.liftEarly Light.cs31a434u5) s31a434u11

theorem s31a434u0 : After 31 434 0 30 :=
  after_step 434 0 25 4 (by decide) (by decide) (Light.liftEarly Light.cs31a434u0) s31a434u5

theorem row31a434n1 : Block 31 434 1 :=
  after_row 434 30 (by decide) s31a434u0

theorem row31a433n2 : Block 31 433 2 :=
  @merge 31 433 1 1 row31a433n1 row31a434n1

theorem row31a432n3 : Block 31 432 3 :=
  @merge 31 432 1 2 row31a432n1 row31a433n2

theorem row31a429n6 : Block 31 429 6 :=
  @merge 31 429 3 3 row31a429n3 row31a432n3

theorem row31a424n11 : Block 31 424 11 :=
  @merge 31 424 5 6 row31a424n5 row31a429n6

theorem row31a414n21 : Block 31 414 21 :=
  @merge 31 414 10 11 row31a414n10 row31a424n11

theorem row31a64n70 : Block 31 64 70 :=
  @merge 31 64 35 35 row31a64n35 row31a99n35

theorem row31a169n70 : Block 31 169 70 :=
  @merge 31 169 35 35 row31a169n35 row31a204n35

theorem row31a134n105 : Block 31 134 105 :=
  @merge 31 134 35 70 row31a134n35 row31a169n70

theorem row31a64n175 : Block 31 64 175 :=
  @merge 31 64 70 105 row31a64n70 row31a134n105

theorem row31a274n70 : Block 31 274 70 :=
  @merge 31 274 35 35 row31a274n35 row31a309n35

theorem row31a239n105 : Block 31 239 105 :=
  @merge 31 239 35 70 row31a239n35 row31a274n70

theorem row31a379n56 : Block 31 379 56 :=
  @merge 31 379 35 21 row31a379n35 row31a414n21

theorem row31a344n91 : Block 31 344 91 :=
  @merge 31 344 35 56 row31a344n35 row31a379n56

theorem row31a239n196 : Block 31 239 196 :=
  @merge 31 239 105 91 row31a239n105 row31a344n91

theorem row31a64n371 : Block 31 64 371 :=
  @merge 31 64 175 196 row31a64n175 row31a239n196

end PathPeriods.SearchBatch
