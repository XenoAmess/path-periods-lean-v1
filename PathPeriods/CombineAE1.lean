module

public import PathPeriods.LightProof
public import PathPeriods.DataM30A62N35
public import PathPeriods.DataM30A97N35
public import PathPeriods.DataM30A132N35
public import PathPeriods.DataM30A167N35
public import PathPeriods.DataM30A202N35
public import PathPeriods.DataM30A237N35
public import PathPeriods.DataM30A272N35
public import PathPeriods.DataM30A307N35
public import PathPeriods.DataM30A342N35
public import PathPeriods.DataM30A377N35
public import PathPeriods.DataM30A412N9

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s30a62u0 : After 30 62 0 29 :=
  after_end 62 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a62u0)

theorem row30a62n1 : Block 30 62 1 :=
  after_row 62 29 (by decide) s30a62u0

theorem s30a63u0 : After 30 63 0 29 :=
  after_end 63 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a63u0)

theorem row30a63n1 : Block 30 63 1 :=
  after_row 63 29 (by decide) s30a63u0

theorem row30a62n2 : Block 30 62 2 :=
  @merge 30 62 1 1 row30a62n1 row30a63n1

theorem s30a64u0 : After 30 64 0 29 :=
  after_end 64 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a64u0)

theorem row30a64n1 : Block 30 64 1 :=
  after_row 64 29 (by decide) s30a64u0

theorem s30a65u0 : After 30 65 0 29 :=
  after_end 65 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a65u0)

theorem row30a65n1 : Block 30 65 1 :=
  after_row 65 29 (by decide) s30a65u0

theorem row30a64n2 : Block 30 64 2 :=
  @merge 30 64 1 1 row30a64n1 row30a65n1

theorem row30a62n4 : Block 30 62 4 :=
  @merge 30 62 2 2 row30a62n2 row30a64n2

theorem s30a66u0 : After 30 66 0 29 :=
  after_end 66 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a66u0)

theorem row30a66n1 : Block 30 66 1 :=
  after_row 66 29 (by decide) s30a66u0

theorem s30a67u0 : After 30 67 0 29 :=
  after_end 67 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a67u0)

theorem row30a67n1 : Block 30 67 1 :=
  after_row 67 29 (by decide) s30a67u0

theorem row30a66n2 : Block 30 66 2 :=
  @merge 30 66 1 1 row30a66n1 row30a67n1

theorem s30a68u0 : After 30 68 0 29 :=
  after_end 68 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a68u0)

theorem row30a68n1 : Block 30 68 1 :=
  after_row 68 29 (by decide) s30a68u0

theorem s30a69u0 : After 30 69 0 29 :=
  after_end 69 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a69u0)

theorem row30a69n1 : Block 30 69 1 :=
  after_row 69 29 (by decide) s30a69u0

theorem row30a68n2 : Block 30 68 2 :=
  @merge 30 68 1 1 row30a68n1 row30a69n1

theorem row30a66n4 : Block 30 66 4 :=
  @merge 30 66 2 2 row30a66n2 row30a68n2

theorem row30a62n8 : Block 30 62 8 :=
  @merge 30 62 4 4 row30a62n4 row30a66n4

theorem s30a70u0 : After 30 70 0 29 :=
  after_end 70 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a70u0)

theorem row30a70n1 : Block 30 70 1 :=
  after_row 70 29 (by decide) s30a70u0

theorem s30a71u0 : After 30 71 0 29 :=
  after_end 71 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a71u0)

theorem row30a71n1 : Block 30 71 1 :=
  after_row 71 29 (by decide) s30a71u0

theorem row30a70n2 : Block 30 70 2 :=
  @merge 30 70 1 1 row30a70n1 row30a71n1

theorem s30a72u0 : After 30 72 0 29 :=
  after_end 72 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a72u0)

theorem row30a72n1 : Block 30 72 1 :=
  after_row 72 29 (by decide) s30a72u0

theorem s30a73u0 : After 30 73 0 29 :=
  after_end 73 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a73u0)

theorem row30a73n1 : Block 30 73 1 :=
  after_row 73 29 (by decide) s30a73u0

theorem row30a72n2 : Block 30 72 2 :=
  @merge 30 72 1 1 row30a72n1 row30a73n1

theorem row30a70n4 : Block 30 70 4 :=
  @merge 30 70 2 2 row30a70n2 row30a72n2

theorem s30a74u0 : After 30 74 0 29 :=
  after_end 74 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a74u0)

theorem row30a74n1 : Block 30 74 1 :=
  after_row 74 29 (by decide) s30a74u0

theorem s30a75u0 : After 30 75 0 29 :=
  after_end 75 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a75u0)

theorem row30a75n1 : Block 30 75 1 :=
  after_row 75 29 (by decide) s30a75u0

theorem row30a74n2 : Block 30 74 2 :=
  @merge 30 74 1 1 row30a74n1 row30a75n1

theorem s30a76u0 : After 30 76 0 29 :=
  after_end 76 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a76u0)

theorem row30a76n1 : Block 30 76 1 :=
  after_row 76 29 (by decide) s30a76u0

theorem s30a77u0 : After 30 77 0 29 :=
  after_end 77 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a77u0)

theorem row30a77n1 : Block 30 77 1 :=
  after_row 77 29 (by decide) s30a77u0

theorem s30a78u0 : After 30 78 0 29 :=
  after_end 78 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a78u0)

theorem row30a78n1 : Block 30 78 1 :=
  after_row 78 29 (by decide) s30a78u0

theorem row30a77n2 : Block 30 77 2 :=
  @merge 30 77 1 1 row30a77n1 row30a78n1

theorem row30a76n3 : Block 30 76 3 :=
  @merge 30 76 1 2 row30a76n1 row30a77n2

theorem row30a74n5 : Block 30 74 5 :=
  @merge 30 74 2 3 row30a74n2 row30a76n3

theorem row30a70n9 : Block 30 70 9 :=
  @merge 30 70 4 5 row30a70n4 row30a74n5

theorem row30a62n17 : Block 30 62 17 :=
  @merge 30 62 8 9 row30a62n8 row30a70n9

theorem s30a79u0 : After 30 79 0 29 :=
  after_end 79 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a79u0)

theorem row30a79n1 : Block 30 79 1 :=
  after_row 79 29 (by decide) s30a79u0

theorem s30a80u0 : After 30 80 0 29 :=
  after_end 80 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a80u0)

theorem row30a80n1 : Block 30 80 1 :=
  after_row 80 29 (by decide) s30a80u0

theorem row30a79n2 : Block 30 79 2 :=
  @merge 30 79 1 1 row30a79n1 row30a80n1

theorem s30a81u0 : After 30 81 0 29 :=
  after_end 81 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a81u0)

theorem row30a81n1 : Block 30 81 1 :=
  after_row 81 29 (by decide) s30a81u0

theorem s30a82u0 : After 30 82 0 29 :=
  after_end 82 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a82u0)

theorem row30a82n1 : Block 30 82 1 :=
  after_row 82 29 (by decide) s30a82u0

theorem row30a81n2 : Block 30 81 2 :=
  @merge 30 81 1 1 row30a81n1 row30a82n1

theorem row30a79n4 : Block 30 79 4 :=
  @merge 30 79 2 2 row30a79n2 row30a81n2

theorem s30a83u0 : After 30 83 0 29 :=
  after_end 83 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a83u0)

theorem row30a83n1 : Block 30 83 1 :=
  after_row 83 29 (by decide) s30a83u0

theorem s30a84u0 : After 30 84 0 29 :=
  after_end 84 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a84u0)

theorem row30a84n1 : Block 30 84 1 :=
  after_row 84 29 (by decide) s30a84u0

theorem row30a83n2 : Block 30 83 2 :=
  @merge 30 83 1 1 row30a83n1 row30a84n1

theorem s30a85u0 : After 30 85 0 29 :=
  after_end 85 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a85u0)

theorem row30a85n1 : Block 30 85 1 :=
  after_row 85 29 (by decide) s30a85u0

theorem s30a86u0 : After 30 86 0 29 :=
  after_end 86 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a86u0)

theorem row30a86n1 : Block 30 86 1 :=
  after_row 86 29 (by decide) s30a86u0

theorem s30a87u0 : After 30 87 0 29 :=
  after_end 87 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a87u0)

theorem row30a87n1 : Block 30 87 1 :=
  after_row 87 29 (by decide) s30a87u0

theorem row30a86n2 : Block 30 86 2 :=
  @merge 30 86 1 1 row30a86n1 row30a87n1

theorem row30a85n3 : Block 30 85 3 :=
  @merge 30 85 1 2 row30a85n1 row30a86n2

theorem row30a83n5 : Block 30 83 5 :=
  @merge 30 83 2 3 row30a83n2 row30a85n3

theorem row30a79n9 : Block 30 79 9 :=
  @merge 30 79 4 5 row30a79n4 row30a83n5

theorem s30a88u0 : After 30 88 0 29 :=
  after_end 88 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a88u0)

theorem row30a88n1 : Block 30 88 1 :=
  after_row 88 29 (by decide) s30a88u0

theorem s30a89u0 : After 30 89 0 29 :=
  after_end 89 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a89u0)

theorem row30a89n1 : Block 30 89 1 :=
  after_row 89 29 (by decide) s30a89u0

theorem row30a88n2 : Block 30 88 2 :=
  @merge 30 88 1 1 row30a88n1 row30a89n1

theorem s30a90u0 : After 30 90 0 29 :=
  after_end 90 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a90u0)

theorem row30a90n1 : Block 30 90 1 :=
  after_row 90 29 (by decide) s30a90u0

theorem s30a91u0 : After 30 91 0 29 :=
  after_end 91 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a91u0)

theorem row30a91n1 : Block 30 91 1 :=
  after_row 91 29 (by decide) s30a91u0

theorem row30a90n2 : Block 30 90 2 :=
  @merge 30 90 1 1 row30a90n1 row30a91n1

theorem row30a88n4 : Block 30 88 4 :=
  @merge 30 88 2 2 row30a88n2 row30a90n2

theorem s30a92u0 : After 30 92 0 29 :=
  after_end 92 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a92u0)

theorem row30a92n1 : Block 30 92 1 :=
  after_row 92 29 (by decide) s30a92u0

theorem s30a93u0 : After 30 93 0 29 :=
  after_end 93 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a93u0)

theorem row30a93n1 : Block 30 93 1 :=
  after_row 93 29 (by decide) s30a93u0

theorem row30a92n2 : Block 30 92 2 :=
  @merge 30 92 1 1 row30a92n1 row30a93n1

theorem s30a94u0 : After 30 94 0 29 :=
  after_end 94 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a94u0)

theorem row30a94n1 : Block 30 94 1 :=
  after_row 94 29 (by decide) s30a94u0

theorem s30a95u0 : After 30 95 0 29 :=
  after_end 95 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a95u0)

theorem row30a95n1 : Block 30 95 1 :=
  after_row 95 29 (by decide) s30a95u0

theorem s30a96u0 : After 30 96 0 29 :=
  after_end 96 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a96u0)

theorem row30a96n1 : Block 30 96 1 :=
  after_row 96 29 (by decide) s30a96u0

theorem row30a95n2 : Block 30 95 2 :=
  @merge 30 95 1 1 row30a95n1 row30a96n1

theorem row30a94n3 : Block 30 94 3 :=
  @merge 30 94 1 2 row30a94n1 row30a95n2

theorem row30a92n5 : Block 30 92 5 :=
  @merge 30 92 2 3 row30a92n2 row30a94n3

theorem row30a88n9 : Block 30 88 9 :=
  @merge 30 88 4 5 row30a88n4 row30a92n5

theorem row30a79n18 : Block 30 79 18 :=
  @merge 30 79 9 9 row30a79n9 row30a88n9

theorem row30a62n35 : Block 30 62 35 :=
  @merge 30 62 17 18 row30a62n17 row30a79n18

theorem s30a97u0 : After 30 97 0 29 :=
  after_end 97 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a97u0)

theorem row30a97n1 : Block 30 97 1 :=
  after_row 97 29 (by decide) s30a97u0

theorem s30a98u0 : After 30 98 0 29 :=
  after_end 98 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a98u0)

theorem row30a98n1 : Block 30 98 1 :=
  after_row 98 29 (by decide) s30a98u0

theorem row30a97n2 : Block 30 97 2 :=
  @merge 30 97 1 1 row30a97n1 row30a98n1

theorem s30a99u0 : After 30 99 0 29 :=
  after_end 99 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a99u0)

theorem row30a99n1 : Block 30 99 1 :=
  after_row 99 29 (by decide) s30a99u0

theorem s30a100u0 : After 30 100 0 29 :=
  after_end 100 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a100u0)

theorem row30a100n1 : Block 30 100 1 :=
  after_row 100 29 (by decide) s30a100u0

theorem row30a99n2 : Block 30 99 2 :=
  @merge 30 99 1 1 row30a99n1 row30a100n1

theorem row30a97n4 : Block 30 97 4 :=
  @merge 30 97 2 2 row30a97n2 row30a99n2

theorem s30a101u0 : After 30 101 0 29 :=
  after_end 101 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a101u0)

theorem row30a101n1 : Block 30 101 1 :=
  after_row 101 29 (by decide) s30a101u0

theorem s30a102u0 : After 30 102 0 29 :=
  after_end 102 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a102u0)

theorem row30a102n1 : Block 30 102 1 :=
  after_row 102 29 (by decide) s30a102u0

theorem row30a101n2 : Block 30 101 2 :=
  @merge 30 101 1 1 row30a101n1 row30a102n1

theorem s30a103u0 : After 30 103 0 29 :=
  after_end 103 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a103u0)

theorem row30a103n1 : Block 30 103 1 :=
  after_row 103 29 (by decide) s30a103u0

theorem s30a104u0 : After 30 104 0 29 :=
  after_end 104 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a104u0)

theorem row30a104n1 : Block 30 104 1 :=
  after_row 104 29 (by decide) s30a104u0

theorem row30a103n2 : Block 30 103 2 :=
  @merge 30 103 1 1 row30a103n1 row30a104n1

theorem row30a101n4 : Block 30 101 4 :=
  @merge 30 101 2 2 row30a101n2 row30a103n2

theorem row30a97n8 : Block 30 97 8 :=
  @merge 30 97 4 4 row30a97n4 row30a101n4

theorem s30a105u0 : After 30 105 0 29 :=
  after_end 105 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a105u0)

theorem row30a105n1 : Block 30 105 1 :=
  after_row 105 29 (by decide) s30a105u0

theorem s30a106u0 : After 30 106 0 29 :=
  after_end 106 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a106u0)

theorem row30a106n1 : Block 30 106 1 :=
  after_row 106 29 (by decide) s30a106u0

theorem row30a105n2 : Block 30 105 2 :=
  @merge 30 105 1 1 row30a105n1 row30a106n1

theorem s30a107u0 : After 30 107 0 29 :=
  after_end 107 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a107u0)

theorem row30a107n1 : Block 30 107 1 :=
  after_row 107 29 (by decide) s30a107u0

theorem s30a108u0 : After 30 108 0 29 :=
  after_end 108 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a108u0)

theorem row30a108n1 : Block 30 108 1 :=
  after_row 108 29 (by decide) s30a108u0

theorem row30a107n2 : Block 30 107 2 :=
  @merge 30 107 1 1 row30a107n1 row30a108n1

theorem row30a105n4 : Block 30 105 4 :=
  @merge 30 105 2 2 row30a105n2 row30a107n2

theorem s30a109u0 : After 30 109 0 29 :=
  after_end 109 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a109u0)

theorem row30a109n1 : Block 30 109 1 :=
  after_row 109 29 (by decide) s30a109u0

theorem s30a110u0 : After 30 110 0 29 :=
  after_end 110 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a110u0)

theorem row30a110n1 : Block 30 110 1 :=
  after_row 110 29 (by decide) s30a110u0

theorem row30a109n2 : Block 30 109 2 :=
  @merge 30 109 1 1 row30a109n1 row30a110n1

theorem s30a111u0 : After 30 111 0 29 :=
  after_end 111 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a111u0)

theorem row30a111n1 : Block 30 111 1 :=
  after_row 111 29 (by decide) s30a111u0

theorem s30a112u0 : After 30 112 0 29 :=
  after_end 112 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a112u0)

theorem row30a112n1 : Block 30 112 1 :=
  after_row 112 29 (by decide) s30a112u0

theorem s30a113u0 : After 30 113 0 29 :=
  after_end 113 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a113u0)

theorem row30a113n1 : Block 30 113 1 :=
  after_row 113 29 (by decide) s30a113u0

theorem row30a112n2 : Block 30 112 2 :=
  @merge 30 112 1 1 row30a112n1 row30a113n1

theorem row30a111n3 : Block 30 111 3 :=
  @merge 30 111 1 2 row30a111n1 row30a112n2

theorem row30a109n5 : Block 30 109 5 :=
  @merge 30 109 2 3 row30a109n2 row30a111n3

theorem row30a105n9 : Block 30 105 9 :=
  @merge 30 105 4 5 row30a105n4 row30a109n5

theorem row30a97n17 : Block 30 97 17 :=
  @merge 30 97 8 9 row30a97n8 row30a105n9

theorem s30a114u0 : After 30 114 0 29 :=
  after_end 114 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a114u0)

theorem row30a114n1 : Block 30 114 1 :=
  after_row 114 29 (by decide) s30a114u0

theorem s30a115u0 : After 30 115 0 29 :=
  after_end 115 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a115u0)

theorem row30a115n1 : Block 30 115 1 :=
  after_row 115 29 (by decide) s30a115u0

theorem row30a114n2 : Block 30 114 2 :=
  @merge 30 114 1 1 row30a114n1 row30a115n1

theorem s30a116u0 : After 30 116 0 29 :=
  after_end 116 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a116u0)

theorem row30a116n1 : Block 30 116 1 :=
  after_row 116 29 (by decide) s30a116u0

theorem s30a117u0 : After 30 117 0 29 :=
  after_end 117 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a117u0)

theorem row30a117n1 : Block 30 117 1 :=
  after_row 117 29 (by decide) s30a117u0

theorem row30a116n2 : Block 30 116 2 :=
  @merge 30 116 1 1 row30a116n1 row30a117n1

theorem row30a114n4 : Block 30 114 4 :=
  @merge 30 114 2 2 row30a114n2 row30a116n2

theorem s30a118u0 : After 30 118 0 29 :=
  after_end 118 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a118u0)

theorem row30a118n1 : Block 30 118 1 :=
  after_row 118 29 (by decide) s30a118u0

theorem s30a119u0 : After 30 119 0 29 :=
  after_end 119 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a119u0)

theorem row30a119n1 : Block 30 119 1 :=
  after_row 119 29 (by decide) s30a119u0

theorem row30a118n2 : Block 30 118 2 :=
  @merge 30 118 1 1 row30a118n1 row30a119n1

theorem s30a120u0 : After 30 120 0 29 :=
  after_end 120 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a120u0)

theorem row30a120n1 : Block 30 120 1 :=
  after_row 120 29 (by decide) s30a120u0

theorem s30a121u0 : After 30 121 0 29 :=
  after_end 121 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a121u0)

theorem row30a121n1 : Block 30 121 1 :=
  after_row 121 29 (by decide) s30a121u0

theorem s30a122u0 : After 30 122 0 29 :=
  after_end 122 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a122u0)

theorem row30a122n1 : Block 30 122 1 :=
  after_row 122 29 (by decide) s30a122u0

theorem row30a121n2 : Block 30 121 2 :=
  @merge 30 121 1 1 row30a121n1 row30a122n1

theorem row30a120n3 : Block 30 120 3 :=
  @merge 30 120 1 2 row30a120n1 row30a121n2

theorem row30a118n5 : Block 30 118 5 :=
  @merge 30 118 2 3 row30a118n2 row30a120n3

theorem row30a114n9 : Block 30 114 9 :=
  @merge 30 114 4 5 row30a114n4 row30a118n5

theorem s30a123u0 : After 30 123 0 29 :=
  after_end 123 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a123u0)

theorem row30a123n1 : Block 30 123 1 :=
  after_row 123 29 (by decide) s30a123u0

theorem s30a124u0 : After 30 124 0 29 :=
  after_end 124 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a124u0)

theorem row30a124n1 : Block 30 124 1 :=
  after_row 124 29 (by decide) s30a124u0

theorem row30a123n2 : Block 30 123 2 :=
  @merge 30 123 1 1 row30a123n1 row30a124n1

theorem s30a125u0 : After 30 125 0 29 :=
  after_end 125 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a125u0)

theorem row30a125n1 : Block 30 125 1 :=
  after_row 125 29 (by decide) s30a125u0

theorem s30a126u0 : After 30 126 0 29 :=
  after_end 126 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a126u0)

theorem row30a126n1 : Block 30 126 1 :=
  after_row 126 29 (by decide) s30a126u0

theorem row30a125n2 : Block 30 125 2 :=
  @merge 30 125 1 1 row30a125n1 row30a126n1

theorem row30a123n4 : Block 30 123 4 :=
  @merge 30 123 2 2 row30a123n2 row30a125n2

theorem s30a127u0 : After 30 127 0 29 :=
  after_end 127 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a127u0)

theorem row30a127n1 : Block 30 127 1 :=
  after_row 127 29 (by decide) s30a127u0

theorem s30a128u0 : After 30 128 0 29 :=
  after_end 128 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a128u0)

theorem row30a128n1 : Block 30 128 1 :=
  after_row 128 29 (by decide) s30a128u0

theorem row30a127n2 : Block 30 127 2 :=
  @merge 30 127 1 1 row30a127n1 row30a128n1

theorem s30a129u0 : After 30 129 0 29 :=
  after_end 129 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a129u0)

theorem row30a129n1 : Block 30 129 1 :=
  after_row 129 29 (by decide) s30a129u0

theorem s30a130u0 : After 30 130 0 29 :=
  after_end 130 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a130u0)

theorem row30a130n1 : Block 30 130 1 :=
  after_row 130 29 (by decide) s30a130u0

theorem s30a131u0 : After 30 131 0 29 :=
  after_end 131 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a131u0)

theorem row30a131n1 : Block 30 131 1 :=
  after_row 131 29 (by decide) s30a131u0

theorem row30a130n2 : Block 30 130 2 :=
  @merge 30 130 1 1 row30a130n1 row30a131n1

theorem row30a129n3 : Block 30 129 3 :=
  @merge 30 129 1 2 row30a129n1 row30a130n2

theorem row30a127n5 : Block 30 127 5 :=
  @merge 30 127 2 3 row30a127n2 row30a129n3

theorem row30a123n9 : Block 30 123 9 :=
  @merge 30 123 4 5 row30a123n4 row30a127n5

theorem row30a114n18 : Block 30 114 18 :=
  @merge 30 114 9 9 row30a114n9 row30a123n9

theorem row30a97n35 : Block 30 97 35 :=
  @merge 30 97 17 18 row30a97n17 row30a114n18

theorem s30a132u0 : After 30 132 0 29 :=
  after_end 132 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a132u0)

theorem row30a132n1 : Block 30 132 1 :=
  after_row 132 29 (by decide) s30a132u0

theorem s30a133u0 : After 30 133 0 29 :=
  after_end 133 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a133u0)

theorem row30a133n1 : Block 30 133 1 :=
  after_row 133 29 (by decide) s30a133u0

theorem row30a132n2 : Block 30 132 2 :=
  @merge 30 132 1 1 row30a132n1 row30a133n1

theorem s30a134u0 : After 30 134 0 29 :=
  after_end 134 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a134u0)

theorem row30a134n1 : Block 30 134 1 :=
  after_row 134 29 (by decide) s30a134u0

theorem s30a135u0 : After 30 135 0 29 :=
  after_end 135 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a135u0)

theorem row30a135n1 : Block 30 135 1 :=
  after_row 135 29 (by decide) s30a135u0

theorem row30a134n2 : Block 30 134 2 :=
  @merge 30 134 1 1 row30a134n1 row30a135n1

theorem row30a132n4 : Block 30 132 4 :=
  @merge 30 132 2 2 row30a132n2 row30a134n2

theorem s30a136u0 : After 30 136 0 29 :=
  after_end 136 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a136u0)

theorem row30a136n1 : Block 30 136 1 :=
  after_row 136 29 (by decide) s30a136u0

theorem s30a137u0 : After 30 137 0 29 :=
  after_end 137 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a137u0)

theorem row30a137n1 : Block 30 137 1 :=
  after_row 137 29 (by decide) s30a137u0

theorem row30a136n2 : Block 30 136 2 :=
  @merge 30 136 1 1 row30a136n1 row30a137n1

theorem s30a138u0 : After 30 138 0 29 :=
  after_end 138 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a138u0)

theorem row30a138n1 : Block 30 138 1 :=
  after_row 138 29 (by decide) s30a138u0

theorem s30a139u0 : After 30 139 0 29 :=
  after_end 139 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a139u0)

theorem row30a139n1 : Block 30 139 1 :=
  after_row 139 29 (by decide) s30a139u0

theorem row30a138n2 : Block 30 138 2 :=
  @merge 30 138 1 1 row30a138n1 row30a139n1

theorem row30a136n4 : Block 30 136 4 :=
  @merge 30 136 2 2 row30a136n2 row30a138n2

theorem row30a132n8 : Block 30 132 8 :=
  @merge 30 132 4 4 row30a132n4 row30a136n4

theorem s30a140u0 : After 30 140 0 29 :=
  after_end 140 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a140u0)

theorem row30a140n1 : Block 30 140 1 :=
  after_row 140 29 (by decide) s30a140u0

theorem s30a141u0 : After 30 141 0 29 :=
  after_end 141 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a141u0)

theorem row30a141n1 : Block 30 141 1 :=
  after_row 141 29 (by decide) s30a141u0

theorem row30a140n2 : Block 30 140 2 :=
  @merge 30 140 1 1 row30a140n1 row30a141n1

theorem s30a142u0 : After 30 142 0 29 :=
  after_end 142 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a142u0)

theorem row30a142n1 : Block 30 142 1 :=
  after_row 142 29 (by decide) s30a142u0

theorem s30a143u0 : After 30 143 0 29 :=
  after_end 143 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a143u0)

theorem row30a143n1 : Block 30 143 1 :=
  after_row 143 29 (by decide) s30a143u0

theorem row30a142n2 : Block 30 142 2 :=
  @merge 30 142 1 1 row30a142n1 row30a143n1

theorem row30a140n4 : Block 30 140 4 :=
  @merge 30 140 2 2 row30a140n2 row30a142n2

theorem s30a144u0 : After 30 144 0 29 :=
  after_end 144 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a144u0)

theorem row30a144n1 : Block 30 144 1 :=
  after_row 144 29 (by decide) s30a144u0

theorem s30a145u0 : After 30 145 0 29 :=
  after_end 145 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a145u0)

theorem row30a145n1 : Block 30 145 1 :=
  after_row 145 29 (by decide) s30a145u0

theorem row30a144n2 : Block 30 144 2 :=
  @merge 30 144 1 1 row30a144n1 row30a145n1

theorem s30a146u0 : After 30 146 0 29 :=
  after_end 146 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a146u0)

theorem row30a146n1 : Block 30 146 1 :=
  after_row 146 29 (by decide) s30a146u0

theorem s30a147u0 : After 30 147 0 29 :=
  after_end 147 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a147u0)

theorem row30a147n1 : Block 30 147 1 :=
  after_row 147 29 (by decide) s30a147u0

theorem s30a148u0 : After 30 148 0 29 :=
  after_end 148 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a148u0)

theorem row30a148n1 : Block 30 148 1 :=
  after_row 148 29 (by decide) s30a148u0

theorem row30a147n2 : Block 30 147 2 :=
  @merge 30 147 1 1 row30a147n1 row30a148n1

theorem row30a146n3 : Block 30 146 3 :=
  @merge 30 146 1 2 row30a146n1 row30a147n2

theorem row30a144n5 : Block 30 144 5 :=
  @merge 30 144 2 3 row30a144n2 row30a146n3

theorem row30a140n9 : Block 30 140 9 :=
  @merge 30 140 4 5 row30a140n4 row30a144n5

theorem row30a132n17 : Block 30 132 17 :=
  @merge 30 132 8 9 row30a132n8 row30a140n9

theorem s30a149u0 : After 30 149 0 29 :=
  after_end 149 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a149u0)

theorem row30a149n1 : Block 30 149 1 :=
  after_row 149 29 (by decide) s30a149u0

theorem s30a150u0 : After 30 150 0 29 :=
  after_end 150 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a150u0)

theorem row30a150n1 : Block 30 150 1 :=
  after_row 150 29 (by decide) s30a150u0

theorem row30a149n2 : Block 30 149 2 :=
  @merge 30 149 1 1 row30a149n1 row30a150n1

theorem s30a151u0 : After 30 151 0 29 :=
  after_end 151 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a151u0)

theorem row30a151n1 : Block 30 151 1 :=
  after_row 151 29 (by decide) s30a151u0

theorem s30a152u0 : After 30 152 0 29 :=
  after_end 152 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a152u0)

theorem row30a152n1 : Block 30 152 1 :=
  after_row 152 29 (by decide) s30a152u0

theorem row30a151n2 : Block 30 151 2 :=
  @merge 30 151 1 1 row30a151n1 row30a152n1

theorem row30a149n4 : Block 30 149 4 :=
  @merge 30 149 2 2 row30a149n2 row30a151n2

theorem s30a153u0 : After 30 153 0 29 :=
  after_end 153 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a153u0)

theorem row30a153n1 : Block 30 153 1 :=
  after_row 153 29 (by decide) s30a153u0

theorem s30a154u0 : After 30 154 0 29 :=
  after_end 154 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a154u0)

theorem row30a154n1 : Block 30 154 1 :=
  after_row 154 29 (by decide) s30a154u0

theorem row30a153n2 : Block 30 153 2 :=
  @merge 30 153 1 1 row30a153n1 row30a154n1

theorem s30a155u0 : After 30 155 0 29 :=
  after_end 155 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a155u0)

theorem row30a155n1 : Block 30 155 1 :=
  after_row 155 29 (by decide) s30a155u0

theorem s30a156u0 : After 30 156 0 29 :=
  after_end 156 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a156u0)

theorem row30a156n1 : Block 30 156 1 :=
  after_row 156 29 (by decide) s30a156u0

theorem s30a157u0 : After 30 157 0 29 :=
  after_end 157 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a157u0)

theorem row30a157n1 : Block 30 157 1 :=
  after_row 157 29 (by decide) s30a157u0

theorem row30a156n2 : Block 30 156 2 :=
  @merge 30 156 1 1 row30a156n1 row30a157n1

theorem row30a155n3 : Block 30 155 3 :=
  @merge 30 155 1 2 row30a155n1 row30a156n2

theorem row30a153n5 : Block 30 153 5 :=
  @merge 30 153 2 3 row30a153n2 row30a155n3

theorem row30a149n9 : Block 30 149 9 :=
  @merge 30 149 4 5 row30a149n4 row30a153n5

theorem s30a158u0 : After 30 158 0 29 :=
  after_end 158 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a158u0)

theorem row30a158n1 : Block 30 158 1 :=
  after_row 158 29 (by decide) s30a158u0

theorem s30a159u0 : After 30 159 0 29 :=
  after_end 159 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a159u0)

theorem row30a159n1 : Block 30 159 1 :=
  after_row 159 29 (by decide) s30a159u0

theorem row30a158n2 : Block 30 158 2 :=
  @merge 30 158 1 1 row30a158n1 row30a159n1

theorem s30a160u0 : After 30 160 0 29 :=
  after_end 160 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a160u0)

theorem row30a160n1 : Block 30 160 1 :=
  after_row 160 29 (by decide) s30a160u0

theorem s30a161u0 : After 30 161 0 29 :=
  after_end 161 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a161u0)

theorem row30a161n1 : Block 30 161 1 :=
  after_row 161 29 (by decide) s30a161u0

theorem row30a160n2 : Block 30 160 2 :=
  @merge 30 160 1 1 row30a160n1 row30a161n1

theorem row30a158n4 : Block 30 158 4 :=
  @merge 30 158 2 2 row30a158n2 row30a160n2

theorem s30a162u0 : After 30 162 0 29 :=
  after_end 162 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a162u0)

theorem row30a162n1 : Block 30 162 1 :=
  after_row 162 29 (by decide) s30a162u0

theorem s30a163u0 : After 30 163 0 29 :=
  after_end 163 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a163u0)

theorem row30a163n1 : Block 30 163 1 :=
  after_row 163 29 (by decide) s30a163u0

theorem row30a162n2 : Block 30 162 2 :=
  @merge 30 162 1 1 row30a162n1 row30a163n1

theorem s30a164u0 : After 30 164 0 29 :=
  after_end 164 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a164u0)

theorem row30a164n1 : Block 30 164 1 :=
  after_row 164 29 (by decide) s30a164u0

theorem s30a165u0 : After 30 165 0 29 :=
  after_end 165 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a165u0)

theorem row30a165n1 : Block 30 165 1 :=
  after_row 165 29 (by decide) s30a165u0

theorem s30a166u0 : After 30 166 0 29 :=
  after_end 166 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a166u0)

theorem row30a166n1 : Block 30 166 1 :=
  after_row 166 29 (by decide) s30a166u0

theorem row30a165n2 : Block 30 165 2 :=
  @merge 30 165 1 1 row30a165n1 row30a166n1

theorem row30a164n3 : Block 30 164 3 :=
  @merge 30 164 1 2 row30a164n1 row30a165n2

theorem row30a162n5 : Block 30 162 5 :=
  @merge 30 162 2 3 row30a162n2 row30a164n3

theorem row30a158n9 : Block 30 158 9 :=
  @merge 30 158 4 5 row30a158n4 row30a162n5

theorem row30a149n18 : Block 30 149 18 :=
  @merge 30 149 9 9 row30a149n9 row30a158n9

theorem row30a132n35 : Block 30 132 35 :=
  @merge 30 132 17 18 row30a132n17 row30a149n18

theorem s30a167u0 : After 30 167 0 29 :=
  after_end 167 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a167u0)

theorem row30a167n1 : Block 30 167 1 :=
  after_row 167 29 (by decide) s30a167u0

theorem s30a168u0 : After 30 168 0 29 :=
  after_end 168 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a168u0)

theorem row30a168n1 : Block 30 168 1 :=
  after_row 168 29 (by decide) s30a168u0

theorem row30a167n2 : Block 30 167 2 :=
  @merge 30 167 1 1 row30a167n1 row30a168n1

theorem s30a169u0 : After 30 169 0 29 :=
  after_end 169 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a169u0)

theorem row30a169n1 : Block 30 169 1 :=
  after_row 169 29 (by decide) s30a169u0

theorem s30a170u0 : After 30 170 0 29 :=
  after_end 170 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a170u0)

theorem row30a170n1 : Block 30 170 1 :=
  after_row 170 29 (by decide) s30a170u0

theorem row30a169n2 : Block 30 169 2 :=
  @merge 30 169 1 1 row30a169n1 row30a170n1

theorem row30a167n4 : Block 30 167 4 :=
  @merge 30 167 2 2 row30a167n2 row30a169n2

theorem s30a171u0 : After 30 171 0 29 :=
  after_end 171 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a171u0)

theorem row30a171n1 : Block 30 171 1 :=
  after_row 171 29 (by decide) s30a171u0

theorem s30a172u0 : After 30 172 0 29 :=
  after_end 172 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a172u0)

theorem row30a172n1 : Block 30 172 1 :=
  after_row 172 29 (by decide) s30a172u0

theorem row30a171n2 : Block 30 171 2 :=
  @merge 30 171 1 1 row30a171n1 row30a172n1

theorem s30a173u0 : After 30 173 0 29 :=
  after_end 173 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a173u0)

theorem row30a173n1 : Block 30 173 1 :=
  after_row 173 29 (by decide) s30a173u0

theorem s30a174u0 : After 30 174 0 29 :=
  after_end 174 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a174u0)

theorem row30a174n1 : Block 30 174 1 :=
  after_row 174 29 (by decide) s30a174u0

theorem row30a173n2 : Block 30 173 2 :=
  @merge 30 173 1 1 row30a173n1 row30a174n1

theorem row30a171n4 : Block 30 171 4 :=
  @merge 30 171 2 2 row30a171n2 row30a173n2

theorem row30a167n8 : Block 30 167 8 :=
  @merge 30 167 4 4 row30a167n4 row30a171n4

theorem s30a175u0 : After 30 175 0 29 :=
  after_end 175 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a175u0)

theorem row30a175n1 : Block 30 175 1 :=
  after_row 175 29 (by decide) s30a175u0

theorem s30a176u0 : After 30 176 0 29 :=
  after_end 176 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a176u0)

theorem row30a176n1 : Block 30 176 1 :=
  after_row 176 29 (by decide) s30a176u0

theorem row30a175n2 : Block 30 175 2 :=
  @merge 30 175 1 1 row30a175n1 row30a176n1

theorem s30a177u0 : After 30 177 0 29 :=
  after_end 177 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a177u0)

theorem row30a177n1 : Block 30 177 1 :=
  after_row 177 29 (by decide) s30a177u0

theorem s30a178u0 : After 30 178 0 29 :=
  after_end 178 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a178u0)

theorem row30a178n1 : Block 30 178 1 :=
  after_row 178 29 (by decide) s30a178u0

theorem row30a177n2 : Block 30 177 2 :=
  @merge 30 177 1 1 row30a177n1 row30a178n1

theorem row30a175n4 : Block 30 175 4 :=
  @merge 30 175 2 2 row30a175n2 row30a177n2

theorem s30a179u0 : After 30 179 0 29 :=
  after_end 179 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a179u0)

theorem row30a179n1 : Block 30 179 1 :=
  after_row 179 29 (by decide) s30a179u0

theorem s30a180u0 : After 30 180 0 29 :=
  after_end 180 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a180u0)

theorem row30a180n1 : Block 30 180 1 :=
  after_row 180 29 (by decide) s30a180u0

theorem row30a179n2 : Block 30 179 2 :=
  @merge 30 179 1 1 row30a179n1 row30a180n1

theorem s30a181u0 : After 30 181 0 29 :=
  after_end 181 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a181u0)

theorem row30a181n1 : Block 30 181 1 :=
  after_row 181 29 (by decide) s30a181u0

theorem s30a182u0 : After 30 182 0 29 :=
  after_end 182 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a182u0)

theorem row30a182n1 : Block 30 182 1 :=
  after_row 182 29 (by decide) s30a182u0

theorem s30a183u0 : After 30 183 0 29 :=
  after_end 183 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a183u0)

theorem row30a183n1 : Block 30 183 1 :=
  after_row 183 29 (by decide) s30a183u0

theorem row30a182n2 : Block 30 182 2 :=
  @merge 30 182 1 1 row30a182n1 row30a183n1

theorem row30a181n3 : Block 30 181 3 :=
  @merge 30 181 1 2 row30a181n1 row30a182n2

theorem row30a179n5 : Block 30 179 5 :=
  @merge 30 179 2 3 row30a179n2 row30a181n3

theorem row30a175n9 : Block 30 175 9 :=
  @merge 30 175 4 5 row30a175n4 row30a179n5

theorem row30a167n17 : Block 30 167 17 :=
  @merge 30 167 8 9 row30a167n8 row30a175n9

theorem s30a184u0 : After 30 184 0 29 :=
  after_end 184 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a184u0)

theorem row30a184n1 : Block 30 184 1 :=
  after_row 184 29 (by decide) s30a184u0

theorem s30a185u0 : After 30 185 0 29 :=
  after_end 185 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a185u0)

theorem row30a185n1 : Block 30 185 1 :=
  after_row 185 29 (by decide) s30a185u0

theorem row30a184n2 : Block 30 184 2 :=
  @merge 30 184 1 1 row30a184n1 row30a185n1

theorem s30a186u0 : After 30 186 0 29 :=
  after_end 186 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a186u0)

theorem row30a186n1 : Block 30 186 1 :=
  after_row 186 29 (by decide) s30a186u0

theorem s30a187u0 : After 30 187 0 29 :=
  after_end 187 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a187u0)

theorem row30a187n1 : Block 30 187 1 :=
  after_row 187 29 (by decide) s30a187u0

theorem row30a186n2 : Block 30 186 2 :=
  @merge 30 186 1 1 row30a186n1 row30a187n1

theorem row30a184n4 : Block 30 184 4 :=
  @merge 30 184 2 2 row30a184n2 row30a186n2

theorem s30a188u0 : After 30 188 0 29 :=
  after_end 188 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a188u0)

theorem row30a188n1 : Block 30 188 1 :=
  after_row 188 29 (by decide) s30a188u0

theorem s30a189u0 : After 30 189 0 29 :=
  after_end 189 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a189u0)

theorem row30a189n1 : Block 30 189 1 :=
  after_row 189 29 (by decide) s30a189u0

theorem row30a188n2 : Block 30 188 2 :=
  @merge 30 188 1 1 row30a188n1 row30a189n1

theorem s30a190u0 : After 30 190 0 29 :=
  after_end 190 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a190u0)

theorem row30a190n1 : Block 30 190 1 :=
  after_row 190 29 (by decide) s30a190u0

theorem s30a191u0 : After 30 191 0 29 :=
  after_end 191 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a191u0)

theorem row30a191n1 : Block 30 191 1 :=
  after_row 191 29 (by decide) s30a191u0

theorem s30a192u0 : After 30 192 0 29 :=
  after_end 192 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a192u0)

theorem row30a192n1 : Block 30 192 1 :=
  after_row 192 29 (by decide) s30a192u0

theorem row30a191n2 : Block 30 191 2 :=
  @merge 30 191 1 1 row30a191n1 row30a192n1

theorem row30a190n3 : Block 30 190 3 :=
  @merge 30 190 1 2 row30a190n1 row30a191n2

theorem row30a188n5 : Block 30 188 5 :=
  @merge 30 188 2 3 row30a188n2 row30a190n3

theorem row30a184n9 : Block 30 184 9 :=
  @merge 30 184 4 5 row30a184n4 row30a188n5

theorem s30a193u0 : After 30 193 0 29 :=
  after_end 193 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a193u0)

theorem row30a193n1 : Block 30 193 1 :=
  after_row 193 29 (by decide) s30a193u0

theorem s30a194u0 : After 30 194 0 29 :=
  after_end 194 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a194u0)

theorem row30a194n1 : Block 30 194 1 :=
  after_row 194 29 (by decide) s30a194u0

theorem row30a193n2 : Block 30 193 2 :=
  @merge 30 193 1 1 row30a193n1 row30a194n1

theorem s30a195u0 : After 30 195 0 29 :=
  after_end 195 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a195u0)

theorem row30a195n1 : Block 30 195 1 :=
  after_row 195 29 (by decide) s30a195u0

theorem s30a196u0 : After 30 196 0 29 :=
  after_end 196 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a196u0)

theorem row30a196n1 : Block 30 196 1 :=
  after_row 196 29 (by decide) s30a196u0

theorem row30a195n2 : Block 30 195 2 :=
  @merge 30 195 1 1 row30a195n1 row30a196n1

theorem row30a193n4 : Block 30 193 4 :=
  @merge 30 193 2 2 row30a193n2 row30a195n2

theorem s30a197u0 : After 30 197 0 29 :=
  after_end 197 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a197u0)

theorem row30a197n1 : Block 30 197 1 :=
  after_row 197 29 (by decide) s30a197u0

theorem s30a198u0 : After 30 198 0 29 :=
  after_end 198 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a198u0)

theorem row30a198n1 : Block 30 198 1 :=
  after_row 198 29 (by decide) s30a198u0

theorem row30a197n2 : Block 30 197 2 :=
  @merge 30 197 1 1 row30a197n1 row30a198n1

theorem s30a199u0 : After 30 199 0 29 :=
  after_end 199 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a199u0)

theorem row30a199n1 : Block 30 199 1 :=
  after_row 199 29 (by decide) s30a199u0

theorem s30a200u0 : After 30 200 0 29 :=
  after_end 200 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a200u0)

theorem row30a200n1 : Block 30 200 1 :=
  after_row 200 29 (by decide) s30a200u0

theorem s30a201u0 : After 30 201 0 29 :=
  after_end 201 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a201u0)

theorem row30a201n1 : Block 30 201 1 :=
  after_row 201 29 (by decide) s30a201u0

theorem row30a200n2 : Block 30 200 2 :=
  @merge 30 200 1 1 row30a200n1 row30a201n1

theorem row30a199n3 : Block 30 199 3 :=
  @merge 30 199 1 2 row30a199n1 row30a200n2

theorem row30a197n5 : Block 30 197 5 :=
  @merge 30 197 2 3 row30a197n2 row30a199n3

theorem row30a193n9 : Block 30 193 9 :=
  @merge 30 193 4 5 row30a193n4 row30a197n5

theorem row30a184n18 : Block 30 184 18 :=
  @merge 30 184 9 9 row30a184n9 row30a193n9

theorem row30a167n35 : Block 30 167 35 :=
  @merge 30 167 17 18 row30a167n17 row30a184n18

theorem s30a202u0 : After 30 202 0 29 :=
  after_end 202 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a202u0)

theorem row30a202n1 : Block 30 202 1 :=
  after_row 202 29 (by decide) s30a202u0

theorem s30a203u0 : After 30 203 0 29 :=
  after_end 203 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a203u0)

theorem row30a203n1 : Block 30 203 1 :=
  after_row 203 29 (by decide) s30a203u0

theorem row30a202n2 : Block 30 202 2 :=
  @merge 30 202 1 1 row30a202n1 row30a203n1

theorem s30a204u0 : After 30 204 0 29 :=
  after_end 204 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a204u0)

theorem row30a204n1 : Block 30 204 1 :=
  after_row 204 29 (by decide) s30a204u0

theorem s30a205u0 : After 30 205 0 29 :=
  after_end 205 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a205u0)

theorem row30a205n1 : Block 30 205 1 :=
  after_row 205 29 (by decide) s30a205u0

theorem row30a204n2 : Block 30 204 2 :=
  @merge 30 204 1 1 row30a204n1 row30a205n1

theorem row30a202n4 : Block 30 202 4 :=
  @merge 30 202 2 2 row30a202n2 row30a204n2

theorem s30a206u0 : After 30 206 0 29 :=
  after_end 206 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a206u0)

theorem row30a206n1 : Block 30 206 1 :=
  after_row 206 29 (by decide) s30a206u0

theorem s30a207u0 : After 30 207 0 29 :=
  after_end 207 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a207u0)

theorem row30a207n1 : Block 30 207 1 :=
  after_row 207 29 (by decide) s30a207u0

theorem row30a206n2 : Block 30 206 2 :=
  @merge 30 206 1 1 row30a206n1 row30a207n1

theorem s30a208u0 : After 30 208 0 29 :=
  after_end 208 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a208u0)

theorem row30a208n1 : Block 30 208 1 :=
  after_row 208 29 (by decide) s30a208u0

theorem s30a209u0 : After 30 209 0 29 :=
  after_end 209 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a209u0)

theorem row30a209n1 : Block 30 209 1 :=
  after_row 209 29 (by decide) s30a209u0

theorem row30a208n2 : Block 30 208 2 :=
  @merge 30 208 1 1 row30a208n1 row30a209n1

theorem row30a206n4 : Block 30 206 4 :=
  @merge 30 206 2 2 row30a206n2 row30a208n2

theorem row30a202n8 : Block 30 202 8 :=
  @merge 30 202 4 4 row30a202n4 row30a206n4

theorem s30a210u0 : After 30 210 0 29 :=
  after_end 210 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a210u0)

theorem row30a210n1 : Block 30 210 1 :=
  after_row 210 29 (by decide) s30a210u0

theorem s30a211u0 : After 30 211 0 29 :=
  after_end 211 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a211u0)

theorem row30a211n1 : Block 30 211 1 :=
  after_row 211 29 (by decide) s30a211u0

theorem row30a210n2 : Block 30 210 2 :=
  @merge 30 210 1 1 row30a210n1 row30a211n1

theorem s30a212u0 : After 30 212 0 29 :=
  after_end 212 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a212u0)

theorem row30a212n1 : Block 30 212 1 :=
  after_row 212 29 (by decide) s30a212u0

theorem s30a213u0 : After 30 213 0 29 :=
  after_end 213 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a213u0)

theorem row30a213n1 : Block 30 213 1 :=
  after_row 213 29 (by decide) s30a213u0

theorem row30a212n2 : Block 30 212 2 :=
  @merge 30 212 1 1 row30a212n1 row30a213n1

theorem row30a210n4 : Block 30 210 4 :=
  @merge 30 210 2 2 row30a210n2 row30a212n2

theorem s30a214u0 : After 30 214 0 29 :=
  after_end 214 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a214u0)

theorem row30a214n1 : Block 30 214 1 :=
  after_row 214 29 (by decide) s30a214u0

theorem s30a215u0 : After 30 215 0 29 :=
  after_end 215 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a215u0)

theorem row30a215n1 : Block 30 215 1 :=
  after_row 215 29 (by decide) s30a215u0

theorem row30a214n2 : Block 30 214 2 :=
  @merge 30 214 1 1 row30a214n1 row30a215n1

theorem s30a216u0 : After 30 216 0 29 :=
  after_end 216 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a216u0)

theorem row30a216n1 : Block 30 216 1 :=
  after_row 216 29 (by decide) s30a216u0

theorem s30a217u0 : After 30 217 0 29 :=
  after_end 217 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a217u0)

theorem row30a217n1 : Block 30 217 1 :=
  after_row 217 29 (by decide) s30a217u0

theorem s30a218u0 : After 30 218 0 29 :=
  after_end 218 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a218u0)

theorem row30a218n1 : Block 30 218 1 :=
  after_row 218 29 (by decide) s30a218u0

theorem row30a217n2 : Block 30 217 2 :=
  @merge 30 217 1 1 row30a217n1 row30a218n1

theorem row30a216n3 : Block 30 216 3 :=
  @merge 30 216 1 2 row30a216n1 row30a217n2

theorem row30a214n5 : Block 30 214 5 :=
  @merge 30 214 2 3 row30a214n2 row30a216n3

theorem row30a210n9 : Block 30 210 9 :=
  @merge 30 210 4 5 row30a210n4 row30a214n5

theorem row30a202n17 : Block 30 202 17 :=
  @merge 30 202 8 9 row30a202n8 row30a210n9

theorem s30a219u0 : After 30 219 0 29 :=
  after_end 219 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a219u0)

theorem row30a219n1 : Block 30 219 1 :=
  after_row 219 29 (by decide) s30a219u0

theorem s30a220u0 : After 30 220 0 29 :=
  after_end 220 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a220u0)

theorem row30a220n1 : Block 30 220 1 :=
  after_row 220 29 (by decide) s30a220u0

theorem row30a219n2 : Block 30 219 2 :=
  @merge 30 219 1 1 row30a219n1 row30a220n1

theorem s30a221u0 : After 30 221 0 29 :=
  after_end 221 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a221u0)

theorem row30a221n1 : Block 30 221 1 :=
  after_row 221 29 (by decide) s30a221u0

theorem s30a222u0 : After 30 222 0 29 :=
  after_end 222 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a222u0)

theorem row30a222n1 : Block 30 222 1 :=
  after_row 222 29 (by decide) s30a222u0

theorem row30a221n2 : Block 30 221 2 :=
  @merge 30 221 1 1 row30a221n1 row30a222n1

theorem row30a219n4 : Block 30 219 4 :=
  @merge 30 219 2 2 row30a219n2 row30a221n2

theorem s30a223u0 : After 30 223 0 29 :=
  after_end 223 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a223u0)

theorem row30a223n1 : Block 30 223 1 :=
  after_row 223 29 (by decide) s30a223u0

theorem s30a224u0 : After 30 224 0 29 :=
  after_end 224 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a224u0)

theorem row30a224n1 : Block 30 224 1 :=
  after_row 224 29 (by decide) s30a224u0

theorem row30a223n2 : Block 30 223 2 :=
  @merge 30 223 1 1 row30a223n1 row30a224n1

theorem s30a225u0 : After 30 225 0 29 :=
  after_end 225 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a225u0)

theorem row30a225n1 : Block 30 225 1 :=
  after_row 225 29 (by decide) s30a225u0

theorem s30a226u0 : After 30 226 0 29 :=
  after_end 226 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a226u0)

theorem row30a226n1 : Block 30 226 1 :=
  after_row 226 29 (by decide) s30a226u0

theorem s30a227u0 : After 30 227 0 29 :=
  after_end 227 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a227u0)

theorem row30a227n1 : Block 30 227 1 :=
  after_row 227 29 (by decide) s30a227u0

theorem row30a226n2 : Block 30 226 2 :=
  @merge 30 226 1 1 row30a226n1 row30a227n1

theorem row30a225n3 : Block 30 225 3 :=
  @merge 30 225 1 2 row30a225n1 row30a226n2

theorem row30a223n5 : Block 30 223 5 :=
  @merge 30 223 2 3 row30a223n2 row30a225n3

theorem row30a219n9 : Block 30 219 9 :=
  @merge 30 219 4 5 row30a219n4 row30a223n5

theorem s30a228u0 : After 30 228 0 29 :=
  after_end 228 0 29 (by decide) (by decide) (Light.liftFew Light.cs30a228u0)

theorem row30a228n1 : Block 30 228 1 :=
  after_row 228 29 (by decide) s30a228u0

theorem s30a229u10 : After 30 229 10 19 :=
  after_end 229 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a229u10)

theorem s30a229u0 : After 30 229 0 29 :=
  after_step 229 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a229u0) s30a229u10

theorem row30a229n1 : Block 30 229 1 :=
  after_row 229 29 (by decide) s30a229u0

theorem row30a228n2 : Block 30 228 2 :=
  @merge 30 228 1 1 row30a228n1 row30a229n1

theorem s30a230u10 : After 30 230 10 19 :=
  after_end 230 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a230u10)

theorem s30a230u0 : After 30 230 0 29 :=
  after_step 230 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a230u0) s30a230u10

theorem row30a230n1 : Block 30 230 1 :=
  after_row 230 29 (by decide) s30a230u0

theorem s30a231u10 : After 30 231 10 19 :=
  after_end 231 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a231u10)

theorem s30a231u0 : After 30 231 0 29 :=
  after_step 231 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a231u0) s30a231u10

theorem row30a231n1 : Block 30 231 1 :=
  after_row 231 29 (by decide) s30a231u0

theorem row30a230n2 : Block 30 230 2 :=
  @merge 30 230 1 1 row30a230n1 row30a231n1

theorem row30a228n4 : Block 30 228 4 :=
  @merge 30 228 2 2 row30a228n2 row30a230n2

theorem s30a232u10 : After 30 232 10 19 :=
  after_end 232 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a232u10)

theorem s30a232u0 : After 30 232 0 29 :=
  after_step 232 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a232u0) s30a232u10

theorem row30a232n1 : Block 30 232 1 :=
  after_row 232 29 (by decide) s30a232u0

theorem s30a233u10 : After 30 233 10 19 :=
  after_end 233 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a233u10)

theorem s30a233u0 : After 30 233 0 29 :=
  after_step 233 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a233u0) s30a233u10

theorem row30a233n1 : Block 30 233 1 :=
  after_row 233 29 (by decide) s30a233u0

theorem row30a232n2 : Block 30 232 2 :=
  @merge 30 232 1 1 row30a232n1 row30a233n1

theorem s30a234u10 : After 30 234 10 19 :=
  after_end 234 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a234u10)

theorem s30a234u0 : After 30 234 0 29 :=
  after_step 234 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a234u0) s30a234u10

theorem row30a234n1 : Block 30 234 1 :=
  after_row 234 29 (by decide) s30a234u0

theorem s30a235u10 : After 30 235 10 19 :=
  after_end 235 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a235u10)

theorem s30a235u0 : After 30 235 0 29 :=
  after_step 235 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a235u0) s30a235u10

theorem row30a235n1 : Block 30 235 1 :=
  after_row 235 29 (by decide) s30a235u0

theorem s30a236u10 : After 30 236 10 19 :=
  after_end 236 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a236u10)

theorem s30a236u0 : After 30 236 0 29 :=
  after_step 236 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a236u0) s30a236u10

theorem row30a236n1 : Block 30 236 1 :=
  after_row 236 29 (by decide) s30a236u0

theorem row30a235n2 : Block 30 235 2 :=
  @merge 30 235 1 1 row30a235n1 row30a236n1

theorem row30a234n3 : Block 30 234 3 :=
  @merge 30 234 1 2 row30a234n1 row30a235n2

theorem row30a232n5 : Block 30 232 5 :=
  @merge 30 232 2 3 row30a232n2 row30a234n3

theorem row30a228n9 : Block 30 228 9 :=
  @merge 30 228 4 5 row30a228n4 row30a232n5

theorem row30a219n18 : Block 30 219 18 :=
  @merge 30 219 9 9 row30a219n9 row30a228n9

theorem row30a202n35 : Block 30 202 35 :=
  @merge 30 202 17 18 row30a202n17 row30a219n18

theorem s30a237u10 : After 30 237 10 19 :=
  after_end 237 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a237u10)

theorem s30a237u0 : After 30 237 0 29 :=
  after_step 237 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a237u0) s30a237u10

theorem row30a237n1 : Block 30 237 1 :=
  after_row 237 29 (by decide) s30a237u0

theorem s30a238u10 : After 30 238 10 19 :=
  after_end 238 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a238u10)

theorem s30a238u0 : After 30 238 0 29 :=
  after_step 238 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a238u0) s30a238u10

theorem row30a238n1 : Block 30 238 1 :=
  after_row 238 29 (by decide) s30a238u0

theorem row30a237n2 : Block 30 237 2 :=
  @merge 30 237 1 1 row30a237n1 row30a238n1

theorem s30a239u10 : After 30 239 10 19 :=
  after_end 239 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a239u10)

theorem s30a239u0 : After 30 239 0 29 :=
  after_step 239 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a239u0) s30a239u10

theorem row30a239n1 : Block 30 239 1 :=
  after_row 239 29 (by decide) s30a239u0

theorem s30a240u10 : After 30 240 10 19 :=
  after_end 240 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a240u10)

theorem s30a240u0 : After 30 240 0 29 :=
  after_step 240 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a240u0) s30a240u10

theorem row30a240n1 : Block 30 240 1 :=
  after_row 240 29 (by decide) s30a240u0

theorem row30a239n2 : Block 30 239 2 :=
  @merge 30 239 1 1 row30a239n1 row30a240n1

theorem row30a237n4 : Block 30 237 4 :=
  @merge 30 237 2 2 row30a237n2 row30a239n2

theorem s30a241u10 : After 30 241 10 19 :=
  after_end 241 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a241u10)

theorem s30a241u0 : After 30 241 0 29 :=
  after_step 241 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a241u0) s30a241u10

theorem row30a241n1 : Block 30 241 1 :=
  after_row 241 29 (by decide) s30a241u0

theorem s30a242u10 : After 30 242 10 19 :=
  after_end 242 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a242u10)

theorem s30a242u0 : After 30 242 0 29 :=
  after_step 242 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a242u0) s30a242u10

theorem row30a242n1 : Block 30 242 1 :=
  after_row 242 29 (by decide) s30a242u0

theorem row30a241n2 : Block 30 241 2 :=
  @merge 30 241 1 1 row30a241n1 row30a242n1

theorem s30a243u10 : After 30 243 10 19 :=
  after_end 243 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a243u10)

theorem s30a243u0 : After 30 243 0 29 :=
  after_step 243 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a243u0) s30a243u10

theorem row30a243n1 : Block 30 243 1 :=
  after_row 243 29 (by decide) s30a243u0

theorem s30a244u10 : After 30 244 10 19 :=
  after_end 244 10 19 (by decide) (by decide) (Light.liftFew Light.cs30a244u10)

theorem s30a244u0 : After 30 244 0 29 :=
  after_step 244 0 19 9 (by decide) (by decide) (Light.liftEarly Light.cs30a244u0) s30a244u10

theorem row30a244n1 : Block 30 244 1 :=
  after_row 244 29 (by decide) s30a244u0

theorem row30a243n2 : Block 30 243 2 :=
  @merge 30 243 1 1 row30a243n1 row30a244n1

theorem row30a241n4 : Block 30 241 4 :=
  @merge 30 241 2 2 row30a241n2 row30a243n2

theorem row30a237n8 : Block 30 237 8 :=
  @merge 30 237 4 4 row30a237n4 row30a241n4

theorem s30a245u9 : After 30 245 9 20 :=
  after_end 245 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a245u9)

theorem s30a245u0 : After 30 245 0 29 :=
  after_step 245 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a245u0) s30a245u9

theorem row30a245n1 : Block 30 245 1 :=
  after_row 245 29 (by decide) s30a245u0

theorem s30a246u9 : After 30 246 9 20 :=
  after_end 246 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a246u9)

theorem s30a246u0 : After 30 246 0 29 :=
  after_step 246 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a246u0) s30a246u9

theorem row30a246n1 : Block 30 246 1 :=
  after_row 246 29 (by decide) s30a246u0

theorem row30a245n2 : Block 30 245 2 :=
  @merge 30 245 1 1 row30a245n1 row30a246n1

theorem s30a247u9 : After 30 247 9 20 :=
  after_end 247 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a247u9)

theorem s30a247u0 : After 30 247 0 29 :=
  after_step 247 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a247u0) s30a247u9

theorem row30a247n1 : Block 30 247 1 :=
  after_row 247 29 (by decide) s30a247u0

theorem s30a248u9 : After 30 248 9 20 :=
  after_end 248 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a248u9)

theorem s30a248u0 : After 30 248 0 29 :=
  after_step 248 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a248u0) s30a248u9

theorem row30a248n1 : Block 30 248 1 :=
  after_row 248 29 (by decide) s30a248u0

theorem row30a247n2 : Block 30 247 2 :=
  @merge 30 247 1 1 row30a247n1 row30a248n1

theorem row30a245n4 : Block 30 245 4 :=
  @merge 30 245 2 2 row30a245n2 row30a247n2

theorem s30a249u9 : After 30 249 9 20 :=
  after_end 249 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a249u9)

theorem s30a249u0 : After 30 249 0 29 :=
  after_step 249 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a249u0) s30a249u9

theorem row30a249n1 : Block 30 249 1 :=
  after_row 249 29 (by decide) s30a249u0

theorem s30a250u9 : After 30 250 9 20 :=
  after_end 250 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a250u9)

theorem s30a250u0 : After 30 250 0 29 :=
  after_step 250 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a250u0) s30a250u9

theorem row30a250n1 : Block 30 250 1 :=
  after_row 250 29 (by decide) s30a250u0

theorem row30a249n2 : Block 30 249 2 :=
  @merge 30 249 1 1 row30a249n1 row30a250n1

theorem s30a251u9 : After 30 251 9 20 :=
  after_end 251 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a251u9)

theorem s30a251u0 : After 30 251 0 29 :=
  after_step 251 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a251u0) s30a251u9

theorem row30a251n1 : Block 30 251 1 :=
  after_row 251 29 (by decide) s30a251u0

theorem s30a252u9 : After 30 252 9 20 :=
  after_end 252 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a252u9)

theorem s30a252u0 : After 30 252 0 29 :=
  after_step 252 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a252u0) s30a252u9

theorem row30a252n1 : Block 30 252 1 :=
  after_row 252 29 (by decide) s30a252u0

theorem s30a253u9 : After 30 253 9 20 :=
  after_end 253 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a253u9)

theorem s30a253u0 : After 30 253 0 29 :=
  after_step 253 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a253u0) s30a253u9

theorem row30a253n1 : Block 30 253 1 :=
  after_row 253 29 (by decide) s30a253u0

theorem row30a252n2 : Block 30 252 2 :=
  @merge 30 252 1 1 row30a252n1 row30a253n1

theorem row30a251n3 : Block 30 251 3 :=
  @merge 30 251 1 2 row30a251n1 row30a252n2

theorem row30a249n5 : Block 30 249 5 :=
  @merge 30 249 2 3 row30a249n2 row30a251n3

theorem row30a245n9 : Block 30 245 9 :=
  @merge 30 245 4 5 row30a245n4 row30a249n5

theorem row30a237n17 : Block 30 237 17 :=
  @merge 30 237 8 9 row30a237n8 row30a245n9

theorem s30a254u9 : After 30 254 9 20 :=
  after_end 254 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a254u9)

theorem s30a254u0 : After 30 254 0 29 :=
  after_step 254 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a254u0) s30a254u9

theorem row30a254n1 : Block 30 254 1 :=
  after_row 254 29 (by decide) s30a254u0

theorem s30a255u9 : After 30 255 9 20 :=
  after_end 255 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a255u9)

theorem s30a255u0 : After 30 255 0 29 :=
  after_step 255 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a255u0) s30a255u9

theorem row30a255n1 : Block 30 255 1 :=
  after_row 255 29 (by decide) s30a255u0

theorem row30a254n2 : Block 30 254 2 :=
  @merge 30 254 1 1 row30a254n1 row30a255n1

theorem s30a256u9 : After 30 256 9 20 :=
  after_end 256 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a256u9)

theorem s30a256u0 : After 30 256 0 29 :=
  after_step 256 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a256u0) s30a256u9

theorem row30a256n1 : Block 30 256 1 :=
  after_row 256 29 (by decide) s30a256u0

theorem s30a257u9 : After 30 257 9 20 :=
  after_end 257 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a257u9)

theorem s30a257u0 : After 30 257 0 29 :=
  after_step 257 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a257u0) s30a257u9

theorem row30a257n1 : Block 30 257 1 :=
  after_row 257 29 (by decide) s30a257u0

theorem row30a256n2 : Block 30 256 2 :=
  @merge 30 256 1 1 row30a256n1 row30a257n1

theorem row30a254n4 : Block 30 254 4 :=
  @merge 30 254 2 2 row30a254n2 row30a256n2

theorem s30a258u9 : After 30 258 9 20 :=
  after_end 258 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a258u9)

theorem s30a258u0 : After 30 258 0 29 :=
  after_step 258 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a258u0) s30a258u9

theorem row30a258n1 : Block 30 258 1 :=
  after_row 258 29 (by decide) s30a258u0

theorem s30a259u9 : After 30 259 9 20 :=
  after_end 259 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a259u9)

theorem s30a259u0 : After 30 259 0 29 :=
  after_step 259 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a259u0) s30a259u9

theorem row30a259n1 : Block 30 259 1 :=
  after_row 259 29 (by decide) s30a259u0

theorem row30a258n2 : Block 30 258 2 :=
  @merge 30 258 1 1 row30a258n1 row30a259n1

theorem s30a260u9 : After 30 260 9 20 :=
  after_end 260 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a260u9)

theorem s30a260u0 : After 30 260 0 29 :=
  after_step 260 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a260u0) s30a260u9

theorem row30a260n1 : Block 30 260 1 :=
  after_row 260 29 (by decide) s30a260u0

theorem s30a261u9 : After 30 261 9 20 :=
  after_end 261 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a261u9)

theorem s30a261u0 : After 30 261 0 29 :=
  after_step 261 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a261u0) s30a261u9

theorem row30a261n1 : Block 30 261 1 :=
  after_row 261 29 (by decide) s30a261u0

theorem s30a262u9 : After 30 262 9 20 :=
  after_end 262 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a262u9)

theorem s30a262u0 : After 30 262 0 29 :=
  after_step 262 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a262u0) s30a262u9

theorem row30a262n1 : Block 30 262 1 :=
  after_row 262 29 (by decide) s30a262u0

theorem row30a261n2 : Block 30 261 2 :=
  @merge 30 261 1 1 row30a261n1 row30a262n1

theorem row30a260n3 : Block 30 260 3 :=
  @merge 30 260 1 2 row30a260n1 row30a261n2

theorem row30a258n5 : Block 30 258 5 :=
  @merge 30 258 2 3 row30a258n2 row30a260n3

theorem row30a254n9 : Block 30 254 9 :=
  @merge 30 254 4 5 row30a254n4 row30a258n5

theorem s30a263u9 : After 30 263 9 20 :=
  after_end 263 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a263u9)

theorem s30a263u0 : After 30 263 0 29 :=
  after_step 263 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a263u0) s30a263u9

theorem row30a263n1 : Block 30 263 1 :=
  after_row 263 29 (by decide) s30a263u0

theorem s30a264u9 : After 30 264 9 20 :=
  after_end 264 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a264u9)

theorem s30a264u0 : After 30 264 0 29 :=
  after_step 264 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a264u0) s30a264u9

theorem row30a264n1 : Block 30 264 1 :=
  after_row 264 29 (by decide) s30a264u0

theorem row30a263n2 : Block 30 263 2 :=
  @merge 30 263 1 1 row30a263n1 row30a264n1

theorem s30a265u9 : After 30 265 9 20 :=
  after_end 265 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a265u9)

theorem s30a265u0 : After 30 265 0 29 :=
  after_step 265 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a265u0) s30a265u9

theorem row30a265n1 : Block 30 265 1 :=
  after_row 265 29 (by decide) s30a265u0

theorem s30a266u9 : After 30 266 9 20 :=
  after_end 266 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a266u9)

theorem s30a266u0 : After 30 266 0 29 :=
  after_step 266 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a266u0) s30a266u9

theorem row30a266n1 : Block 30 266 1 :=
  after_row 266 29 (by decide) s30a266u0

theorem row30a265n2 : Block 30 265 2 :=
  @merge 30 265 1 1 row30a265n1 row30a266n1

theorem row30a263n4 : Block 30 263 4 :=
  @merge 30 263 2 2 row30a263n2 row30a265n2

theorem s30a267u9 : After 30 267 9 20 :=
  after_end 267 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a267u9)

theorem s30a267u0 : After 30 267 0 29 :=
  after_step 267 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a267u0) s30a267u9

theorem row30a267n1 : Block 30 267 1 :=
  after_row 267 29 (by decide) s30a267u0

theorem s30a268u9 : After 30 268 9 20 :=
  after_end 268 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a268u9)

theorem s30a268u0 : After 30 268 0 29 :=
  after_step 268 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a268u0) s30a268u9

theorem row30a268n1 : Block 30 268 1 :=
  after_row 268 29 (by decide) s30a268u0

theorem row30a267n2 : Block 30 267 2 :=
  @merge 30 267 1 1 row30a267n1 row30a268n1

theorem s30a269u9 : After 30 269 9 20 :=
  after_end 269 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a269u9)

theorem s30a269u0 : After 30 269 0 29 :=
  after_step 269 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a269u0) s30a269u9

theorem row30a269n1 : Block 30 269 1 :=
  after_row 269 29 (by decide) s30a269u0

theorem s30a270u9 : After 30 270 9 20 :=
  after_end 270 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a270u9)

theorem s30a270u0 : After 30 270 0 29 :=
  after_step 270 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a270u0) s30a270u9

theorem row30a270n1 : Block 30 270 1 :=
  after_row 270 29 (by decide) s30a270u0

theorem s30a271u9 : After 30 271 9 20 :=
  after_end 271 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a271u9)

theorem s30a271u0 : After 30 271 0 29 :=
  after_step 271 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a271u0) s30a271u9

theorem row30a271n1 : Block 30 271 1 :=
  after_row 271 29 (by decide) s30a271u0

theorem row30a270n2 : Block 30 270 2 :=
  @merge 30 270 1 1 row30a270n1 row30a271n1

theorem row30a269n3 : Block 30 269 3 :=
  @merge 30 269 1 2 row30a269n1 row30a270n2

theorem row30a267n5 : Block 30 267 5 :=
  @merge 30 267 2 3 row30a267n2 row30a269n3

theorem row30a263n9 : Block 30 263 9 :=
  @merge 30 263 4 5 row30a263n4 row30a267n5

theorem row30a254n18 : Block 30 254 18 :=
  @merge 30 254 9 9 row30a254n9 row30a263n9

theorem row30a237n35 : Block 30 237 35 :=
  @merge 30 237 17 18 row30a237n17 row30a254n18

theorem s30a272u9 : After 30 272 9 20 :=
  after_end 272 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a272u9)

theorem s30a272u0 : After 30 272 0 29 :=
  after_step 272 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a272u0) s30a272u9

theorem row30a272n1 : Block 30 272 1 :=
  after_row 272 29 (by decide) s30a272u0

theorem s30a273u9 : After 30 273 9 20 :=
  after_end 273 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a273u9)

theorem s30a273u0 : After 30 273 0 29 :=
  after_step 273 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a273u0) s30a273u9

theorem row30a273n1 : Block 30 273 1 :=
  after_row 273 29 (by decide) s30a273u0

theorem row30a272n2 : Block 30 272 2 :=
  @merge 30 272 1 1 row30a272n1 row30a273n1

theorem s30a274u9 : After 30 274 9 20 :=
  after_end 274 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a274u9)

theorem s30a274u0 : After 30 274 0 29 :=
  after_step 274 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a274u0) s30a274u9

theorem row30a274n1 : Block 30 274 1 :=
  after_row 274 29 (by decide) s30a274u0

theorem s30a275u9 : After 30 275 9 20 :=
  after_end 275 9 20 (by decide) (by decide) (Light.liftFew Light.cs30a275u9)

theorem s30a275u0 : After 30 275 0 29 :=
  after_step 275 0 20 8 (by decide) (by decide) (Light.liftEarly Light.cs30a275u0) s30a275u9

theorem row30a275n1 : Block 30 275 1 :=
  after_row 275 29 (by decide) s30a275u0

theorem row30a274n2 : Block 30 274 2 :=
  @merge 30 274 1 1 row30a274n1 row30a275n1

theorem row30a272n4 : Block 30 272 4 :=
  @merge 30 272 2 2 row30a272n2 row30a274n2

theorem s30a276u8 : After 30 276 8 21 :=
  after_end 276 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a276u8)

theorem s30a276u0 : After 30 276 0 29 :=
  after_step 276 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a276u0) s30a276u8

theorem row30a276n1 : Block 30 276 1 :=
  after_row 276 29 (by decide) s30a276u0

theorem s30a277u8 : After 30 277 8 21 :=
  after_end 277 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a277u8)

theorem s30a277u0 : After 30 277 0 29 :=
  after_step 277 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a277u0) s30a277u8

theorem row30a277n1 : Block 30 277 1 :=
  after_row 277 29 (by decide) s30a277u0

theorem row30a276n2 : Block 30 276 2 :=
  @merge 30 276 1 1 row30a276n1 row30a277n1

theorem s30a278u8 : After 30 278 8 21 :=
  after_end 278 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a278u8)

theorem s30a278u0 : After 30 278 0 29 :=
  after_step 278 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a278u0) s30a278u8

theorem row30a278n1 : Block 30 278 1 :=
  after_row 278 29 (by decide) s30a278u0

theorem s30a279u8 : After 30 279 8 21 :=
  after_end 279 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a279u8)

theorem s30a279u0 : After 30 279 0 29 :=
  after_step 279 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a279u0) s30a279u8

theorem row30a279n1 : Block 30 279 1 :=
  after_row 279 29 (by decide) s30a279u0

theorem row30a278n2 : Block 30 278 2 :=
  @merge 30 278 1 1 row30a278n1 row30a279n1

theorem row30a276n4 : Block 30 276 4 :=
  @merge 30 276 2 2 row30a276n2 row30a278n2

theorem row30a272n8 : Block 30 272 8 :=
  @merge 30 272 4 4 row30a272n4 row30a276n4

theorem s30a280u8 : After 30 280 8 21 :=
  after_end 280 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a280u8)

theorem s30a280u0 : After 30 280 0 29 :=
  after_step 280 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a280u0) s30a280u8

theorem row30a280n1 : Block 30 280 1 :=
  after_row 280 29 (by decide) s30a280u0

theorem s30a281u8 : After 30 281 8 21 :=
  after_end 281 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a281u8)

theorem s30a281u0 : After 30 281 0 29 :=
  after_step 281 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a281u0) s30a281u8

theorem row30a281n1 : Block 30 281 1 :=
  after_row 281 29 (by decide) s30a281u0

theorem row30a280n2 : Block 30 280 2 :=
  @merge 30 280 1 1 row30a280n1 row30a281n1

theorem s30a282u8 : After 30 282 8 21 :=
  after_end 282 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a282u8)

theorem s30a282u0 : After 30 282 0 29 :=
  after_step 282 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a282u0) s30a282u8

theorem row30a282n1 : Block 30 282 1 :=
  after_row 282 29 (by decide) s30a282u0

theorem s30a283u8 : After 30 283 8 21 :=
  after_end 283 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a283u8)

theorem s30a283u0 : After 30 283 0 29 :=
  after_step 283 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a283u0) s30a283u8

theorem row30a283n1 : Block 30 283 1 :=
  after_row 283 29 (by decide) s30a283u0

theorem row30a282n2 : Block 30 282 2 :=
  @merge 30 282 1 1 row30a282n1 row30a283n1

theorem row30a280n4 : Block 30 280 4 :=
  @merge 30 280 2 2 row30a280n2 row30a282n2

theorem s30a284u8 : After 30 284 8 21 :=
  after_end 284 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a284u8)

theorem s30a284u0 : After 30 284 0 29 :=
  after_step 284 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a284u0) s30a284u8

theorem row30a284n1 : Block 30 284 1 :=
  after_row 284 29 (by decide) s30a284u0

theorem s30a285u8 : After 30 285 8 21 :=
  after_end 285 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a285u8)

theorem s30a285u0 : After 30 285 0 29 :=
  after_step 285 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a285u0) s30a285u8

theorem row30a285n1 : Block 30 285 1 :=
  after_row 285 29 (by decide) s30a285u0

theorem row30a284n2 : Block 30 284 2 :=
  @merge 30 284 1 1 row30a284n1 row30a285n1

theorem s30a286u8 : After 30 286 8 21 :=
  after_end 286 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a286u8)

theorem s30a286u0 : After 30 286 0 29 :=
  after_step 286 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a286u0) s30a286u8

theorem row30a286n1 : Block 30 286 1 :=
  after_row 286 29 (by decide) s30a286u0

theorem s30a287u8 : After 30 287 8 21 :=
  after_end 287 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a287u8)

theorem s30a287u0 : After 30 287 0 29 :=
  after_step 287 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a287u0) s30a287u8

theorem row30a287n1 : Block 30 287 1 :=
  after_row 287 29 (by decide) s30a287u0

theorem s30a288u8 : After 30 288 8 21 :=
  after_end 288 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a288u8)

theorem s30a288u0 : After 30 288 0 29 :=
  after_step 288 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a288u0) s30a288u8

theorem row30a288n1 : Block 30 288 1 :=
  after_row 288 29 (by decide) s30a288u0

theorem row30a287n2 : Block 30 287 2 :=
  @merge 30 287 1 1 row30a287n1 row30a288n1

theorem row30a286n3 : Block 30 286 3 :=
  @merge 30 286 1 2 row30a286n1 row30a287n2

theorem row30a284n5 : Block 30 284 5 :=
  @merge 30 284 2 3 row30a284n2 row30a286n3

theorem row30a280n9 : Block 30 280 9 :=
  @merge 30 280 4 5 row30a280n4 row30a284n5

theorem row30a272n17 : Block 30 272 17 :=
  @merge 30 272 8 9 row30a272n8 row30a280n9

theorem s30a289u8 : After 30 289 8 21 :=
  after_end 289 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a289u8)

theorem s30a289u0 : After 30 289 0 29 :=
  after_step 289 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a289u0) s30a289u8

theorem row30a289n1 : Block 30 289 1 :=
  after_row 289 29 (by decide) s30a289u0

theorem s30a290u8 : After 30 290 8 21 :=
  after_end 290 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a290u8)

theorem s30a290u0 : After 30 290 0 29 :=
  after_step 290 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a290u0) s30a290u8

theorem row30a290n1 : Block 30 290 1 :=
  after_row 290 29 (by decide) s30a290u0

theorem row30a289n2 : Block 30 289 2 :=
  @merge 30 289 1 1 row30a289n1 row30a290n1

theorem s30a291u8 : After 30 291 8 21 :=
  after_end 291 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a291u8)

theorem s30a291u0 : After 30 291 0 29 :=
  after_step 291 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a291u0) s30a291u8

theorem row30a291n1 : Block 30 291 1 :=
  after_row 291 29 (by decide) s30a291u0

theorem s30a292u8 : After 30 292 8 21 :=
  after_end 292 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a292u8)

theorem s30a292u0 : After 30 292 0 29 :=
  after_step 292 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a292u0) s30a292u8

theorem row30a292n1 : Block 30 292 1 :=
  after_row 292 29 (by decide) s30a292u0

theorem row30a291n2 : Block 30 291 2 :=
  @merge 30 291 1 1 row30a291n1 row30a292n1

theorem row30a289n4 : Block 30 289 4 :=
  @merge 30 289 2 2 row30a289n2 row30a291n2

theorem s30a293u8 : After 30 293 8 21 :=
  after_end 293 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a293u8)

theorem s30a293u0 : After 30 293 0 29 :=
  after_step 293 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a293u0) s30a293u8

theorem row30a293n1 : Block 30 293 1 :=
  after_row 293 29 (by decide) s30a293u0

theorem s30a294u8 : After 30 294 8 21 :=
  after_end 294 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a294u8)

theorem s30a294u0 : After 30 294 0 29 :=
  after_step 294 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a294u0) s30a294u8

theorem row30a294n1 : Block 30 294 1 :=
  after_row 294 29 (by decide) s30a294u0

theorem row30a293n2 : Block 30 293 2 :=
  @merge 30 293 1 1 row30a293n1 row30a294n1

theorem s30a295u8 : After 30 295 8 21 :=
  after_end 295 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a295u8)

theorem s30a295u0 : After 30 295 0 29 :=
  after_step 295 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a295u0) s30a295u8

theorem row30a295n1 : Block 30 295 1 :=
  after_row 295 29 (by decide) s30a295u0

theorem s30a296u8 : After 30 296 8 21 :=
  after_end 296 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a296u8)

theorem s30a296u0 : After 30 296 0 29 :=
  after_step 296 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a296u0) s30a296u8

theorem row30a296n1 : Block 30 296 1 :=
  after_row 296 29 (by decide) s30a296u0

theorem s30a297u8 : After 30 297 8 21 :=
  after_end 297 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a297u8)

theorem s30a297u0 : After 30 297 0 29 :=
  after_step 297 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a297u0) s30a297u8

theorem row30a297n1 : Block 30 297 1 :=
  after_row 297 29 (by decide) s30a297u0

theorem row30a296n2 : Block 30 296 2 :=
  @merge 30 296 1 1 row30a296n1 row30a297n1

theorem row30a295n3 : Block 30 295 3 :=
  @merge 30 295 1 2 row30a295n1 row30a296n2

theorem row30a293n5 : Block 30 293 5 :=
  @merge 30 293 2 3 row30a293n2 row30a295n3

theorem row30a289n9 : Block 30 289 9 :=
  @merge 30 289 4 5 row30a289n4 row30a293n5

theorem s30a298u8 : After 30 298 8 21 :=
  after_end 298 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a298u8)

theorem s30a298u0 : After 30 298 0 29 :=
  after_step 298 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a298u0) s30a298u8

theorem row30a298n1 : Block 30 298 1 :=
  after_row 298 29 (by decide) s30a298u0

theorem s30a299u8 : After 30 299 8 21 :=
  after_end 299 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a299u8)

theorem s30a299u0 : After 30 299 0 29 :=
  after_step 299 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a299u0) s30a299u8

theorem row30a299n1 : Block 30 299 1 :=
  after_row 299 29 (by decide) s30a299u0

theorem row30a298n2 : Block 30 298 2 :=
  @merge 30 298 1 1 row30a298n1 row30a299n1

theorem s30a300u8 : After 30 300 8 21 :=
  after_end 300 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a300u8)

theorem s30a300u0 : After 30 300 0 29 :=
  after_step 300 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a300u0) s30a300u8

theorem row30a300n1 : Block 30 300 1 :=
  after_row 300 29 (by decide) s30a300u0

theorem s30a301u8 : After 30 301 8 21 :=
  after_end 301 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a301u8)

theorem s30a301u0 : After 30 301 0 29 :=
  after_step 301 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a301u0) s30a301u8

theorem row30a301n1 : Block 30 301 1 :=
  after_row 301 29 (by decide) s30a301u0

theorem row30a300n2 : Block 30 300 2 :=
  @merge 30 300 1 1 row30a300n1 row30a301n1

theorem row30a298n4 : Block 30 298 4 :=
  @merge 30 298 2 2 row30a298n2 row30a300n2

theorem s30a302u8 : After 30 302 8 21 :=
  after_end 302 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a302u8)

theorem s30a302u0 : After 30 302 0 29 :=
  after_step 302 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a302u0) s30a302u8

theorem row30a302n1 : Block 30 302 1 :=
  after_row 302 29 (by decide) s30a302u0

theorem s30a303u8 : After 30 303 8 21 :=
  after_end 303 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a303u8)

theorem s30a303u0 : After 30 303 0 29 :=
  after_step 303 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a303u0) s30a303u8

theorem row30a303n1 : Block 30 303 1 :=
  after_row 303 29 (by decide) s30a303u0

theorem row30a302n2 : Block 30 302 2 :=
  @merge 30 302 1 1 row30a302n1 row30a303n1

theorem s30a304u8 : After 30 304 8 21 :=
  after_end 304 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a304u8)

theorem s30a304u0 : After 30 304 0 29 :=
  after_step 304 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a304u0) s30a304u8

theorem row30a304n1 : Block 30 304 1 :=
  after_row 304 29 (by decide) s30a304u0

theorem s30a305u8 : After 30 305 8 21 :=
  after_end 305 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a305u8)

theorem s30a305u0 : After 30 305 0 29 :=
  after_step 305 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a305u0) s30a305u8

theorem row30a305n1 : Block 30 305 1 :=
  after_row 305 29 (by decide) s30a305u0

theorem s30a306u8 : After 30 306 8 21 :=
  after_end 306 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a306u8)

theorem s30a306u0 : After 30 306 0 29 :=
  after_step 306 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a306u0) s30a306u8

theorem row30a306n1 : Block 30 306 1 :=
  after_row 306 29 (by decide) s30a306u0

theorem row30a305n2 : Block 30 305 2 :=
  @merge 30 305 1 1 row30a305n1 row30a306n1

theorem row30a304n3 : Block 30 304 3 :=
  @merge 30 304 1 2 row30a304n1 row30a305n2

theorem row30a302n5 : Block 30 302 5 :=
  @merge 30 302 2 3 row30a302n2 row30a304n3

theorem row30a298n9 : Block 30 298 9 :=
  @merge 30 298 4 5 row30a298n4 row30a302n5

theorem row30a289n18 : Block 30 289 18 :=
  @merge 30 289 9 9 row30a289n9 row30a298n9

theorem row30a272n35 : Block 30 272 35 :=
  @merge 30 272 17 18 row30a272n17 row30a289n18

theorem s30a307u8 : After 30 307 8 21 :=
  after_end 307 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a307u8)

theorem s30a307u0 : After 30 307 0 29 :=
  after_step 307 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a307u0) s30a307u8

theorem row30a307n1 : Block 30 307 1 :=
  after_row 307 29 (by decide) s30a307u0

theorem s30a308u8 : After 30 308 8 21 :=
  after_end 308 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a308u8)

theorem s30a308u0 : After 30 308 0 29 :=
  after_step 308 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a308u0) s30a308u8

theorem row30a308n1 : Block 30 308 1 :=
  after_row 308 29 (by decide) s30a308u0

theorem row30a307n2 : Block 30 307 2 :=
  @merge 30 307 1 1 row30a307n1 row30a308n1

theorem s30a309u8 : After 30 309 8 21 :=
  after_end 309 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a309u8)

theorem s30a309u0 : After 30 309 0 29 :=
  after_step 309 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a309u0) s30a309u8

theorem row30a309n1 : Block 30 309 1 :=
  after_row 309 29 (by decide) s30a309u0

theorem s30a310u8 : After 30 310 8 21 :=
  after_end 310 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a310u8)

theorem s30a310u0 : After 30 310 0 29 :=
  after_step 310 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a310u0) s30a310u8

theorem row30a310n1 : Block 30 310 1 :=
  after_row 310 29 (by decide) s30a310u0

theorem row30a309n2 : Block 30 309 2 :=
  @merge 30 309 1 1 row30a309n1 row30a310n1

theorem row30a307n4 : Block 30 307 4 :=
  @merge 30 307 2 2 row30a307n2 row30a309n2

theorem s30a311u8 : After 30 311 8 21 :=
  after_end 311 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a311u8)

theorem s30a311u0 : After 30 311 0 29 :=
  after_step 311 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a311u0) s30a311u8

theorem row30a311n1 : Block 30 311 1 :=
  after_row 311 29 (by decide) s30a311u0

theorem s30a312u8 : After 30 312 8 21 :=
  after_end 312 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a312u8)

theorem s30a312u0 : After 30 312 0 29 :=
  after_step 312 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a312u0) s30a312u8

theorem row30a312n1 : Block 30 312 1 :=
  after_row 312 29 (by decide) s30a312u0

theorem row30a311n2 : Block 30 311 2 :=
  @merge 30 311 1 1 row30a311n1 row30a312n1

theorem s30a313u8 : After 30 313 8 21 :=
  after_end 313 8 21 (by decide) (by decide) (Light.liftFew Light.cs30a313u8)

theorem s30a313u0 : After 30 313 0 29 :=
  after_step 313 0 21 7 (by decide) (by decide) (Light.liftEarly Light.cs30a313u0) s30a313u8

theorem row30a313n1 : Block 30 313 1 :=
  after_row 313 29 (by decide) s30a313u0

theorem s30a314u7 : After 30 314 7 22 :=
  after_end 314 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a314u7)

theorem s30a314u0 : After 30 314 0 29 :=
  after_step 314 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a314u0) s30a314u7

theorem row30a314n1 : Block 30 314 1 :=
  after_row 314 29 (by decide) s30a314u0

theorem row30a313n2 : Block 30 313 2 :=
  @merge 30 313 1 1 row30a313n1 row30a314n1

theorem row30a311n4 : Block 30 311 4 :=
  @merge 30 311 2 2 row30a311n2 row30a313n2

theorem row30a307n8 : Block 30 307 8 :=
  @merge 30 307 4 4 row30a307n4 row30a311n4

theorem s30a315u7 : After 30 315 7 22 :=
  after_end 315 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a315u7)

theorem s30a315u0 : After 30 315 0 29 :=
  after_step 315 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a315u0) s30a315u7

theorem row30a315n1 : Block 30 315 1 :=
  after_row 315 29 (by decide) s30a315u0

theorem s30a316u7 : After 30 316 7 22 :=
  after_end 316 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a316u7)

theorem s30a316u0 : After 30 316 0 29 :=
  after_step 316 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a316u0) s30a316u7

theorem row30a316n1 : Block 30 316 1 :=
  after_row 316 29 (by decide) s30a316u0

theorem row30a315n2 : Block 30 315 2 :=
  @merge 30 315 1 1 row30a315n1 row30a316n1

theorem s30a317u7 : After 30 317 7 22 :=
  after_end 317 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a317u7)

theorem s30a317u0 : After 30 317 0 29 :=
  after_step 317 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a317u0) s30a317u7

theorem row30a317n1 : Block 30 317 1 :=
  after_row 317 29 (by decide) s30a317u0

theorem s30a318u7 : After 30 318 7 22 :=
  after_end 318 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a318u7)

theorem s30a318u0 : After 30 318 0 29 :=
  after_step 318 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a318u0) s30a318u7

theorem row30a318n1 : Block 30 318 1 :=
  after_row 318 29 (by decide) s30a318u0

theorem row30a317n2 : Block 30 317 2 :=
  @merge 30 317 1 1 row30a317n1 row30a318n1

theorem row30a315n4 : Block 30 315 4 :=
  @merge 30 315 2 2 row30a315n2 row30a317n2

theorem s30a319u7 : After 30 319 7 22 :=
  after_end 319 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a319u7)

theorem s30a319u0 : After 30 319 0 29 :=
  after_step 319 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a319u0) s30a319u7

theorem row30a319n1 : Block 30 319 1 :=
  after_row 319 29 (by decide) s30a319u0

theorem s30a320u7 : After 30 320 7 22 :=
  after_end 320 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a320u7)

theorem s30a320u0 : After 30 320 0 29 :=
  after_step 320 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a320u0) s30a320u7

theorem row30a320n1 : Block 30 320 1 :=
  after_row 320 29 (by decide) s30a320u0

theorem row30a319n2 : Block 30 319 2 :=
  @merge 30 319 1 1 row30a319n1 row30a320n1

theorem s30a321u7 : After 30 321 7 22 :=
  after_end 321 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a321u7)

theorem s30a321u0 : After 30 321 0 29 :=
  after_step 321 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a321u0) s30a321u7

theorem row30a321n1 : Block 30 321 1 :=
  after_row 321 29 (by decide) s30a321u0

theorem s30a322u7 : After 30 322 7 22 :=
  after_end 322 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a322u7)

theorem s30a322u0 : After 30 322 0 29 :=
  after_step 322 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a322u0) s30a322u7

theorem row30a322n1 : Block 30 322 1 :=
  after_row 322 29 (by decide) s30a322u0

theorem s30a323u7 : After 30 323 7 22 :=
  after_end 323 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a323u7)

theorem s30a323u0 : After 30 323 0 29 :=
  after_step 323 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a323u0) s30a323u7

theorem row30a323n1 : Block 30 323 1 :=
  after_row 323 29 (by decide) s30a323u0

theorem row30a322n2 : Block 30 322 2 :=
  @merge 30 322 1 1 row30a322n1 row30a323n1

theorem row30a321n3 : Block 30 321 3 :=
  @merge 30 321 1 2 row30a321n1 row30a322n2

theorem row30a319n5 : Block 30 319 5 :=
  @merge 30 319 2 3 row30a319n2 row30a321n3

theorem row30a315n9 : Block 30 315 9 :=
  @merge 30 315 4 5 row30a315n4 row30a319n5

theorem row30a307n17 : Block 30 307 17 :=
  @merge 30 307 8 9 row30a307n8 row30a315n9

theorem s30a324u7 : After 30 324 7 22 :=
  after_end 324 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a324u7)

theorem s30a324u0 : After 30 324 0 29 :=
  after_step 324 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a324u0) s30a324u7

theorem row30a324n1 : Block 30 324 1 :=
  after_row 324 29 (by decide) s30a324u0

theorem s30a325u7 : After 30 325 7 22 :=
  after_end 325 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a325u7)

theorem s30a325u0 : After 30 325 0 29 :=
  after_step 325 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a325u0) s30a325u7

theorem row30a325n1 : Block 30 325 1 :=
  after_row 325 29 (by decide) s30a325u0

theorem row30a324n2 : Block 30 324 2 :=
  @merge 30 324 1 1 row30a324n1 row30a325n1

theorem s30a326u7 : After 30 326 7 22 :=
  after_end 326 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a326u7)

theorem s30a326u0 : After 30 326 0 29 :=
  after_step 326 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a326u0) s30a326u7

theorem row30a326n1 : Block 30 326 1 :=
  after_row 326 29 (by decide) s30a326u0

theorem s30a327u7 : After 30 327 7 22 :=
  after_end 327 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a327u7)

theorem s30a327u0 : After 30 327 0 29 :=
  after_step 327 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a327u0) s30a327u7

theorem row30a327n1 : Block 30 327 1 :=
  after_row 327 29 (by decide) s30a327u0

theorem row30a326n2 : Block 30 326 2 :=
  @merge 30 326 1 1 row30a326n1 row30a327n1

theorem row30a324n4 : Block 30 324 4 :=
  @merge 30 324 2 2 row30a324n2 row30a326n2

theorem s30a328u7 : After 30 328 7 22 :=
  after_end 328 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a328u7)

theorem s30a328u0 : After 30 328 0 29 :=
  after_step 328 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a328u0) s30a328u7

theorem row30a328n1 : Block 30 328 1 :=
  after_row 328 29 (by decide) s30a328u0

theorem s30a329u7 : After 30 329 7 22 :=
  after_end 329 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a329u7)

theorem s30a329u0 : After 30 329 0 29 :=
  after_step 329 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a329u0) s30a329u7

theorem row30a329n1 : Block 30 329 1 :=
  after_row 329 29 (by decide) s30a329u0

theorem row30a328n2 : Block 30 328 2 :=
  @merge 30 328 1 1 row30a328n1 row30a329n1

theorem s30a330u7 : After 30 330 7 22 :=
  after_end 330 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a330u7)

theorem s30a330u0 : After 30 330 0 29 :=
  after_step 330 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a330u0) s30a330u7

theorem row30a330n1 : Block 30 330 1 :=
  after_row 330 29 (by decide) s30a330u0

theorem s30a331u7 : After 30 331 7 22 :=
  after_end 331 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a331u7)

theorem s30a331u0 : After 30 331 0 29 :=
  after_step 331 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a331u0) s30a331u7

theorem row30a331n1 : Block 30 331 1 :=
  after_row 331 29 (by decide) s30a331u0

theorem s30a332u7 : After 30 332 7 22 :=
  after_end 332 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a332u7)

theorem s30a332u0 : After 30 332 0 29 :=
  after_step 332 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a332u0) s30a332u7

theorem row30a332n1 : Block 30 332 1 :=
  after_row 332 29 (by decide) s30a332u0

theorem row30a331n2 : Block 30 331 2 :=
  @merge 30 331 1 1 row30a331n1 row30a332n1

theorem row30a330n3 : Block 30 330 3 :=
  @merge 30 330 1 2 row30a330n1 row30a331n2

theorem row30a328n5 : Block 30 328 5 :=
  @merge 30 328 2 3 row30a328n2 row30a330n3

theorem row30a324n9 : Block 30 324 9 :=
  @merge 30 324 4 5 row30a324n4 row30a328n5

theorem s30a333u7 : After 30 333 7 22 :=
  after_end 333 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a333u7)

theorem s30a333u0 : After 30 333 0 29 :=
  after_step 333 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a333u0) s30a333u7

theorem row30a333n1 : Block 30 333 1 :=
  after_row 333 29 (by decide) s30a333u0

theorem s30a334u7 : After 30 334 7 22 :=
  after_end 334 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a334u7)

theorem s30a334u0 : After 30 334 0 29 :=
  after_step 334 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a334u0) s30a334u7

theorem row30a334n1 : Block 30 334 1 :=
  after_row 334 29 (by decide) s30a334u0

theorem row30a333n2 : Block 30 333 2 :=
  @merge 30 333 1 1 row30a333n1 row30a334n1

theorem s30a335u7 : After 30 335 7 22 :=
  after_end 335 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a335u7)

theorem s30a335u0 : After 30 335 0 29 :=
  after_step 335 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a335u0) s30a335u7

theorem row30a335n1 : Block 30 335 1 :=
  after_row 335 29 (by decide) s30a335u0

theorem s30a336u7 : After 30 336 7 22 :=
  after_end 336 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a336u7)

theorem s30a336u0 : After 30 336 0 29 :=
  after_step 336 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a336u0) s30a336u7

theorem row30a336n1 : Block 30 336 1 :=
  after_row 336 29 (by decide) s30a336u0

theorem row30a335n2 : Block 30 335 2 :=
  @merge 30 335 1 1 row30a335n1 row30a336n1

theorem row30a333n4 : Block 30 333 4 :=
  @merge 30 333 2 2 row30a333n2 row30a335n2

theorem s30a337u7 : After 30 337 7 22 :=
  after_end 337 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a337u7)

theorem s30a337u0 : After 30 337 0 29 :=
  after_step 337 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a337u0) s30a337u7

theorem row30a337n1 : Block 30 337 1 :=
  after_row 337 29 (by decide) s30a337u0

theorem s30a338u7 : After 30 338 7 22 :=
  after_end 338 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a338u7)

theorem s30a338u0 : After 30 338 0 29 :=
  after_step 338 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a338u0) s30a338u7

theorem row30a338n1 : Block 30 338 1 :=
  after_row 338 29 (by decide) s30a338u0

theorem row30a337n2 : Block 30 337 2 :=
  @merge 30 337 1 1 row30a337n1 row30a338n1

theorem s30a339u7 : After 30 339 7 22 :=
  after_end 339 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a339u7)

theorem s30a339u0 : After 30 339 0 29 :=
  after_step 339 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a339u0) s30a339u7

theorem row30a339n1 : Block 30 339 1 :=
  after_row 339 29 (by decide) s30a339u0

theorem s30a340u7 : After 30 340 7 22 :=
  after_end 340 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a340u7)

theorem s30a340u0 : After 30 340 0 29 :=
  after_step 340 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a340u0) s30a340u7

theorem row30a340n1 : Block 30 340 1 :=
  after_row 340 29 (by decide) s30a340u0

theorem s30a341u7 : After 30 341 7 22 :=
  after_end 341 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a341u7)

theorem s30a341u0 : After 30 341 0 29 :=
  after_step 341 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a341u0) s30a341u7

theorem row30a341n1 : Block 30 341 1 :=
  after_row 341 29 (by decide) s30a341u0

theorem row30a340n2 : Block 30 340 2 :=
  @merge 30 340 1 1 row30a340n1 row30a341n1

theorem row30a339n3 : Block 30 339 3 :=
  @merge 30 339 1 2 row30a339n1 row30a340n2

theorem row30a337n5 : Block 30 337 5 :=
  @merge 30 337 2 3 row30a337n2 row30a339n3

theorem row30a333n9 : Block 30 333 9 :=
  @merge 30 333 4 5 row30a333n4 row30a337n5

theorem row30a324n18 : Block 30 324 18 :=
  @merge 30 324 9 9 row30a324n9 row30a333n9

theorem row30a307n35 : Block 30 307 35 :=
  @merge 30 307 17 18 row30a307n17 row30a324n18

theorem s30a342u7 : After 30 342 7 22 :=
  after_end 342 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a342u7)

theorem s30a342u0 : After 30 342 0 29 :=
  after_step 342 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a342u0) s30a342u7

theorem row30a342n1 : Block 30 342 1 :=
  after_row 342 29 (by decide) s30a342u0

theorem s30a343u7 : After 30 343 7 22 :=
  after_end 343 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a343u7)

theorem s30a343u0 : After 30 343 0 29 :=
  after_step 343 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a343u0) s30a343u7

theorem row30a343n1 : Block 30 343 1 :=
  after_row 343 29 (by decide) s30a343u0

theorem row30a342n2 : Block 30 342 2 :=
  @merge 30 342 1 1 row30a342n1 row30a343n1

theorem s30a344u7 : After 30 344 7 22 :=
  after_end 344 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a344u7)

theorem s30a344u0 : After 30 344 0 29 :=
  after_step 344 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a344u0) s30a344u7

theorem row30a344n1 : Block 30 344 1 :=
  after_row 344 29 (by decide) s30a344u0

theorem s30a345u7 : After 30 345 7 22 :=
  after_end 345 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a345u7)

theorem s30a345u0 : After 30 345 0 29 :=
  after_step 345 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a345u0) s30a345u7

theorem row30a345n1 : Block 30 345 1 :=
  after_row 345 29 (by decide) s30a345u0

theorem row30a344n2 : Block 30 344 2 :=
  @merge 30 344 1 1 row30a344n1 row30a345n1

theorem row30a342n4 : Block 30 342 4 :=
  @merge 30 342 2 2 row30a342n2 row30a344n2

theorem s30a346u7 : After 30 346 7 22 :=
  after_end 346 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a346u7)

theorem s30a346u0 : After 30 346 0 29 :=
  after_step 346 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a346u0) s30a346u7

theorem row30a346n1 : Block 30 346 1 :=
  after_row 346 29 (by decide) s30a346u0

theorem s30a347u7 : After 30 347 7 22 :=
  after_end 347 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a347u7)

theorem s30a347u0 : After 30 347 0 29 :=
  after_step 347 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a347u0) s30a347u7

theorem row30a347n1 : Block 30 347 1 :=
  after_row 347 29 (by decide) s30a347u0

theorem row30a346n2 : Block 30 346 2 :=
  @merge 30 346 1 1 row30a346n1 row30a347n1

theorem s30a348u7 : After 30 348 7 22 :=
  after_end 348 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a348u7)

theorem s30a348u0 : After 30 348 0 29 :=
  after_step 348 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a348u0) s30a348u7

theorem row30a348n1 : Block 30 348 1 :=
  after_row 348 29 (by decide) s30a348u0

theorem s30a349u7 : After 30 349 7 22 :=
  after_end 349 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a349u7)

theorem s30a349u0 : After 30 349 0 29 :=
  after_step 349 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a349u0) s30a349u7

theorem row30a349n1 : Block 30 349 1 :=
  after_row 349 29 (by decide) s30a349u0

theorem row30a348n2 : Block 30 348 2 :=
  @merge 30 348 1 1 row30a348n1 row30a349n1

theorem row30a346n4 : Block 30 346 4 :=
  @merge 30 346 2 2 row30a346n2 row30a348n2

theorem row30a342n8 : Block 30 342 8 :=
  @merge 30 342 4 4 row30a342n4 row30a346n4

theorem s30a350u7 : After 30 350 7 22 :=
  after_end 350 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a350u7)

theorem s30a350u0 : After 30 350 0 29 :=
  after_step 350 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a350u0) s30a350u7

theorem row30a350n1 : Block 30 350 1 :=
  after_row 350 29 (by decide) s30a350u0

theorem s30a351u7 : After 30 351 7 22 :=
  after_end 351 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a351u7)

theorem s30a351u0 : After 30 351 0 29 :=
  after_step 351 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a351u0) s30a351u7

theorem row30a351n1 : Block 30 351 1 :=
  after_row 351 29 (by decide) s30a351u0

theorem row30a350n2 : Block 30 350 2 :=
  @merge 30 350 1 1 row30a350n1 row30a351n1

theorem s30a352u7 : After 30 352 7 22 :=
  after_end 352 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a352u7)

theorem s30a352u0 : After 30 352 0 29 :=
  after_step 352 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a352u0) s30a352u7

theorem row30a352n1 : Block 30 352 1 :=
  after_row 352 29 (by decide) s30a352u0

theorem s30a353u7 : After 30 353 7 22 :=
  after_end 353 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a353u7)

theorem s30a353u0 : After 30 353 0 29 :=
  after_step 353 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a353u0) s30a353u7

theorem row30a353n1 : Block 30 353 1 :=
  after_row 353 29 (by decide) s30a353u0

theorem row30a352n2 : Block 30 352 2 :=
  @merge 30 352 1 1 row30a352n1 row30a353n1

theorem row30a350n4 : Block 30 350 4 :=
  @merge 30 350 2 2 row30a350n2 row30a352n2

theorem s30a354u7 : After 30 354 7 22 :=
  after_end 354 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a354u7)

theorem s30a354u0 : After 30 354 0 29 :=
  after_step 354 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a354u0) s30a354u7

theorem row30a354n1 : Block 30 354 1 :=
  after_row 354 29 (by decide) s30a354u0

theorem s30a355u7 : After 30 355 7 22 :=
  after_end 355 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a355u7)

theorem s30a355u0 : After 30 355 0 29 :=
  after_step 355 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a355u0) s30a355u7

theorem row30a355n1 : Block 30 355 1 :=
  after_row 355 29 (by decide) s30a355u0

theorem row30a354n2 : Block 30 354 2 :=
  @merge 30 354 1 1 row30a354n1 row30a355n1

theorem s30a356u7 : After 30 356 7 22 :=
  after_end 356 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a356u7)

theorem s30a356u0 : After 30 356 0 29 :=
  after_step 356 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a356u0) s30a356u7

theorem row30a356n1 : Block 30 356 1 :=
  after_row 356 29 (by decide) s30a356u0

theorem s30a357u7 : After 30 357 7 22 :=
  after_end 357 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a357u7)

theorem s30a357u0 : After 30 357 0 29 :=
  after_step 357 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a357u0) s30a357u7

theorem row30a357n1 : Block 30 357 1 :=
  after_row 357 29 (by decide) s30a357u0

theorem s30a358u7 : After 30 358 7 22 :=
  after_end 358 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a358u7)

theorem s30a358u0 : After 30 358 0 29 :=
  after_step 358 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a358u0) s30a358u7

theorem row30a358n1 : Block 30 358 1 :=
  after_row 358 29 (by decide) s30a358u0

theorem row30a357n2 : Block 30 357 2 :=
  @merge 30 357 1 1 row30a357n1 row30a358n1

theorem row30a356n3 : Block 30 356 3 :=
  @merge 30 356 1 2 row30a356n1 row30a357n2

theorem row30a354n5 : Block 30 354 5 :=
  @merge 30 354 2 3 row30a354n2 row30a356n3

theorem row30a350n9 : Block 30 350 9 :=
  @merge 30 350 4 5 row30a350n4 row30a354n5

theorem row30a342n17 : Block 30 342 17 :=
  @merge 30 342 8 9 row30a342n8 row30a350n9

theorem s30a359u7 : After 30 359 7 22 :=
  after_end 359 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a359u7)

theorem s30a359u0 : After 30 359 0 29 :=
  after_step 359 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a359u0) s30a359u7

theorem row30a359n1 : Block 30 359 1 :=
  after_row 359 29 (by decide) s30a359u0

theorem s30a360u7 : After 30 360 7 22 :=
  after_end 360 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a360u7)

theorem s30a360u0 : After 30 360 0 29 :=
  after_step 360 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a360u0) s30a360u7

theorem row30a360n1 : Block 30 360 1 :=
  after_row 360 29 (by decide) s30a360u0

theorem row30a359n2 : Block 30 359 2 :=
  @merge 30 359 1 1 row30a359n1 row30a360n1

theorem s30a361u7 : After 30 361 7 22 :=
  after_end 361 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a361u7)

theorem s30a361u0 : After 30 361 0 29 :=
  after_step 361 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a361u0) s30a361u7

theorem row30a361n1 : Block 30 361 1 :=
  after_row 361 29 (by decide) s30a361u0

theorem s30a362u7 : After 30 362 7 22 :=
  after_end 362 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a362u7)

theorem s30a362u0 : After 30 362 0 29 :=
  after_step 362 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a362u0) s30a362u7

theorem row30a362n1 : Block 30 362 1 :=
  after_row 362 29 (by decide) s30a362u0

theorem row30a361n2 : Block 30 361 2 :=
  @merge 30 361 1 1 row30a361n1 row30a362n1

theorem row30a359n4 : Block 30 359 4 :=
  @merge 30 359 2 2 row30a359n2 row30a361n2

theorem s30a363u7 : After 30 363 7 22 :=
  after_end 363 7 22 (by decide) (by decide) (Light.liftFew Light.cs30a363u7)

theorem s30a363u0 : After 30 363 0 29 :=
  after_step 363 0 22 6 (by decide) (by decide) (Light.liftEarly Light.cs30a363u0) s30a363u7

theorem row30a363n1 : Block 30 363 1 :=
  after_row 363 29 (by decide) s30a363u0

theorem s30a364u6 : After 30 364 6 23 :=
  after_end 364 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a364u6)

theorem s30a364u0 : After 30 364 0 29 :=
  after_step 364 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a364u0) s30a364u6

theorem row30a364n1 : Block 30 364 1 :=
  after_row 364 29 (by decide) s30a364u0

theorem row30a363n2 : Block 30 363 2 :=
  @merge 30 363 1 1 row30a363n1 row30a364n1

theorem s30a365u6 : After 30 365 6 23 :=
  after_end 365 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a365u6)

theorem s30a365u0 : After 30 365 0 29 :=
  after_step 365 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a365u0) s30a365u6

theorem row30a365n1 : Block 30 365 1 :=
  after_row 365 29 (by decide) s30a365u0

theorem s30a366u6 : After 30 366 6 23 :=
  after_end 366 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a366u6)

theorem s30a366u0 : After 30 366 0 29 :=
  after_step 366 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a366u0) s30a366u6

theorem row30a366n1 : Block 30 366 1 :=
  after_row 366 29 (by decide) s30a366u0

theorem s30a367u6 : After 30 367 6 23 :=
  after_end 367 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a367u6)

theorem s30a367u0 : After 30 367 0 29 :=
  after_step 367 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a367u0) s30a367u6

theorem row30a367n1 : Block 30 367 1 :=
  after_row 367 29 (by decide) s30a367u0

theorem row30a366n2 : Block 30 366 2 :=
  @merge 30 366 1 1 row30a366n1 row30a367n1

theorem row30a365n3 : Block 30 365 3 :=
  @merge 30 365 1 2 row30a365n1 row30a366n2

theorem row30a363n5 : Block 30 363 5 :=
  @merge 30 363 2 3 row30a363n2 row30a365n3

theorem row30a359n9 : Block 30 359 9 :=
  @merge 30 359 4 5 row30a359n4 row30a363n5

theorem s30a368u6 : After 30 368 6 23 :=
  after_end 368 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a368u6)

theorem s30a368u0 : After 30 368 0 29 :=
  after_step 368 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a368u0) s30a368u6

theorem row30a368n1 : Block 30 368 1 :=
  after_row 368 29 (by decide) s30a368u0

theorem s30a369u6 : After 30 369 6 23 :=
  after_end 369 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a369u6)

theorem s30a369u0 : After 30 369 0 29 :=
  after_step 369 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a369u0) s30a369u6

theorem row30a369n1 : Block 30 369 1 :=
  after_row 369 29 (by decide) s30a369u0

theorem row30a368n2 : Block 30 368 2 :=
  @merge 30 368 1 1 row30a368n1 row30a369n1

theorem s30a370u6 : After 30 370 6 23 :=
  after_end 370 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a370u6)

theorem s30a370u0 : After 30 370 0 29 :=
  after_step 370 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a370u0) s30a370u6

theorem row30a370n1 : Block 30 370 1 :=
  after_row 370 29 (by decide) s30a370u0

theorem s30a371u6 : After 30 371 6 23 :=
  after_end 371 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a371u6)

theorem s30a371u0 : After 30 371 0 29 :=
  after_step 371 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a371u0) s30a371u6

theorem row30a371n1 : Block 30 371 1 :=
  after_row 371 29 (by decide) s30a371u0

theorem row30a370n2 : Block 30 370 2 :=
  @merge 30 370 1 1 row30a370n1 row30a371n1

theorem row30a368n4 : Block 30 368 4 :=
  @merge 30 368 2 2 row30a368n2 row30a370n2

theorem s30a372u6 : After 30 372 6 23 :=
  after_end 372 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a372u6)

theorem s30a372u0 : After 30 372 0 29 :=
  after_step 372 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a372u0) s30a372u6

theorem row30a372n1 : Block 30 372 1 :=
  after_row 372 29 (by decide) s30a372u0

theorem s30a373u6 : After 30 373 6 23 :=
  after_end 373 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a373u6)

theorem s30a373u0 : After 30 373 0 29 :=
  after_step 373 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a373u0) s30a373u6

theorem row30a373n1 : Block 30 373 1 :=
  after_row 373 29 (by decide) s30a373u0

theorem row30a372n2 : Block 30 372 2 :=
  @merge 30 372 1 1 row30a372n1 row30a373n1

theorem s30a374u6 : After 30 374 6 23 :=
  after_end 374 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a374u6)

theorem s30a374u0 : After 30 374 0 29 :=
  after_step 374 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a374u0) s30a374u6

theorem row30a374n1 : Block 30 374 1 :=
  after_row 374 29 (by decide) s30a374u0

theorem s30a375u6 : After 30 375 6 23 :=
  after_end 375 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a375u6)

theorem s30a375u0 : After 30 375 0 29 :=
  after_step 375 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a375u0) s30a375u6

theorem row30a375n1 : Block 30 375 1 :=
  after_row 375 29 (by decide) s30a375u0

theorem s30a376u6 : After 30 376 6 23 :=
  after_end 376 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a376u6)

theorem s30a376u0 : After 30 376 0 29 :=
  after_step 376 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a376u0) s30a376u6

theorem row30a376n1 : Block 30 376 1 :=
  after_row 376 29 (by decide) s30a376u0

theorem row30a375n2 : Block 30 375 2 :=
  @merge 30 375 1 1 row30a375n1 row30a376n1

theorem row30a374n3 : Block 30 374 3 :=
  @merge 30 374 1 2 row30a374n1 row30a375n2

theorem row30a372n5 : Block 30 372 5 :=
  @merge 30 372 2 3 row30a372n2 row30a374n3

theorem row30a368n9 : Block 30 368 9 :=
  @merge 30 368 4 5 row30a368n4 row30a372n5

theorem row30a359n18 : Block 30 359 18 :=
  @merge 30 359 9 9 row30a359n9 row30a368n9

theorem row30a342n35 : Block 30 342 35 :=
  @merge 30 342 17 18 row30a342n17 row30a359n18

theorem s30a377u6 : After 30 377 6 23 :=
  after_end 377 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a377u6)

theorem s30a377u0 : After 30 377 0 29 :=
  after_step 377 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a377u0) s30a377u6

theorem row30a377n1 : Block 30 377 1 :=
  after_row 377 29 (by decide) s30a377u0

theorem s30a378u6 : After 30 378 6 23 :=
  after_end 378 6 23 (by decide) (by decide) (Light.liftFew Light.cs30a378u6)

theorem s30a378u0 : After 30 378 0 29 :=
  after_step 378 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a378u0) s30a378u6

theorem row30a378n1 : Block 30 378 1 :=
  after_row 378 29 (by decide) s30a378u0

theorem row30a377n2 : Block 30 377 2 :=
  @merge 30 377 1 1 row30a377n1 row30a378n1

theorem s30a379u14 : After 30 379 14 15 :=
  after_end 379 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a379u14)

theorem s30a379u6 : After 30 379 6 23 :=
  after_step 379 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a379u6) s30a379u14

theorem s30a379u0 : After 30 379 0 29 :=
  after_step 379 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a379u0) s30a379u6

theorem row30a379n1 : Block 30 379 1 :=
  after_row 379 29 (by decide) s30a379u0

theorem s30a380u14 : After 30 380 14 15 :=
  after_end 380 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a380u14)

theorem s30a380u6 : After 30 380 6 23 :=
  after_step 380 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a380u6) s30a380u14

theorem s30a380u0 : After 30 380 0 29 :=
  after_step 380 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a380u0) s30a380u6

theorem row30a380n1 : Block 30 380 1 :=
  after_row 380 29 (by decide) s30a380u0

theorem row30a379n2 : Block 30 379 2 :=
  @merge 30 379 1 1 row30a379n1 row30a380n1

theorem row30a377n4 : Block 30 377 4 :=
  @merge 30 377 2 2 row30a377n2 row30a379n2

theorem s30a381u14 : After 30 381 14 15 :=
  after_end 381 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a381u14)

theorem s30a381u6 : After 30 381 6 23 :=
  after_step 381 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a381u6) s30a381u14

theorem s30a381u0 : After 30 381 0 29 :=
  after_step 381 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a381u0) s30a381u6

theorem row30a381n1 : Block 30 381 1 :=
  after_row 381 29 (by decide) s30a381u0

theorem s30a382u14 : After 30 382 14 15 :=
  after_end 382 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a382u14)

theorem s30a382u6 : After 30 382 6 23 :=
  after_step 382 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a382u6) s30a382u14

theorem s30a382u0 : After 30 382 0 29 :=
  after_step 382 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a382u0) s30a382u6

theorem row30a382n1 : Block 30 382 1 :=
  after_row 382 29 (by decide) s30a382u0

theorem row30a381n2 : Block 30 381 2 :=
  @merge 30 381 1 1 row30a381n1 row30a382n1

theorem s30a383u14 : After 30 383 14 15 :=
  after_end 383 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a383u14)

theorem s30a383u6 : After 30 383 6 23 :=
  after_step 383 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a383u6) s30a383u14

theorem s30a383u0 : After 30 383 0 29 :=
  after_step 383 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a383u0) s30a383u6

theorem row30a383n1 : Block 30 383 1 :=
  after_row 383 29 (by decide) s30a383u0

theorem s30a384u14 : After 30 384 14 15 :=
  after_end 384 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a384u14)

theorem s30a384u6 : After 30 384 6 23 :=
  after_step 384 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a384u6) s30a384u14

theorem s30a384u0 : After 30 384 0 29 :=
  after_step 384 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a384u0) s30a384u6

theorem row30a384n1 : Block 30 384 1 :=
  after_row 384 29 (by decide) s30a384u0

theorem row30a383n2 : Block 30 383 2 :=
  @merge 30 383 1 1 row30a383n1 row30a384n1

theorem row30a381n4 : Block 30 381 4 :=
  @merge 30 381 2 2 row30a381n2 row30a383n2

theorem row30a377n8 : Block 30 377 8 :=
  @merge 30 377 4 4 row30a377n4 row30a381n4

theorem s30a385u14 : After 30 385 14 15 :=
  after_end 385 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a385u14)

theorem s30a385u6 : After 30 385 6 23 :=
  after_step 385 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a385u6) s30a385u14

theorem s30a385u0 : After 30 385 0 29 :=
  after_step 385 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a385u0) s30a385u6

theorem row30a385n1 : Block 30 385 1 :=
  after_row 385 29 (by decide) s30a385u0

theorem s30a386u14 : After 30 386 14 15 :=
  after_end 386 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a386u14)

theorem s30a386u6 : After 30 386 6 23 :=
  after_step 386 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a386u6) s30a386u14

theorem s30a386u0 : After 30 386 0 29 :=
  after_step 386 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a386u0) s30a386u6

theorem row30a386n1 : Block 30 386 1 :=
  after_row 386 29 (by decide) s30a386u0

theorem row30a385n2 : Block 30 385 2 :=
  @merge 30 385 1 1 row30a385n1 row30a386n1

theorem s30a387u14 : After 30 387 14 15 :=
  after_end 387 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a387u14)

theorem s30a387u6 : After 30 387 6 23 :=
  after_step 387 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a387u6) s30a387u14

theorem s30a387u0 : After 30 387 0 29 :=
  after_step 387 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a387u0) s30a387u6

theorem row30a387n1 : Block 30 387 1 :=
  after_row 387 29 (by decide) s30a387u0

theorem s30a388u14 : After 30 388 14 15 :=
  after_end 388 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a388u14)

theorem s30a388u6 : After 30 388 6 23 :=
  after_step 388 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a388u6) s30a388u14

theorem s30a388u0 : After 30 388 0 29 :=
  after_step 388 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a388u0) s30a388u6

theorem row30a388n1 : Block 30 388 1 :=
  after_row 388 29 (by decide) s30a388u0

theorem row30a387n2 : Block 30 387 2 :=
  @merge 30 387 1 1 row30a387n1 row30a388n1

theorem row30a385n4 : Block 30 385 4 :=
  @merge 30 385 2 2 row30a385n2 row30a387n2

theorem s30a389u14 : After 30 389 14 15 :=
  after_end 389 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a389u14)

theorem s30a389u6 : After 30 389 6 23 :=
  after_step 389 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a389u6) s30a389u14

theorem s30a389u0 : After 30 389 0 29 :=
  after_step 389 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a389u0) s30a389u6

theorem row30a389n1 : Block 30 389 1 :=
  after_row 389 29 (by decide) s30a389u0

theorem s30a390u14 : After 30 390 14 15 :=
  after_end 390 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a390u14)

theorem s30a390u6 : After 30 390 6 23 :=
  after_step 390 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a390u6) s30a390u14

theorem s30a390u0 : After 30 390 0 29 :=
  after_step 390 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a390u0) s30a390u6

theorem row30a390n1 : Block 30 390 1 :=
  after_row 390 29 (by decide) s30a390u0

theorem row30a389n2 : Block 30 389 2 :=
  @merge 30 389 1 1 row30a389n1 row30a390n1

theorem s30a391u14 : After 30 391 14 15 :=
  after_end 391 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a391u14)

theorem s30a391u6 : After 30 391 6 23 :=
  after_step 391 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a391u6) s30a391u14

theorem s30a391u0 : After 30 391 0 29 :=
  after_step 391 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a391u0) s30a391u6

theorem row30a391n1 : Block 30 391 1 :=
  after_row 391 29 (by decide) s30a391u0

theorem s30a392u14 : After 30 392 14 15 :=
  after_end 392 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a392u14)

theorem s30a392u6 : After 30 392 6 23 :=
  after_step 392 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a392u6) s30a392u14

theorem s30a392u0 : After 30 392 0 29 :=
  after_step 392 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a392u0) s30a392u6

theorem row30a392n1 : Block 30 392 1 :=
  after_row 392 29 (by decide) s30a392u0

theorem s30a393u14 : After 30 393 14 15 :=
  after_end 393 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a393u14)

theorem s30a393u6 : After 30 393 6 23 :=
  after_step 393 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a393u6) s30a393u14

theorem s30a393u0 : After 30 393 0 29 :=
  after_step 393 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a393u0) s30a393u6

theorem row30a393n1 : Block 30 393 1 :=
  after_row 393 29 (by decide) s30a393u0

theorem row30a392n2 : Block 30 392 2 :=
  @merge 30 392 1 1 row30a392n1 row30a393n1

theorem row30a391n3 : Block 30 391 3 :=
  @merge 30 391 1 2 row30a391n1 row30a392n2

theorem row30a389n5 : Block 30 389 5 :=
  @merge 30 389 2 3 row30a389n2 row30a391n3

theorem row30a385n9 : Block 30 385 9 :=
  @merge 30 385 4 5 row30a385n4 row30a389n5

theorem row30a377n17 : Block 30 377 17 :=
  @merge 30 377 8 9 row30a377n8 row30a385n9

theorem s30a394u14 : After 30 394 14 15 :=
  after_end 394 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a394u14)

theorem s30a394u6 : After 30 394 6 23 :=
  after_step 394 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a394u6) s30a394u14

theorem s30a394u0 : After 30 394 0 29 :=
  after_step 394 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a394u0) s30a394u6

theorem row30a394n1 : Block 30 394 1 :=
  after_row 394 29 (by decide) s30a394u0

theorem s30a395u14 : After 30 395 14 15 :=
  after_end 395 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a395u14)

theorem s30a395u6 : After 30 395 6 23 :=
  after_step 395 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a395u6) s30a395u14

theorem s30a395u0 : After 30 395 0 29 :=
  after_step 395 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a395u0) s30a395u6

theorem row30a395n1 : Block 30 395 1 :=
  after_row 395 29 (by decide) s30a395u0

theorem row30a394n2 : Block 30 394 2 :=
  @merge 30 394 1 1 row30a394n1 row30a395n1

theorem s30a396u14 : After 30 396 14 15 :=
  after_end 396 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a396u14)

theorem s30a396u6 : After 30 396 6 23 :=
  after_step 396 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a396u6) s30a396u14

theorem s30a396u0 : After 30 396 0 29 :=
  after_step 396 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a396u0) s30a396u6

theorem row30a396n1 : Block 30 396 1 :=
  after_row 396 29 (by decide) s30a396u0

theorem s30a397u14 : After 30 397 14 15 :=
  after_end 397 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a397u14)

theorem s30a397u6 : After 30 397 6 23 :=
  after_step 397 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a397u6) s30a397u14

theorem s30a397u0 : After 30 397 0 29 :=
  after_step 397 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a397u0) s30a397u6

theorem row30a397n1 : Block 30 397 1 :=
  after_row 397 29 (by decide) s30a397u0

theorem row30a396n2 : Block 30 396 2 :=
  @merge 30 396 1 1 row30a396n1 row30a397n1

theorem row30a394n4 : Block 30 394 4 :=
  @merge 30 394 2 2 row30a394n2 row30a396n2

theorem s30a398u14 : After 30 398 14 15 :=
  after_end 398 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a398u14)

theorem s30a398u6 : After 30 398 6 23 :=
  after_step 398 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a398u6) s30a398u14

theorem s30a398u0 : After 30 398 0 29 :=
  after_step 398 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a398u0) s30a398u6

theorem row30a398n1 : Block 30 398 1 :=
  after_row 398 29 (by decide) s30a398u0

theorem s30a399u14 : After 30 399 14 15 :=
  after_end 399 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a399u14)

theorem s30a399u6 : After 30 399 6 23 :=
  after_step 399 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a399u6) s30a399u14

theorem s30a399u0 : After 30 399 0 29 :=
  after_step 399 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a399u0) s30a399u6

theorem row30a399n1 : Block 30 399 1 :=
  after_row 399 29 (by decide) s30a399u0

theorem row30a398n2 : Block 30 398 2 :=
  @merge 30 398 1 1 row30a398n1 row30a399n1

theorem s30a400u14 : After 30 400 14 15 :=
  after_end 400 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a400u14)

theorem s30a400u6 : After 30 400 6 23 :=
  after_step 400 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a400u6) s30a400u14

theorem s30a400u0 : After 30 400 0 29 :=
  after_step 400 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a400u0) s30a400u6

theorem row30a400n1 : Block 30 400 1 :=
  after_row 400 29 (by decide) s30a400u0

theorem s30a401u14 : After 30 401 14 15 :=
  after_end 401 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a401u14)

theorem s30a401u6 : After 30 401 6 23 :=
  after_step 401 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a401u6) s30a401u14

theorem s30a401u0 : After 30 401 0 29 :=
  after_step 401 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a401u0) s30a401u6

theorem row30a401n1 : Block 30 401 1 :=
  after_row 401 29 (by decide) s30a401u0

theorem s30a402u14 : After 30 402 14 15 :=
  after_end 402 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a402u14)

theorem s30a402u6 : After 30 402 6 23 :=
  after_step 402 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a402u6) s30a402u14

theorem s30a402u0 : After 30 402 0 29 :=
  after_step 402 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a402u0) s30a402u6

theorem row30a402n1 : Block 30 402 1 :=
  after_row 402 29 (by decide) s30a402u0

theorem row30a401n2 : Block 30 401 2 :=
  @merge 30 401 1 1 row30a401n1 row30a402n1

theorem row30a400n3 : Block 30 400 3 :=
  @merge 30 400 1 2 row30a400n1 row30a401n2

theorem row30a398n5 : Block 30 398 5 :=
  @merge 30 398 2 3 row30a398n2 row30a400n3

theorem row30a394n9 : Block 30 394 9 :=
  @merge 30 394 4 5 row30a394n4 row30a398n5

theorem s30a403u14 : After 30 403 14 15 :=
  after_end 403 14 15 (by decide) (by decide) (Light.liftFew Light.cs30a403u14)

theorem s30a403u6 : After 30 403 6 23 :=
  after_step 403 6 15 7 (by decide) (by decide) (Light.liftEarly Light.cs30a403u6) s30a403u14

theorem s30a403u0 : After 30 403 0 29 :=
  after_step 403 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a403u0) s30a403u6

theorem row30a403n1 : Block 30 403 1 :=
  after_row 403 29 (by decide) s30a403u0

theorem s30a404u13 : After 30 404 13 16 :=
  after_end 404 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a404u13)

theorem s30a404u6 : After 30 404 6 23 :=
  after_step 404 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a404u6) s30a404u13

theorem s30a404u0 : After 30 404 0 29 :=
  after_step 404 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a404u0) s30a404u6

theorem row30a404n1 : Block 30 404 1 :=
  after_row 404 29 (by decide) s30a404u0

theorem row30a403n2 : Block 30 403 2 :=
  @merge 30 403 1 1 row30a403n1 row30a404n1

theorem s30a405u13 : After 30 405 13 16 :=
  after_end 405 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a405u13)

theorem s30a405u6 : After 30 405 6 23 :=
  after_step 405 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a405u6) s30a405u13

theorem s30a405u0 : After 30 405 0 29 :=
  after_step 405 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a405u0) s30a405u6

theorem row30a405n1 : Block 30 405 1 :=
  after_row 405 29 (by decide) s30a405u0

theorem s30a406u13 : After 30 406 13 16 :=
  after_end 406 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a406u13)

theorem s30a406u6 : After 30 406 6 23 :=
  after_step 406 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a406u6) s30a406u13

theorem s30a406u0 : After 30 406 0 29 :=
  after_step 406 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a406u0) s30a406u6

theorem row30a406n1 : Block 30 406 1 :=
  after_row 406 29 (by decide) s30a406u0

theorem row30a405n2 : Block 30 405 2 :=
  @merge 30 405 1 1 row30a405n1 row30a406n1

theorem row30a403n4 : Block 30 403 4 :=
  @merge 30 403 2 2 row30a403n2 row30a405n2

theorem s30a407u13 : After 30 407 13 16 :=
  after_end 407 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a407u13)

theorem s30a407u6 : After 30 407 6 23 :=
  after_step 407 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a407u6) s30a407u13

theorem s30a407u0 : After 30 407 0 29 :=
  after_step 407 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a407u0) s30a407u6

theorem row30a407n1 : Block 30 407 1 :=
  after_row 407 29 (by decide) s30a407u0

theorem s30a408u13 : After 30 408 13 16 :=
  after_end 408 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a408u13)

theorem s30a408u6 : After 30 408 6 23 :=
  after_step 408 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a408u6) s30a408u13

theorem s30a408u0 : After 30 408 0 29 :=
  after_step 408 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a408u0) s30a408u6

theorem row30a408n1 : Block 30 408 1 :=
  after_row 408 29 (by decide) s30a408u0

theorem row30a407n2 : Block 30 407 2 :=
  @merge 30 407 1 1 row30a407n1 row30a408n1

theorem s30a409u13 : After 30 409 13 16 :=
  after_end 409 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a409u13)

theorem s30a409u6 : After 30 409 6 23 :=
  after_step 409 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a409u6) s30a409u13

theorem s30a409u0 : After 30 409 0 29 :=
  after_step 409 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a409u0) s30a409u6

theorem row30a409n1 : Block 30 409 1 :=
  after_row 409 29 (by decide) s30a409u0

theorem s30a410u13 : After 30 410 13 16 :=
  after_end 410 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a410u13)

theorem s30a410u6 : After 30 410 6 23 :=
  after_step 410 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a410u6) s30a410u13

theorem s30a410u0 : After 30 410 0 29 :=
  after_step 410 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a410u0) s30a410u6

theorem row30a410n1 : Block 30 410 1 :=
  after_row 410 29 (by decide) s30a410u0

theorem s30a411u13 : After 30 411 13 16 :=
  after_end 411 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a411u13)

theorem s30a411u6 : After 30 411 6 23 :=
  after_step 411 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a411u6) s30a411u13

theorem s30a411u0 : After 30 411 0 29 :=
  after_step 411 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a411u0) s30a411u6

theorem row30a411n1 : Block 30 411 1 :=
  after_row 411 29 (by decide) s30a411u0

theorem row30a410n2 : Block 30 410 2 :=
  @merge 30 410 1 1 row30a410n1 row30a411n1

theorem row30a409n3 : Block 30 409 3 :=
  @merge 30 409 1 2 row30a409n1 row30a410n2

theorem row30a407n5 : Block 30 407 5 :=
  @merge 30 407 2 3 row30a407n2 row30a409n3

theorem row30a403n9 : Block 30 403 9 :=
  @merge 30 403 4 5 row30a403n4 row30a407n5

theorem row30a394n18 : Block 30 394 18 :=
  @merge 30 394 9 9 row30a394n9 row30a403n9

theorem row30a377n35 : Block 30 377 35 :=
  @merge 30 377 17 18 row30a377n17 row30a394n18

theorem s30a412u13 : After 30 412 13 16 :=
  after_end 412 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a412u13)

theorem s30a412u6 : After 30 412 6 23 :=
  after_step 412 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a412u6) s30a412u13

theorem s30a412u0 : After 30 412 0 29 :=
  after_step 412 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a412u0) s30a412u6

theorem row30a412n1 : Block 30 412 1 :=
  after_row 412 29 (by decide) s30a412u0

theorem s30a413u13 : After 30 413 13 16 :=
  after_end 413 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a413u13)

theorem s30a413u6 : After 30 413 6 23 :=
  after_step 413 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a413u6) s30a413u13

theorem s30a413u0 : After 30 413 0 29 :=
  after_step 413 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a413u0) s30a413u6

theorem row30a413n1 : Block 30 413 1 :=
  after_row 413 29 (by decide) s30a413u0

theorem row30a412n2 : Block 30 412 2 :=
  @merge 30 412 1 1 row30a412n1 row30a413n1

theorem s30a414u13 : After 30 414 13 16 :=
  after_end 414 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a414u13)

theorem s30a414u6 : After 30 414 6 23 :=
  after_step 414 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a414u6) s30a414u13

theorem s30a414u0 : After 30 414 0 29 :=
  after_step 414 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a414u0) s30a414u6

theorem row30a414n1 : Block 30 414 1 :=
  after_row 414 29 (by decide) s30a414u0

theorem s30a415u13 : After 30 415 13 16 :=
  after_end 415 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a415u13)

theorem s30a415u6 : After 30 415 6 23 :=
  after_step 415 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a415u6) s30a415u13

theorem s30a415u0 : After 30 415 0 29 :=
  after_step 415 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a415u0) s30a415u6

theorem row30a415n1 : Block 30 415 1 :=
  after_row 415 29 (by decide) s30a415u0

theorem row30a414n2 : Block 30 414 2 :=
  @merge 30 414 1 1 row30a414n1 row30a415n1

theorem row30a412n4 : Block 30 412 4 :=
  @merge 30 412 2 2 row30a412n2 row30a414n2

theorem s30a416u13 : After 30 416 13 16 :=
  after_end 416 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a416u13)

theorem s30a416u6 : After 30 416 6 23 :=
  after_step 416 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a416u6) s30a416u13

theorem s30a416u0 : After 30 416 0 29 :=
  after_step 416 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a416u0) s30a416u6

theorem row30a416n1 : Block 30 416 1 :=
  after_row 416 29 (by decide) s30a416u0

theorem s30a417u13 : After 30 417 13 16 :=
  after_end 417 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a417u13)

theorem s30a417u6 : After 30 417 6 23 :=
  after_step 417 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a417u6) s30a417u13

theorem s30a417u0 : After 30 417 0 29 :=
  after_step 417 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a417u0) s30a417u6

theorem row30a417n1 : Block 30 417 1 :=
  after_row 417 29 (by decide) s30a417u0

theorem row30a416n2 : Block 30 416 2 :=
  @merge 30 416 1 1 row30a416n1 row30a417n1

theorem s30a418u13 : After 30 418 13 16 :=
  after_end 418 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a418u13)

theorem s30a418u6 : After 30 418 6 23 :=
  after_step 418 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a418u6) s30a418u13

theorem s30a418u0 : After 30 418 0 29 :=
  after_step 418 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a418u0) s30a418u6

theorem row30a418n1 : Block 30 418 1 :=
  after_row 418 29 (by decide) s30a418u0

theorem s30a419u13 : After 30 419 13 16 :=
  after_end 419 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a419u13)

theorem s30a419u6 : After 30 419 6 23 :=
  after_step 419 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a419u6) s30a419u13

theorem s30a419u0 : After 30 419 0 29 :=
  after_step 419 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a419u0) s30a419u6

theorem row30a419n1 : Block 30 419 1 :=
  after_row 419 29 (by decide) s30a419u0

theorem s30a420u13 : After 30 420 13 16 :=
  after_end 420 13 16 (by decide) (by decide) (Light.liftFew Light.cs30a420u13)

theorem s30a420u6 : After 30 420 6 23 :=
  after_step 420 6 16 6 (by decide) (by decide) (Light.liftEarly Light.cs30a420u6) s30a420u13

theorem s30a420u0 : After 30 420 0 29 :=
  after_step 420 0 23 5 (by decide) (by decide) (Light.liftEarly Light.cs30a420u0) s30a420u6

theorem row30a420n1 : Block 30 420 1 :=
  after_row 420 29 (by decide) s30a420u0

theorem row30a419n2 : Block 30 419 2 :=
  @merge 30 419 1 1 row30a419n1 row30a420n1

theorem row30a418n3 : Block 30 418 3 :=
  @merge 30 418 1 2 row30a418n1 row30a419n2

theorem row30a416n5 : Block 30 416 5 :=
  @merge 30 416 2 3 row30a416n2 row30a418n3

theorem row30a412n9 : Block 30 412 9 :=
  @merge 30 412 4 5 row30a412n4 row30a416n5

theorem row30a62n70 : Block 30 62 70 :=
  @merge 30 62 35 35 row30a62n35 row30a97n35

theorem row30a167n70 : Block 30 167 70 :=
  @merge 30 167 35 35 row30a167n35 row30a202n35

theorem row30a132n105 : Block 30 132 105 :=
  @merge 30 132 35 70 row30a132n35 row30a167n70

theorem row30a62n175 : Block 30 62 175 :=
  @merge 30 62 70 105 row30a62n70 row30a132n105

theorem row30a272n70 : Block 30 272 70 :=
  @merge 30 272 35 35 row30a272n35 row30a307n35

theorem row30a237n105 : Block 30 237 105 :=
  @merge 30 237 35 70 row30a237n35 row30a272n70

theorem row30a377n44 : Block 30 377 44 :=
  @merge 30 377 35 9 row30a377n35 row30a412n9

theorem row30a342n79 : Block 30 342 79 :=
  @merge 30 342 35 44 row30a342n35 row30a377n44

theorem row30a237n184 : Block 30 237 184 :=
  @merge 30 237 105 79 row30a237n105 row30a342n79

theorem row30a62n359 : Block 30 62 359 :=
  @merge 30 62 175 184 row30a62n175 row30a237n184

end PathPeriods.SearchBatch
