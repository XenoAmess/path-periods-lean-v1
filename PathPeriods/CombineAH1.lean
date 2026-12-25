module

public import PathPeriods.LightProof
public import PathPeriods.DataM33A68N24
public import PathPeriods.DataM33A92N24
public import PathPeriods.DataM33A116N24
public import PathPeriods.DataM33A140N24
public import PathPeriods.DataM33A164N24
public import PathPeriods.DataM33A188N24
public import PathPeriods.DataM33A212N24
public import PathPeriods.DataM33A236N24
public import PathPeriods.DataM33A260N24
public import PathPeriods.DataM33A284N24
public import PathPeriods.DataM33A308N24
public import PathPeriods.DataM33A332N24
public import PathPeriods.DataM33A356N24
public import PathPeriods.DataM33A380N24
public import PathPeriods.DataM33A404N24
public import PathPeriods.DataM33A428N24
public import PathPeriods.DataM33A452N11

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s33a68u0 : After 33 68 0 32 :=
  after_end 68 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a68u0)

theorem row33a68n1 : Block 33 68 1 :=
  after_row 68 32 (by decide) s33a68u0

theorem s33a69u0 : After 33 69 0 32 :=
  after_end 69 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a69u0)

theorem row33a69n1 : Block 33 69 1 :=
  after_row 69 32 (by decide) s33a69u0

theorem s33a70u0 : After 33 70 0 32 :=
  after_end 70 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a70u0)

theorem row33a70n1 : Block 33 70 1 :=
  after_row 70 32 (by decide) s33a70u0

theorem row33a69n2 : Block 33 69 2 :=
  @merge 33 69 1 1 row33a69n1 row33a70n1

theorem row33a68n3 : Block 33 68 3 :=
  @merge 33 68 1 2 row33a68n1 row33a69n2

theorem s33a71u0 : After 33 71 0 32 :=
  after_end 71 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a71u0)

theorem row33a71n1 : Block 33 71 1 :=
  after_row 71 32 (by decide) s33a71u0

theorem s33a72u0 : After 33 72 0 32 :=
  after_end 72 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a72u0)

theorem row33a72n1 : Block 33 72 1 :=
  after_row 72 32 (by decide) s33a72u0

theorem s33a73u0 : After 33 73 0 32 :=
  after_end 73 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a73u0)

theorem row33a73n1 : Block 33 73 1 :=
  after_row 73 32 (by decide) s33a73u0

theorem row33a72n2 : Block 33 72 2 :=
  @merge 33 72 1 1 row33a72n1 row33a73n1

theorem row33a71n3 : Block 33 71 3 :=
  @merge 33 71 1 2 row33a71n1 row33a72n2

theorem row33a68n6 : Block 33 68 6 :=
  @merge 33 68 3 3 row33a68n3 row33a71n3

theorem s33a74u0 : After 33 74 0 32 :=
  after_end 74 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a74u0)

theorem row33a74n1 : Block 33 74 1 :=
  after_row 74 32 (by decide) s33a74u0

theorem s33a75u0 : After 33 75 0 32 :=
  after_end 75 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a75u0)

theorem row33a75n1 : Block 33 75 1 :=
  after_row 75 32 (by decide) s33a75u0

theorem s33a76u0 : After 33 76 0 32 :=
  after_end 76 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a76u0)

theorem row33a76n1 : Block 33 76 1 :=
  after_row 76 32 (by decide) s33a76u0

theorem row33a75n2 : Block 33 75 2 :=
  @merge 33 75 1 1 row33a75n1 row33a76n1

theorem row33a74n3 : Block 33 74 3 :=
  @merge 33 74 1 2 row33a74n1 row33a75n2

theorem s33a77u0 : After 33 77 0 32 :=
  after_end 77 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a77u0)

theorem row33a77n1 : Block 33 77 1 :=
  after_row 77 32 (by decide) s33a77u0

theorem s33a78u0 : After 33 78 0 32 :=
  after_end 78 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a78u0)

theorem row33a78n1 : Block 33 78 1 :=
  after_row 78 32 (by decide) s33a78u0

theorem s33a79u0 : After 33 79 0 32 :=
  after_end 79 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a79u0)

theorem row33a79n1 : Block 33 79 1 :=
  after_row 79 32 (by decide) s33a79u0

theorem row33a78n2 : Block 33 78 2 :=
  @merge 33 78 1 1 row33a78n1 row33a79n1

theorem row33a77n3 : Block 33 77 3 :=
  @merge 33 77 1 2 row33a77n1 row33a78n2

theorem row33a74n6 : Block 33 74 6 :=
  @merge 33 74 3 3 row33a74n3 row33a77n3

theorem row33a68n12 : Block 33 68 12 :=
  @merge 33 68 6 6 row33a68n6 row33a74n6

theorem s33a80u0 : After 33 80 0 32 :=
  after_end 80 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a80u0)

theorem row33a80n1 : Block 33 80 1 :=
  after_row 80 32 (by decide) s33a80u0

theorem s33a81u0 : After 33 81 0 32 :=
  after_end 81 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a81u0)

theorem row33a81n1 : Block 33 81 1 :=
  after_row 81 32 (by decide) s33a81u0

theorem s33a82u0 : After 33 82 0 32 :=
  after_end 82 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a82u0)

theorem row33a82n1 : Block 33 82 1 :=
  after_row 82 32 (by decide) s33a82u0

theorem row33a81n2 : Block 33 81 2 :=
  @merge 33 81 1 1 row33a81n1 row33a82n1

theorem row33a80n3 : Block 33 80 3 :=
  @merge 33 80 1 2 row33a80n1 row33a81n2

theorem s33a83u0 : After 33 83 0 32 :=
  after_end 83 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a83u0)

theorem row33a83n1 : Block 33 83 1 :=
  after_row 83 32 (by decide) s33a83u0

theorem s33a84u0 : After 33 84 0 32 :=
  after_end 84 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a84u0)

theorem row33a84n1 : Block 33 84 1 :=
  after_row 84 32 (by decide) s33a84u0

theorem s33a85u0 : After 33 85 0 32 :=
  after_end 85 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a85u0)

theorem row33a85n1 : Block 33 85 1 :=
  after_row 85 32 (by decide) s33a85u0

theorem row33a84n2 : Block 33 84 2 :=
  @merge 33 84 1 1 row33a84n1 row33a85n1

theorem row33a83n3 : Block 33 83 3 :=
  @merge 33 83 1 2 row33a83n1 row33a84n2

theorem row33a80n6 : Block 33 80 6 :=
  @merge 33 80 3 3 row33a80n3 row33a83n3

theorem s33a86u0 : After 33 86 0 32 :=
  after_end 86 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a86u0)

theorem row33a86n1 : Block 33 86 1 :=
  after_row 86 32 (by decide) s33a86u0

theorem s33a87u0 : After 33 87 0 32 :=
  after_end 87 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a87u0)

theorem row33a87n1 : Block 33 87 1 :=
  after_row 87 32 (by decide) s33a87u0

theorem s33a88u0 : After 33 88 0 32 :=
  after_end 88 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a88u0)

theorem row33a88n1 : Block 33 88 1 :=
  after_row 88 32 (by decide) s33a88u0

theorem row33a87n2 : Block 33 87 2 :=
  @merge 33 87 1 1 row33a87n1 row33a88n1

theorem row33a86n3 : Block 33 86 3 :=
  @merge 33 86 1 2 row33a86n1 row33a87n2

theorem s33a89u0 : After 33 89 0 32 :=
  after_end 89 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a89u0)

theorem row33a89n1 : Block 33 89 1 :=
  after_row 89 32 (by decide) s33a89u0

theorem s33a90u0 : After 33 90 0 32 :=
  after_end 90 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a90u0)

theorem row33a90n1 : Block 33 90 1 :=
  after_row 90 32 (by decide) s33a90u0

theorem s33a91u0 : After 33 91 0 32 :=
  after_end 91 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a91u0)

theorem row33a91n1 : Block 33 91 1 :=
  after_row 91 32 (by decide) s33a91u0

theorem row33a90n2 : Block 33 90 2 :=
  @merge 33 90 1 1 row33a90n1 row33a91n1

theorem row33a89n3 : Block 33 89 3 :=
  @merge 33 89 1 2 row33a89n1 row33a90n2

theorem row33a86n6 : Block 33 86 6 :=
  @merge 33 86 3 3 row33a86n3 row33a89n3

theorem row33a80n12 : Block 33 80 12 :=
  @merge 33 80 6 6 row33a80n6 row33a86n6

theorem row33a68n24 : Block 33 68 24 :=
  @merge 33 68 12 12 row33a68n12 row33a80n12

theorem s33a92u0 : After 33 92 0 32 :=
  after_end 92 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a92u0)

theorem row33a92n1 : Block 33 92 1 :=
  after_row 92 32 (by decide) s33a92u0

theorem s33a93u0 : After 33 93 0 32 :=
  after_end 93 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a93u0)

theorem row33a93n1 : Block 33 93 1 :=
  after_row 93 32 (by decide) s33a93u0

theorem s33a94u0 : After 33 94 0 32 :=
  after_end 94 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a94u0)

theorem row33a94n1 : Block 33 94 1 :=
  after_row 94 32 (by decide) s33a94u0

theorem row33a93n2 : Block 33 93 2 :=
  @merge 33 93 1 1 row33a93n1 row33a94n1

theorem row33a92n3 : Block 33 92 3 :=
  @merge 33 92 1 2 row33a92n1 row33a93n2

theorem s33a95u0 : After 33 95 0 32 :=
  after_end 95 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a95u0)

theorem row33a95n1 : Block 33 95 1 :=
  after_row 95 32 (by decide) s33a95u0

theorem s33a96u0 : After 33 96 0 32 :=
  after_end 96 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a96u0)

theorem row33a96n1 : Block 33 96 1 :=
  after_row 96 32 (by decide) s33a96u0

theorem s33a97u0 : After 33 97 0 32 :=
  after_end 97 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a97u0)

theorem row33a97n1 : Block 33 97 1 :=
  after_row 97 32 (by decide) s33a97u0

theorem row33a96n2 : Block 33 96 2 :=
  @merge 33 96 1 1 row33a96n1 row33a97n1

theorem row33a95n3 : Block 33 95 3 :=
  @merge 33 95 1 2 row33a95n1 row33a96n2

theorem row33a92n6 : Block 33 92 6 :=
  @merge 33 92 3 3 row33a92n3 row33a95n3

theorem s33a98u0 : After 33 98 0 32 :=
  after_end 98 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a98u0)

theorem row33a98n1 : Block 33 98 1 :=
  after_row 98 32 (by decide) s33a98u0

theorem s33a99u0 : After 33 99 0 32 :=
  after_end 99 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a99u0)

theorem row33a99n1 : Block 33 99 1 :=
  after_row 99 32 (by decide) s33a99u0

theorem s33a100u0 : After 33 100 0 32 :=
  after_end 100 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a100u0)

theorem row33a100n1 : Block 33 100 1 :=
  after_row 100 32 (by decide) s33a100u0

theorem row33a99n2 : Block 33 99 2 :=
  @merge 33 99 1 1 row33a99n1 row33a100n1

theorem row33a98n3 : Block 33 98 3 :=
  @merge 33 98 1 2 row33a98n1 row33a99n2

theorem s33a101u0 : After 33 101 0 32 :=
  after_end 101 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a101u0)

theorem row33a101n1 : Block 33 101 1 :=
  after_row 101 32 (by decide) s33a101u0

theorem s33a102u0 : After 33 102 0 32 :=
  after_end 102 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a102u0)

theorem row33a102n1 : Block 33 102 1 :=
  after_row 102 32 (by decide) s33a102u0

theorem s33a103u0 : After 33 103 0 32 :=
  after_end 103 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a103u0)

theorem row33a103n1 : Block 33 103 1 :=
  after_row 103 32 (by decide) s33a103u0

theorem row33a102n2 : Block 33 102 2 :=
  @merge 33 102 1 1 row33a102n1 row33a103n1

theorem row33a101n3 : Block 33 101 3 :=
  @merge 33 101 1 2 row33a101n1 row33a102n2

theorem row33a98n6 : Block 33 98 6 :=
  @merge 33 98 3 3 row33a98n3 row33a101n3

theorem row33a92n12 : Block 33 92 12 :=
  @merge 33 92 6 6 row33a92n6 row33a98n6

theorem s33a104u0 : After 33 104 0 32 :=
  after_end 104 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a104u0)

theorem row33a104n1 : Block 33 104 1 :=
  after_row 104 32 (by decide) s33a104u0

theorem s33a105u0 : After 33 105 0 32 :=
  after_end 105 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a105u0)

theorem row33a105n1 : Block 33 105 1 :=
  after_row 105 32 (by decide) s33a105u0

theorem s33a106u0 : After 33 106 0 32 :=
  after_end 106 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a106u0)

theorem row33a106n1 : Block 33 106 1 :=
  after_row 106 32 (by decide) s33a106u0

theorem row33a105n2 : Block 33 105 2 :=
  @merge 33 105 1 1 row33a105n1 row33a106n1

theorem row33a104n3 : Block 33 104 3 :=
  @merge 33 104 1 2 row33a104n1 row33a105n2

theorem s33a107u0 : After 33 107 0 32 :=
  after_end 107 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a107u0)

theorem row33a107n1 : Block 33 107 1 :=
  after_row 107 32 (by decide) s33a107u0

theorem s33a108u0 : After 33 108 0 32 :=
  after_end 108 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a108u0)

theorem row33a108n1 : Block 33 108 1 :=
  after_row 108 32 (by decide) s33a108u0

theorem s33a109u0 : After 33 109 0 32 :=
  after_end 109 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a109u0)

theorem row33a109n1 : Block 33 109 1 :=
  after_row 109 32 (by decide) s33a109u0

theorem row33a108n2 : Block 33 108 2 :=
  @merge 33 108 1 1 row33a108n1 row33a109n1

theorem row33a107n3 : Block 33 107 3 :=
  @merge 33 107 1 2 row33a107n1 row33a108n2

theorem row33a104n6 : Block 33 104 6 :=
  @merge 33 104 3 3 row33a104n3 row33a107n3

theorem s33a110u0 : After 33 110 0 32 :=
  after_end 110 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a110u0)

theorem row33a110n1 : Block 33 110 1 :=
  after_row 110 32 (by decide) s33a110u0

theorem s33a111u0 : After 33 111 0 32 :=
  after_end 111 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a111u0)

theorem row33a111n1 : Block 33 111 1 :=
  after_row 111 32 (by decide) s33a111u0

theorem s33a112u0 : After 33 112 0 32 :=
  after_end 112 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a112u0)

theorem row33a112n1 : Block 33 112 1 :=
  after_row 112 32 (by decide) s33a112u0

theorem row33a111n2 : Block 33 111 2 :=
  @merge 33 111 1 1 row33a111n1 row33a112n1

theorem row33a110n3 : Block 33 110 3 :=
  @merge 33 110 1 2 row33a110n1 row33a111n2

theorem s33a113u0 : After 33 113 0 32 :=
  after_end 113 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a113u0)

theorem row33a113n1 : Block 33 113 1 :=
  after_row 113 32 (by decide) s33a113u0

theorem s33a114u0 : After 33 114 0 32 :=
  after_end 114 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a114u0)

theorem row33a114n1 : Block 33 114 1 :=
  after_row 114 32 (by decide) s33a114u0

theorem s33a115u0 : After 33 115 0 32 :=
  after_end 115 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a115u0)

theorem row33a115n1 : Block 33 115 1 :=
  after_row 115 32 (by decide) s33a115u0

theorem row33a114n2 : Block 33 114 2 :=
  @merge 33 114 1 1 row33a114n1 row33a115n1

theorem row33a113n3 : Block 33 113 3 :=
  @merge 33 113 1 2 row33a113n1 row33a114n2

theorem row33a110n6 : Block 33 110 6 :=
  @merge 33 110 3 3 row33a110n3 row33a113n3

theorem row33a104n12 : Block 33 104 12 :=
  @merge 33 104 6 6 row33a104n6 row33a110n6

theorem row33a92n24 : Block 33 92 24 :=
  @merge 33 92 12 12 row33a92n12 row33a104n12

theorem s33a116u0 : After 33 116 0 32 :=
  after_end 116 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a116u0)

theorem row33a116n1 : Block 33 116 1 :=
  after_row 116 32 (by decide) s33a116u0

theorem s33a117u0 : After 33 117 0 32 :=
  after_end 117 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a117u0)

theorem row33a117n1 : Block 33 117 1 :=
  after_row 117 32 (by decide) s33a117u0

theorem s33a118u0 : After 33 118 0 32 :=
  after_end 118 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a118u0)

theorem row33a118n1 : Block 33 118 1 :=
  after_row 118 32 (by decide) s33a118u0

theorem row33a117n2 : Block 33 117 2 :=
  @merge 33 117 1 1 row33a117n1 row33a118n1

theorem row33a116n3 : Block 33 116 3 :=
  @merge 33 116 1 2 row33a116n1 row33a117n2

theorem s33a119u0 : After 33 119 0 32 :=
  after_end 119 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a119u0)

theorem row33a119n1 : Block 33 119 1 :=
  after_row 119 32 (by decide) s33a119u0

theorem s33a120u0 : After 33 120 0 32 :=
  after_end 120 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a120u0)

theorem row33a120n1 : Block 33 120 1 :=
  after_row 120 32 (by decide) s33a120u0

theorem s33a121u0 : After 33 121 0 32 :=
  after_end 121 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a121u0)

theorem row33a121n1 : Block 33 121 1 :=
  after_row 121 32 (by decide) s33a121u0

theorem row33a120n2 : Block 33 120 2 :=
  @merge 33 120 1 1 row33a120n1 row33a121n1

theorem row33a119n3 : Block 33 119 3 :=
  @merge 33 119 1 2 row33a119n1 row33a120n2

theorem row33a116n6 : Block 33 116 6 :=
  @merge 33 116 3 3 row33a116n3 row33a119n3

theorem s33a122u0 : After 33 122 0 32 :=
  after_end 122 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a122u0)

theorem row33a122n1 : Block 33 122 1 :=
  after_row 122 32 (by decide) s33a122u0

theorem s33a123u0 : After 33 123 0 32 :=
  after_end 123 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a123u0)

theorem row33a123n1 : Block 33 123 1 :=
  after_row 123 32 (by decide) s33a123u0

theorem s33a124u0 : After 33 124 0 32 :=
  after_end 124 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a124u0)

theorem row33a124n1 : Block 33 124 1 :=
  after_row 124 32 (by decide) s33a124u0

theorem row33a123n2 : Block 33 123 2 :=
  @merge 33 123 1 1 row33a123n1 row33a124n1

theorem row33a122n3 : Block 33 122 3 :=
  @merge 33 122 1 2 row33a122n1 row33a123n2

theorem s33a125u0 : After 33 125 0 32 :=
  after_end 125 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a125u0)

theorem row33a125n1 : Block 33 125 1 :=
  after_row 125 32 (by decide) s33a125u0

theorem s33a126u0 : After 33 126 0 32 :=
  after_end 126 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a126u0)

theorem row33a126n1 : Block 33 126 1 :=
  after_row 126 32 (by decide) s33a126u0

theorem s33a127u0 : After 33 127 0 32 :=
  after_end 127 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a127u0)

theorem row33a127n1 : Block 33 127 1 :=
  after_row 127 32 (by decide) s33a127u0

theorem row33a126n2 : Block 33 126 2 :=
  @merge 33 126 1 1 row33a126n1 row33a127n1

theorem row33a125n3 : Block 33 125 3 :=
  @merge 33 125 1 2 row33a125n1 row33a126n2

theorem row33a122n6 : Block 33 122 6 :=
  @merge 33 122 3 3 row33a122n3 row33a125n3

theorem row33a116n12 : Block 33 116 12 :=
  @merge 33 116 6 6 row33a116n6 row33a122n6

theorem s33a128u0 : After 33 128 0 32 :=
  after_end 128 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a128u0)

theorem row33a128n1 : Block 33 128 1 :=
  after_row 128 32 (by decide) s33a128u0

theorem s33a129u0 : After 33 129 0 32 :=
  after_end 129 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a129u0)

theorem row33a129n1 : Block 33 129 1 :=
  after_row 129 32 (by decide) s33a129u0

theorem s33a130u0 : After 33 130 0 32 :=
  after_end 130 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a130u0)

theorem row33a130n1 : Block 33 130 1 :=
  after_row 130 32 (by decide) s33a130u0

theorem row33a129n2 : Block 33 129 2 :=
  @merge 33 129 1 1 row33a129n1 row33a130n1

theorem row33a128n3 : Block 33 128 3 :=
  @merge 33 128 1 2 row33a128n1 row33a129n2

theorem s33a131u0 : After 33 131 0 32 :=
  after_end 131 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a131u0)

theorem row33a131n1 : Block 33 131 1 :=
  after_row 131 32 (by decide) s33a131u0

theorem s33a132u0 : After 33 132 0 32 :=
  after_end 132 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a132u0)

theorem row33a132n1 : Block 33 132 1 :=
  after_row 132 32 (by decide) s33a132u0

theorem s33a133u0 : After 33 133 0 32 :=
  after_end 133 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a133u0)

theorem row33a133n1 : Block 33 133 1 :=
  after_row 133 32 (by decide) s33a133u0

theorem row33a132n2 : Block 33 132 2 :=
  @merge 33 132 1 1 row33a132n1 row33a133n1

theorem row33a131n3 : Block 33 131 3 :=
  @merge 33 131 1 2 row33a131n1 row33a132n2

theorem row33a128n6 : Block 33 128 6 :=
  @merge 33 128 3 3 row33a128n3 row33a131n3

theorem s33a134u0 : After 33 134 0 32 :=
  after_end 134 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a134u0)

theorem row33a134n1 : Block 33 134 1 :=
  after_row 134 32 (by decide) s33a134u0

theorem s33a135u0 : After 33 135 0 32 :=
  after_end 135 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a135u0)

theorem row33a135n1 : Block 33 135 1 :=
  after_row 135 32 (by decide) s33a135u0

theorem s33a136u0 : After 33 136 0 32 :=
  after_end 136 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a136u0)

theorem row33a136n1 : Block 33 136 1 :=
  after_row 136 32 (by decide) s33a136u0

theorem row33a135n2 : Block 33 135 2 :=
  @merge 33 135 1 1 row33a135n1 row33a136n1

theorem row33a134n3 : Block 33 134 3 :=
  @merge 33 134 1 2 row33a134n1 row33a135n2

theorem s33a137u0 : After 33 137 0 32 :=
  after_end 137 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a137u0)

theorem row33a137n1 : Block 33 137 1 :=
  after_row 137 32 (by decide) s33a137u0

theorem s33a138u0 : After 33 138 0 32 :=
  after_end 138 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a138u0)

theorem row33a138n1 : Block 33 138 1 :=
  after_row 138 32 (by decide) s33a138u0

theorem s33a139u0 : After 33 139 0 32 :=
  after_end 139 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a139u0)

theorem row33a139n1 : Block 33 139 1 :=
  after_row 139 32 (by decide) s33a139u0

theorem row33a138n2 : Block 33 138 2 :=
  @merge 33 138 1 1 row33a138n1 row33a139n1

theorem row33a137n3 : Block 33 137 3 :=
  @merge 33 137 1 2 row33a137n1 row33a138n2

theorem row33a134n6 : Block 33 134 6 :=
  @merge 33 134 3 3 row33a134n3 row33a137n3

theorem row33a128n12 : Block 33 128 12 :=
  @merge 33 128 6 6 row33a128n6 row33a134n6

theorem row33a116n24 : Block 33 116 24 :=
  @merge 33 116 12 12 row33a116n12 row33a128n12

theorem s33a140u0 : After 33 140 0 32 :=
  after_end 140 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a140u0)

theorem row33a140n1 : Block 33 140 1 :=
  after_row 140 32 (by decide) s33a140u0

theorem s33a141u0 : After 33 141 0 32 :=
  after_end 141 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a141u0)

theorem row33a141n1 : Block 33 141 1 :=
  after_row 141 32 (by decide) s33a141u0

theorem s33a142u0 : After 33 142 0 32 :=
  after_end 142 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a142u0)

theorem row33a142n1 : Block 33 142 1 :=
  after_row 142 32 (by decide) s33a142u0

theorem row33a141n2 : Block 33 141 2 :=
  @merge 33 141 1 1 row33a141n1 row33a142n1

theorem row33a140n3 : Block 33 140 3 :=
  @merge 33 140 1 2 row33a140n1 row33a141n2

theorem s33a143u0 : After 33 143 0 32 :=
  after_end 143 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a143u0)

theorem row33a143n1 : Block 33 143 1 :=
  after_row 143 32 (by decide) s33a143u0

theorem s33a144u0 : After 33 144 0 32 :=
  after_end 144 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a144u0)

theorem row33a144n1 : Block 33 144 1 :=
  after_row 144 32 (by decide) s33a144u0

theorem s33a145u0 : After 33 145 0 32 :=
  after_end 145 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a145u0)

theorem row33a145n1 : Block 33 145 1 :=
  after_row 145 32 (by decide) s33a145u0

theorem row33a144n2 : Block 33 144 2 :=
  @merge 33 144 1 1 row33a144n1 row33a145n1

theorem row33a143n3 : Block 33 143 3 :=
  @merge 33 143 1 2 row33a143n1 row33a144n2

theorem row33a140n6 : Block 33 140 6 :=
  @merge 33 140 3 3 row33a140n3 row33a143n3

theorem s33a146u0 : After 33 146 0 32 :=
  after_end 146 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a146u0)

theorem row33a146n1 : Block 33 146 1 :=
  after_row 146 32 (by decide) s33a146u0

theorem s33a147u0 : After 33 147 0 32 :=
  after_end 147 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a147u0)

theorem row33a147n1 : Block 33 147 1 :=
  after_row 147 32 (by decide) s33a147u0

theorem s33a148u0 : After 33 148 0 32 :=
  after_end 148 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a148u0)

theorem row33a148n1 : Block 33 148 1 :=
  after_row 148 32 (by decide) s33a148u0

theorem row33a147n2 : Block 33 147 2 :=
  @merge 33 147 1 1 row33a147n1 row33a148n1

theorem row33a146n3 : Block 33 146 3 :=
  @merge 33 146 1 2 row33a146n1 row33a147n2

theorem s33a149u0 : After 33 149 0 32 :=
  after_end 149 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a149u0)

theorem row33a149n1 : Block 33 149 1 :=
  after_row 149 32 (by decide) s33a149u0

theorem s33a150u0 : After 33 150 0 32 :=
  after_end 150 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a150u0)

theorem row33a150n1 : Block 33 150 1 :=
  after_row 150 32 (by decide) s33a150u0

theorem s33a151u0 : After 33 151 0 32 :=
  after_end 151 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a151u0)

theorem row33a151n1 : Block 33 151 1 :=
  after_row 151 32 (by decide) s33a151u0

theorem row33a150n2 : Block 33 150 2 :=
  @merge 33 150 1 1 row33a150n1 row33a151n1

theorem row33a149n3 : Block 33 149 3 :=
  @merge 33 149 1 2 row33a149n1 row33a150n2

theorem row33a146n6 : Block 33 146 6 :=
  @merge 33 146 3 3 row33a146n3 row33a149n3

theorem row33a140n12 : Block 33 140 12 :=
  @merge 33 140 6 6 row33a140n6 row33a146n6

theorem s33a152u0 : After 33 152 0 32 :=
  after_end 152 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a152u0)

theorem row33a152n1 : Block 33 152 1 :=
  after_row 152 32 (by decide) s33a152u0

theorem s33a153u0 : After 33 153 0 32 :=
  after_end 153 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a153u0)

theorem row33a153n1 : Block 33 153 1 :=
  after_row 153 32 (by decide) s33a153u0

theorem s33a154u0 : After 33 154 0 32 :=
  after_end 154 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a154u0)

theorem row33a154n1 : Block 33 154 1 :=
  after_row 154 32 (by decide) s33a154u0

theorem row33a153n2 : Block 33 153 2 :=
  @merge 33 153 1 1 row33a153n1 row33a154n1

theorem row33a152n3 : Block 33 152 3 :=
  @merge 33 152 1 2 row33a152n1 row33a153n2

theorem s33a155u0 : After 33 155 0 32 :=
  after_end 155 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a155u0)

theorem row33a155n1 : Block 33 155 1 :=
  after_row 155 32 (by decide) s33a155u0

theorem s33a156u0 : After 33 156 0 32 :=
  after_end 156 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a156u0)

theorem row33a156n1 : Block 33 156 1 :=
  after_row 156 32 (by decide) s33a156u0

theorem s33a157u0 : After 33 157 0 32 :=
  after_end 157 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a157u0)

theorem row33a157n1 : Block 33 157 1 :=
  after_row 157 32 (by decide) s33a157u0

theorem row33a156n2 : Block 33 156 2 :=
  @merge 33 156 1 1 row33a156n1 row33a157n1

theorem row33a155n3 : Block 33 155 3 :=
  @merge 33 155 1 2 row33a155n1 row33a156n2

theorem row33a152n6 : Block 33 152 6 :=
  @merge 33 152 3 3 row33a152n3 row33a155n3

theorem s33a158u0 : After 33 158 0 32 :=
  after_end 158 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a158u0)

theorem row33a158n1 : Block 33 158 1 :=
  after_row 158 32 (by decide) s33a158u0

theorem s33a159u0 : After 33 159 0 32 :=
  after_end 159 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a159u0)

theorem row33a159n1 : Block 33 159 1 :=
  after_row 159 32 (by decide) s33a159u0

theorem s33a160u0 : After 33 160 0 32 :=
  after_end 160 0 32 (by decide) (by decide) (Light.liftFew Light.cs33a160u0)

theorem row33a160n1 : Block 33 160 1 :=
  after_row 160 32 (by decide) s33a160u0

theorem row33a159n2 : Block 33 159 2 :=
  @merge 33 159 1 1 row33a159n1 row33a160n1

theorem row33a158n3 : Block 33 158 3 :=
  @merge 33 158 1 2 row33a158n1 row33a159n2

theorem s33a161u11 : After 33 161 11 21 :=
  after_end 161 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a161u11)

theorem s33a161u0 : After 33 161 0 32 :=
  after_step 161 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a161u0) s33a161u11

theorem row33a161n1 : Block 33 161 1 :=
  after_row 161 32 (by decide) s33a161u0

theorem s33a162u11 : After 33 162 11 21 :=
  after_end 162 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a162u11)

theorem s33a162u0 : After 33 162 0 32 :=
  after_step 162 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a162u0) s33a162u11

theorem row33a162n1 : Block 33 162 1 :=
  after_row 162 32 (by decide) s33a162u0

theorem s33a163u11 : After 33 163 11 21 :=
  after_end 163 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a163u11)

theorem s33a163u0 : After 33 163 0 32 :=
  after_step 163 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a163u0) s33a163u11

theorem row33a163n1 : Block 33 163 1 :=
  after_row 163 32 (by decide) s33a163u0

theorem row33a162n2 : Block 33 162 2 :=
  @merge 33 162 1 1 row33a162n1 row33a163n1

theorem row33a161n3 : Block 33 161 3 :=
  @merge 33 161 1 2 row33a161n1 row33a162n2

theorem row33a158n6 : Block 33 158 6 :=
  @merge 33 158 3 3 row33a158n3 row33a161n3

theorem row33a152n12 : Block 33 152 12 :=
  @merge 33 152 6 6 row33a152n6 row33a158n6

theorem row33a140n24 : Block 33 140 24 :=
  @merge 33 140 12 12 row33a140n12 row33a152n12

theorem s33a164u11 : After 33 164 11 21 :=
  after_end 164 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a164u11)

theorem s33a164u0 : After 33 164 0 32 :=
  after_step 164 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a164u0) s33a164u11

theorem row33a164n1 : Block 33 164 1 :=
  after_row 164 32 (by decide) s33a164u0

theorem s33a165u11 : After 33 165 11 21 :=
  after_end 165 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a165u11)

theorem s33a165u0 : After 33 165 0 32 :=
  after_step 165 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a165u0) s33a165u11

theorem row33a165n1 : Block 33 165 1 :=
  after_row 165 32 (by decide) s33a165u0

theorem s33a166u11 : After 33 166 11 21 :=
  after_end 166 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a166u11)

theorem s33a166u0 : After 33 166 0 32 :=
  after_step 166 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a166u0) s33a166u11

theorem row33a166n1 : Block 33 166 1 :=
  after_row 166 32 (by decide) s33a166u0

theorem row33a165n2 : Block 33 165 2 :=
  @merge 33 165 1 1 row33a165n1 row33a166n1

theorem row33a164n3 : Block 33 164 3 :=
  @merge 33 164 1 2 row33a164n1 row33a165n2

theorem s33a167u11 : After 33 167 11 21 :=
  after_end 167 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a167u11)

theorem s33a167u0 : After 33 167 0 32 :=
  after_step 167 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a167u0) s33a167u11

theorem row33a167n1 : Block 33 167 1 :=
  after_row 167 32 (by decide) s33a167u0

theorem s33a168u11 : After 33 168 11 21 :=
  after_end 168 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a168u11)

theorem s33a168u0 : After 33 168 0 32 :=
  after_step 168 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a168u0) s33a168u11

theorem row33a168n1 : Block 33 168 1 :=
  after_row 168 32 (by decide) s33a168u0

theorem s33a169u11 : After 33 169 11 21 :=
  after_end 169 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a169u11)

theorem s33a169u0 : After 33 169 0 32 :=
  after_step 169 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a169u0) s33a169u11

theorem row33a169n1 : Block 33 169 1 :=
  after_row 169 32 (by decide) s33a169u0

theorem row33a168n2 : Block 33 168 2 :=
  @merge 33 168 1 1 row33a168n1 row33a169n1

theorem row33a167n3 : Block 33 167 3 :=
  @merge 33 167 1 2 row33a167n1 row33a168n2

theorem row33a164n6 : Block 33 164 6 :=
  @merge 33 164 3 3 row33a164n3 row33a167n3

theorem s33a170u11 : After 33 170 11 21 :=
  after_end 170 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a170u11)

theorem s33a170u0 : After 33 170 0 32 :=
  after_step 170 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a170u0) s33a170u11

theorem row33a170n1 : Block 33 170 1 :=
  after_row 170 32 (by decide) s33a170u0

theorem s33a171u11 : After 33 171 11 21 :=
  after_end 171 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a171u11)

theorem s33a171u0 : After 33 171 0 32 :=
  after_step 171 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a171u0) s33a171u11

theorem row33a171n1 : Block 33 171 1 :=
  after_row 171 32 (by decide) s33a171u0

theorem s33a172u11 : After 33 172 11 21 :=
  after_end 172 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a172u11)

theorem s33a172u0 : After 33 172 0 32 :=
  after_step 172 0 21 10 (by decide) (by decide) (Light.liftEarly Light.cs33a172u0) s33a172u11

theorem row33a172n1 : Block 33 172 1 :=
  after_row 172 32 (by decide) s33a172u0

theorem row33a171n2 : Block 33 171 2 :=
  @merge 33 171 1 1 row33a171n1 row33a172n1

theorem row33a170n3 : Block 33 170 3 :=
  @merge 33 170 1 2 row33a170n1 row33a171n2

theorem s33a173u10 : After 33 173 10 22 :=
  after_end 173 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a173u10)

theorem s33a173u0 : After 33 173 0 32 :=
  after_step 173 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a173u0) s33a173u10

theorem row33a173n1 : Block 33 173 1 :=
  after_row 173 32 (by decide) s33a173u0

theorem s33a174u10 : After 33 174 10 22 :=
  after_end 174 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a174u10)

theorem s33a174u0 : After 33 174 0 32 :=
  after_step 174 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a174u0) s33a174u10

theorem row33a174n1 : Block 33 174 1 :=
  after_row 174 32 (by decide) s33a174u0

theorem s33a175u10 : After 33 175 10 22 :=
  after_end 175 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a175u10)

theorem s33a175u0 : After 33 175 0 32 :=
  after_step 175 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a175u0) s33a175u10

theorem row33a175n1 : Block 33 175 1 :=
  after_row 175 32 (by decide) s33a175u0

theorem row33a174n2 : Block 33 174 2 :=
  @merge 33 174 1 1 row33a174n1 row33a175n1

theorem row33a173n3 : Block 33 173 3 :=
  @merge 33 173 1 2 row33a173n1 row33a174n2

theorem row33a170n6 : Block 33 170 6 :=
  @merge 33 170 3 3 row33a170n3 row33a173n3

theorem row33a164n12 : Block 33 164 12 :=
  @merge 33 164 6 6 row33a164n6 row33a170n6

theorem s33a176u10 : After 33 176 10 22 :=
  after_end 176 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a176u10)

theorem s33a176u0 : After 33 176 0 32 :=
  after_step 176 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a176u0) s33a176u10

theorem row33a176n1 : Block 33 176 1 :=
  after_row 176 32 (by decide) s33a176u0

theorem s33a177u10 : After 33 177 10 22 :=
  after_end 177 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a177u10)

theorem s33a177u0 : After 33 177 0 32 :=
  after_step 177 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a177u0) s33a177u10

theorem row33a177n1 : Block 33 177 1 :=
  after_row 177 32 (by decide) s33a177u0

theorem s33a178u10 : After 33 178 10 22 :=
  after_end 178 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a178u10)

theorem s33a178u0 : After 33 178 0 32 :=
  after_step 178 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a178u0) s33a178u10

theorem row33a178n1 : Block 33 178 1 :=
  after_row 178 32 (by decide) s33a178u0

theorem row33a177n2 : Block 33 177 2 :=
  @merge 33 177 1 1 row33a177n1 row33a178n1

theorem row33a176n3 : Block 33 176 3 :=
  @merge 33 176 1 2 row33a176n1 row33a177n2

theorem s33a179u10 : After 33 179 10 22 :=
  after_end 179 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a179u10)

theorem s33a179u0 : After 33 179 0 32 :=
  after_step 179 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a179u0) s33a179u10

theorem row33a179n1 : Block 33 179 1 :=
  after_row 179 32 (by decide) s33a179u0

theorem s33a180u10 : After 33 180 10 22 :=
  after_end 180 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a180u10)

theorem s33a180u0 : After 33 180 0 32 :=
  after_step 180 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a180u0) s33a180u10

theorem row33a180n1 : Block 33 180 1 :=
  after_row 180 32 (by decide) s33a180u0

theorem s33a181u10 : After 33 181 10 22 :=
  after_end 181 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a181u10)

theorem s33a181u0 : After 33 181 0 32 :=
  after_step 181 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a181u0) s33a181u10

theorem row33a181n1 : Block 33 181 1 :=
  after_row 181 32 (by decide) s33a181u0

theorem row33a180n2 : Block 33 180 2 :=
  @merge 33 180 1 1 row33a180n1 row33a181n1

theorem row33a179n3 : Block 33 179 3 :=
  @merge 33 179 1 2 row33a179n1 row33a180n2

theorem row33a176n6 : Block 33 176 6 :=
  @merge 33 176 3 3 row33a176n3 row33a179n3

theorem s33a182u10 : After 33 182 10 22 :=
  after_end 182 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a182u10)

theorem s33a182u0 : After 33 182 0 32 :=
  after_step 182 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a182u0) s33a182u10

theorem row33a182n1 : Block 33 182 1 :=
  after_row 182 32 (by decide) s33a182u0

theorem s33a183u10 : After 33 183 10 22 :=
  after_end 183 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a183u10)

theorem s33a183u0 : After 33 183 0 32 :=
  after_step 183 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a183u0) s33a183u10

theorem row33a183n1 : Block 33 183 1 :=
  after_row 183 32 (by decide) s33a183u0

theorem s33a184u10 : After 33 184 10 22 :=
  after_end 184 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a184u10)

theorem s33a184u0 : After 33 184 0 32 :=
  after_step 184 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a184u0) s33a184u10

theorem row33a184n1 : Block 33 184 1 :=
  after_row 184 32 (by decide) s33a184u0

theorem row33a183n2 : Block 33 183 2 :=
  @merge 33 183 1 1 row33a183n1 row33a184n1

theorem row33a182n3 : Block 33 182 3 :=
  @merge 33 182 1 2 row33a182n1 row33a183n2

theorem s33a185u10 : After 33 185 10 22 :=
  after_end 185 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a185u10)

theorem s33a185u0 : After 33 185 0 32 :=
  after_step 185 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a185u0) s33a185u10

theorem row33a185n1 : Block 33 185 1 :=
  after_row 185 32 (by decide) s33a185u0

theorem s33a186u10 : After 33 186 10 22 :=
  after_end 186 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a186u10)

theorem s33a186u0 : After 33 186 0 32 :=
  after_step 186 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a186u0) s33a186u10

theorem row33a186n1 : Block 33 186 1 :=
  after_row 186 32 (by decide) s33a186u0

theorem s33a187u10 : After 33 187 10 22 :=
  after_end 187 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a187u10)

theorem s33a187u0 : After 33 187 0 32 :=
  after_step 187 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a187u0) s33a187u10

theorem row33a187n1 : Block 33 187 1 :=
  after_row 187 32 (by decide) s33a187u0

theorem row33a186n2 : Block 33 186 2 :=
  @merge 33 186 1 1 row33a186n1 row33a187n1

theorem row33a185n3 : Block 33 185 3 :=
  @merge 33 185 1 2 row33a185n1 row33a186n2

theorem row33a182n6 : Block 33 182 6 :=
  @merge 33 182 3 3 row33a182n3 row33a185n3

theorem row33a176n12 : Block 33 176 12 :=
  @merge 33 176 6 6 row33a176n6 row33a182n6

theorem row33a164n24 : Block 33 164 24 :=
  @merge 33 164 12 12 row33a164n12 row33a176n12

theorem s33a188u10 : After 33 188 10 22 :=
  after_end 188 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a188u10)

theorem s33a188u0 : After 33 188 0 32 :=
  after_step 188 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a188u0) s33a188u10

theorem row33a188n1 : Block 33 188 1 :=
  after_row 188 32 (by decide) s33a188u0

theorem s33a189u10 : After 33 189 10 22 :=
  after_end 189 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a189u10)

theorem s33a189u0 : After 33 189 0 32 :=
  after_step 189 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a189u0) s33a189u10

theorem row33a189n1 : Block 33 189 1 :=
  after_row 189 32 (by decide) s33a189u0

theorem s33a190u10 : After 33 190 10 22 :=
  after_end 190 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a190u10)

theorem s33a190u0 : After 33 190 0 32 :=
  after_step 190 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a190u0) s33a190u10

theorem row33a190n1 : Block 33 190 1 :=
  after_row 190 32 (by decide) s33a190u0

theorem row33a189n2 : Block 33 189 2 :=
  @merge 33 189 1 1 row33a189n1 row33a190n1

theorem row33a188n3 : Block 33 188 3 :=
  @merge 33 188 1 2 row33a188n1 row33a189n2

theorem s33a191u10 : After 33 191 10 22 :=
  after_end 191 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a191u10)

theorem s33a191u0 : After 33 191 0 32 :=
  after_step 191 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a191u0) s33a191u10

theorem row33a191n1 : Block 33 191 1 :=
  after_row 191 32 (by decide) s33a191u0

theorem s33a192u10 : After 33 192 10 22 :=
  after_end 192 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a192u10)

theorem s33a192u0 : After 33 192 0 32 :=
  after_step 192 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a192u0) s33a192u10

theorem row33a192n1 : Block 33 192 1 :=
  after_row 192 32 (by decide) s33a192u0

theorem s33a193u10 : After 33 193 10 22 :=
  after_end 193 10 22 (by decide) (by decide) (Light.liftFew Light.cs33a193u10)

theorem s33a193u0 : After 33 193 0 32 :=
  after_step 193 0 22 9 (by decide) (by decide) (Light.liftEarly Light.cs33a193u0) s33a193u10

theorem row33a193n1 : Block 33 193 1 :=
  after_row 193 32 (by decide) s33a193u0

theorem row33a192n2 : Block 33 192 2 :=
  @merge 33 192 1 1 row33a192n1 row33a193n1

theorem row33a191n3 : Block 33 191 3 :=
  @merge 33 191 1 2 row33a191n1 row33a192n2

theorem row33a188n6 : Block 33 188 6 :=
  @merge 33 188 3 3 row33a188n3 row33a191n3

theorem s33a194u9 : After 33 194 9 23 :=
  after_end 194 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a194u9)

theorem s33a194u0 : After 33 194 0 32 :=
  after_step 194 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a194u0) s33a194u9

theorem row33a194n1 : Block 33 194 1 :=
  after_row 194 32 (by decide) s33a194u0

theorem s33a195u9 : After 33 195 9 23 :=
  after_end 195 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a195u9)

theorem s33a195u0 : After 33 195 0 32 :=
  after_step 195 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a195u0) s33a195u9

theorem row33a195n1 : Block 33 195 1 :=
  after_row 195 32 (by decide) s33a195u0

theorem s33a196u9 : After 33 196 9 23 :=
  after_end 196 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a196u9)

theorem s33a196u0 : After 33 196 0 32 :=
  after_step 196 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a196u0) s33a196u9

theorem row33a196n1 : Block 33 196 1 :=
  after_row 196 32 (by decide) s33a196u0

theorem row33a195n2 : Block 33 195 2 :=
  @merge 33 195 1 1 row33a195n1 row33a196n1

theorem row33a194n3 : Block 33 194 3 :=
  @merge 33 194 1 2 row33a194n1 row33a195n2

theorem s33a197u9 : After 33 197 9 23 :=
  after_end 197 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a197u9)

theorem s33a197u0 : After 33 197 0 32 :=
  after_step 197 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a197u0) s33a197u9

theorem row33a197n1 : Block 33 197 1 :=
  after_row 197 32 (by decide) s33a197u0

theorem s33a198u9 : After 33 198 9 23 :=
  after_end 198 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a198u9)

theorem s33a198u0 : After 33 198 0 32 :=
  after_step 198 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a198u0) s33a198u9

theorem row33a198n1 : Block 33 198 1 :=
  after_row 198 32 (by decide) s33a198u0

theorem s33a199u9 : After 33 199 9 23 :=
  after_end 199 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a199u9)

theorem s33a199u0 : After 33 199 0 32 :=
  after_step 199 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a199u0) s33a199u9

theorem row33a199n1 : Block 33 199 1 :=
  after_row 199 32 (by decide) s33a199u0

theorem row33a198n2 : Block 33 198 2 :=
  @merge 33 198 1 1 row33a198n1 row33a199n1

theorem row33a197n3 : Block 33 197 3 :=
  @merge 33 197 1 2 row33a197n1 row33a198n2

theorem row33a194n6 : Block 33 194 6 :=
  @merge 33 194 3 3 row33a194n3 row33a197n3

theorem row33a188n12 : Block 33 188 12 :=
  @merge 33 188 6 6 row33a188n6 row33a194n6

theorem s33a200u9 : After 33 200 9 23 :=
  after_end 200 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a200u9)

theorem s33a200u0 : After 33 200 0 32 :=
  after_step 200 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a200u0) s33a200u9

theorem row33a200n1 : Block 33 200 1 :=
  after_row 200 32 (by decide) s33a200u0

theorem s33a201u9 : After 33 201 9 23 :=
  after_end 201 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a201u9)

theorem s33a201u0 : After 33 201 0 32 :=
  after_step 201 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a201u0) s33a201u9

theorem row33a201n1 : Block 33 201 1 :=
  after_row 201 32 (by decide) s33a201u0

theorem s33a202u9 : After 33 202 9 23 :=
  after_end 202 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a202u9)

theorem s33a202u0 : After 33 202 0 32 :=
  after_step 202 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a202u0) s33a202u9

theorem row33a202n1 : Block 33 202 1 :=
  after_row 202 32 (by decide) s33a202u0

theorem row33a201n2 : Block 33 201 2 :=
  @merge 33 201 1 1 row33a201n1 row33a202n1

theorem row33a200n3 : Block 33 200 3 :=
  @merge 33 200 1 2 row33a200n1 row33a201n2

theorem s33a203u9 : After 33 203 9 23 :=
  after_end 203 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a203u9)

theorem s33a203u0 : After 33 203 0 32 :=
  after_step 203 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a203u0) s33a203u9

theorem row33a203n1 : Block 33 203 1 :=
  after_row 203 32 (by decide) s33a203u0

theorem s33a204u9 : After 33 204 9 23 :=
  after_end 204 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a204u9)

theorem s33a204u0 : After 33 204 0 32 :=
  after_step 204 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a204u0) s33a204u9

theorem row33a204n1 : Block 33 204 1 :=
  after_row 204 32 (by decide) s33a204u0

theorem s33a205u9 : After 33 205 9 23 :=
  after_end 205 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a205u9)

theorem s33a205u0 : After 33 205 0 32 :=
  after_step 205 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a205u0) s33a205u9

theorem row33a205n1 : Block 33 205 1 :=
  after_row 205 32 (by decide) s33a205u0

theorem row33a204n2 : Block 33 204 2 :=
  @merge 33 204 1 1 row33a204n1 row33a205n1

theorem row33a203n3 : Block 33 203 3 :=
  @merge 33 203 1 2 row33a203n1 row33a204n2

theorem row33a200n6 : Block 33 200 6 :=
  @merge 33 200 3 3 row33a200n3 row33a203n3

theorem s33a206u9 : After 33 206 9 23 :=
  after_end 206 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a206u9)

theorem s33a206u0 : After 33 206 0 32 :=
  after_step 206 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a206u0) s33a206u9

theorem row33a206n1 : Block 33 206 1 :=
  after_row 206 32 (by decide) s33a206u0

theorem s33a207u9 : After 33 207 9 23 :=
  after_end 207 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a207u9)

theorem s33a207u0 : After 33 207 0 32 :=
  after_step 207 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a207u0) s33a207u9

theorem row33a207n1 : Block 33 207 1 :=
  after_row 207 32 (by decide) s33a207u0

theorem s33a208u9 : After 33 208 9 23 :=
  after_end 208 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a208u9)

theorem s33a208u0 : After 33 208 0 32 :=
  after_step 208 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a208u0) s33a208u9

theorem row33a208n1 : Block 33 208 1 :=
  after_row 208 32 (by decide) s33a208u0

theorem row33a207n2 : Block 33 207 2 :=
  @merge 33 207 1 1 row33a207n1 row33a208n1

theorem row33a206n3 : Block 33 206 3 :=
  @merge 33 206 1 2 row33a206n1 row33a207n2

theorem s33a209u9 : After 33 209 9 23 :=
  after_end 209 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a209u9)

theorem s33a209u0 : After 33 209 0 32 :=
  after_step 209 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a209u0) s33a209u9

theorem row33a209n1 : Block 33 209 1 :=
  after_row 209 32 (by decide) s33a209u0

theorem s33a210u9 : After 33 210 9 23 :=
  after_end 210 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a210u9)

theorem s33a210u0 : After 33 210 0 32 :=
  after_step 210 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a210u0) s33a210u9

theorem row33a210n1 : Block 33 210 1 :=
  after_row 210 32 (by decide) s33a210u0

theorem s33a211u9 : After 33 211 9 23 :=
  after_end 211 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a211u9)

theorem s33a211u0 : After 33 211 0 32 :=
  after_step 211 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a211u0) s33a211u9

theorem row33a211n1 : Block 33 211 1 :=
  after_row 211 32 (by decide) s33a211u0

theorem row33a210n2 : Block 33 210 2 :=
  @merge 33 210 1 1 row33a210n1 row33a211n1

theorem row33a209n3 : Block 33 209 3 :=
  @merge 33 209 1 2 row33a209n1 row33a210n2

theorem row33a206n6 : Block 33 206 6 :=
  @merge 33 206 3 3 row33a206n3 row33a209n3

theorem row33a200n12 : Block 33 200 12 :=
  @merge 33 200 6 6 row33a200n6 row33a206n6

theorem row33a188n24 : Block 33 188 24 :=
  @merge 33 188 12 12 row33a188n12 row33a200n12

theorem s33a212u9 : After 33 212 9 23 :=
  after_end 212 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a212u9)

theorem s33a212u0 : After 33 212 0 32 :=
  after_step 212 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a212u0) s33a212u9

theorem row33a212n1 : Block 33 212 1 :=
  after_row 212 32 (by decide) s33a212u0

theorem s33a213u9 : After 33 213 9 23 :=
  after_end 213 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a213u9)

theorem s33a213u0 : After 33 213 0 32 :=
  after_step 213 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a213u0) s33a213u9

theorem row33a213n1 : Block 33 213 1 :=
  after_row 213 32 (by decide) s33a213u0

theorem s33a214u9 : After 33 214 9 23 :=
  after_end 214 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a214u9)

theorem s33a214u0 : After 33 214 0 32 :=
  after_step 214 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a214u0) s33a214u9

theorem row33a214n1 : Block 33 214 1 :=
  after_row 214 32 (by decide) s33a214u0

theorem row33a213n2 : Block 33 213 2 :=
  @merge 33 213 1 1 row33a213n1 row33a214n1

theorem row33a212n3 : Block 33 212 3 :=
  @merge 33 212 1 2 row33a212n1 row33a213n2

theorem s33a215u9 : After 33 215 9 23 :=
  after_end 215 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a215u9)

theorem s33a215u0 : After 33 215 0 32 :=
  after_step 215 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a215u0) s33a215u9

theorem row33a215n1 : Block 33 215 1 :=
  after_row 215 32 (by decide) s33a215u0

theorem s33a216u9 : After 33 216 9 23 :=
  after_end 216 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a216u9)

theorem s33a216u0 : After 33 216 0 32 :=
  after_step 216 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a216u0) s33a216u9

theorem row33a216n1 : Block 33 216 1 :=
  after_row 216 32 (by decide) s33a216u0

theorem s33a217u9 : After 33 217 9 23 :=
  after_end 217 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a217u9)

theorem s33a217u0 : After 33 217 0 32 :=
  after_step 217 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a217u0) s33a217u9

theorem row33a217n1 : Block 33 217 1 :=
  after_row 217 32 (by decide) s33a217u0

theorem row33a216n2 : Block 33 216 2 :=
  @merge 33 216 1 1 row33a216n1 row33a217n1

theorem row33a215n3 : Block 33 215 3 :=
  @merge 33 215 1 2 row33a215n1 row33a216n2

theorem row33a212n6 : Block 33 212 6 :=
  @merge 33 212 3 3 row33a212n3 row33a215n3

theorem s33a218u9 : After 33 218 9 23 :=
  after_end 218 9 23 (by decide) (by decide) (Light.liftFew Light.cs33a218u9)

theorem s33a218u0 : After 33 218 0 32 :=
  after_step 218 0 23 8 (by decide) (by decide) (Light.liftEarly Light.cs33a218u0) s33a218u9

theorem row33a218n1 : Block 33 218 1 :=
  after_row 218 32 (by decide) s33a218u0

theorem s33a219u8 : After 33 219 8 24 :=
  after_end 219 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a219u8)

theorem s33a219u0 : After 33 219 0 32 :=
  after_step 219 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a219u0) s33a219u8

theorem row33a219n1 : Block 33 219 1 :=
  after_row 219 32 (by decide) s33a219u0

theorem s33a220u8 : After 33 220 8 24 :=
  after_end 220 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a220u8)

theorem s33a220u0 : After 33 220 0 32 :=
  after_step 220 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a220u0) s33a220u8

theorem row33a220n1 : Block 33 220 1 :=
  after_row 220 32 (by decide) s33a220u0

theorem row33a219n2 : Block 33 219 2 :=
  @merge 33 219 1 1 row33a219n1 row33a220n1

theorem row33a218n3 : Block 33 218 3 :=
  @merge 33 218 1 2 row33a218n1 row33a219n2

theorem s33a221u8 : After 33 221 8 24 :=
  after_end 221 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a221u8)

theorem s33a221u0 : After 33 221 0 32 :=
  after_step 221 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a221u0) s33a221u8

theorem row33a221n1 : Block 33 221 1 :=
  after_row 221 32 (by decide) s33a221u0

theorem s33a222u8 : After 33 222 8 24 :=
  after_end 222 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a222u8)

theorem s33a222u0 : After 33 222 0 32 :=
  after_step 222 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a222u0) s33a222u8

theorem row33a222n1 : Block 33 222 1 :=
  after_row 222 32 (by decide) s33a222u0

theorem s33a223u8 : After 33 223 8 24 :=
  after_end 223 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a223u8)

theorem s33a223u0 : After 33 223 0 32 :=
  after_step 223 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a223u0) s33a223u8

theorem row33a223n1 : Block 33 223 1 :=
  after_row 223 32 (by decide) s33a223u0

theorem row33a222n2 : Block 33 222 2 :=
  @merge 33 222 1 1 row33a222n1 row33a223n1

theorem row33a221n3 : Block 33 221 3 :=
  @merge 33 221 1 2 row33a221n1 row33a222n2

theorem row33a218n6 : Block 33 218 6 :=
  @merge 33 218 3 3 row33a218n3 row33a221n3

theorem row33a212n12 : Block 33 212 12 :=
  @merge 33 212 6 6 row33a212n6 row33a218n6

theorem s33a224u8 : After 33 224 8 24 :=
  after_end 224 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a224u8)

theorem s33a224u0 : After 33 224 0 32 :=
  after_step 224 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a224u0) s33a224u8

theorem row33a224n1 : Block 33 224 1 :=
  after_row 224 32 (by decide) s33a224u0

theorem s33a225u8 : After 33 225 8 24 :=
  after_end 225 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a225u8)

theorem s33a225u0 : After 33 225 0 32 :=
  after_step 225 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a225u0) s33a225u8

theorem row33a225n1 : Block 33 225 1 :=
  after_row 225 32 (by decide) s33a225u0

theorem s33a226u8 : After 33 226 8 24 :=
  after_end 226 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a226u8)

theorem s33a226u0 : After 33 226 0 32 :=
  after_step 226 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a226u0) s33a226u8

theorem row33a226n1 : Block 33 226 1 :=
  after_row 226 32 (by decide) s33a226u0

theorem row33a225n2 : Block 33 225 2 :=
  @merge 33 225 1 1 row33a225n1 row33a226n1

theorem row33a224n3 : Block 33 224 3 :=
  @merge 33 224 1 2 row33a224n1 row33a225n2

theorem s33a227u8 : After 33 227 8 24 :=
  after_end 227 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a227u8)

theorem s33a227u0 : After 33 227 0 32 :=
  after_step 227 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a227u0) s33a227u8

theorem row33a227n1 : Block 33 227 1 :=
  after_row 227 32 (by decide) s33a227u0

theorem s33a228u8 : After 33 228 8 24 :=
  after_end 228 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a228u8)

theorem s33a228u0 : After 33 228 0 32 :=
  after_step 228 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a228u0) s33a228u8

theorem row33a228n1 : Block 33 228 1 :=
  after_row 228 32 (by decide) s33a228u0

theorem s33a229u8 : After 33 229 8 24 :=
  after_end 229 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a229u8)

theorem s33a229u0 : After 33 229 0 32 :=
  after_step 229 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a229u0) s33a229u8

theorem row33a229n1 : Block 33 229 1 :=
  after_row 229 32 (by decide) s33a229u0

theorem row33a228n2 : Block 33 228 2 :=
  @merge 33 228 1 1 row33a228n1 row33a229n1

theorem row33a227n3 : Block 33 227 3 :=
  @merge 33 227 1 2 row33a227n1 row33a228n2

theorem row33a224n6 : Block 33 224 6 :=
  @merge 33 224 3 3 row33a224n3 row33a227n3

theorem s33a230u8 : After 33 230 8 24 :=
  after_end 230 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a230u8)

theorem s33a230u0 : After 33 230 0 32 :=
  after_step 230 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a230u0) s33a230u8

theorem row33a230n1 : Block 33 230 1 :=
  after_row 230 32 (by decide) s33a230u0

theorem s33a231u8 : After 33 231 8 24 :=
  after_end 231 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a231u8)

theorem s33a231u0 : After 33 231 0 32 :=
  after_step 231 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a231u0) s33a231u8

theorem row33a231n1 : Block 33 231 1 :=
  after_row 231 32 (by decide) s33a231u0

theorem s33a232u8 : After 33 232 8 24 :=
  after_end 232 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a232u8)

theorem s33a232u0 : After 33 232 0 32 :=
  after_step 232 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a232u0) s33a232u8

theorem row33a232n1 : Block 33 232 1 :=
  after_row 232 32 (by decide) s33a232u0

theorem row33a231n2 : Block 33 231 2 :=
  @merge 33 231 1 1 row33a231n1 row33a232n1

theorem row33a230n3 : Block 33 230 3 :=
  @merge 33 230 1 2 row33a230n1 row33a231n2

theorem s33a233u8 : After 33 233 8 24 :=
  after_end 233 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a233u8)

theorem s33a233u0 : After 33 233 0 32 :=
  after_step 233 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a233u0) s33a233u8

theorem row33a233n1 : Block 33 233 1 :=
  after_row 233 32 (by decide) s33a233u0

theorem s33a234u8 : After 33 234 8 24 :=
  after_end 234 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a234u8)

theorem s33a234u0 : After 33 234 0 32 :=
  after_step 234 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a234u0) s33a234u8

theorem row33a234n1 : Block 33 234 1 :=
  after_row 234 32 (by decide) s33a234u0

theorem s33a235u8 : After 33 235 8 24 :=
  after_end 235 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a235u8)

theorem s33a235u0 : After 33 235 0 32 :=
  after_step 235 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a235u0) s33a235u8

theorem row33a235n1 : Block 33 235 1 :=
  after_row 235 32 (by decide) s33a235u0

theorem row33a234n2 : Block 33 234 2 :=
  @merge 33 234 1 1 row33a234n1 row33a235n1

theorem row33a233n3 : Block 33 233 3 :=
  @merge 33 233 1 2 row33a233n1 row33a234n2

theorem row33a230n6 : Block 33 230 6 :=
  @merge 33 230 3 3 row33a230n3 row33a233n3

theorem row33a224n12 : Block 33 224 12 :=
  @merge 33 224 6 6 row33a224n6 row33a230n6

theorem row33a212n24 : Block 33 212 24 :=
  @merge 33 212 12 12 row33a212n12 row33a224n12

theorem s33a236u8 : After 33 236 8 24 :=
  after_end 236 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a236u8)

theorem s33a236u0 : After 33 236 0 32 :=
  after_step 236 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a236u0) s33a236u8

theorem row33a236n1 : Block 33 236 1 :=
  after_row 236 32 (by decide) s33a236u0

theorem s33a237u8 : After 33 237 8 24 :=
  after_end 237 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a237u8)

theorem s33a237u0 : After 33 237 0 32 :=
  after_step 237 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a237u0) s33a237u8

theorem row33a237n1 : Block 33 237 1 :=
  after_row 237 32 (by decide) s33a237u0

theorem s33a238u8 : After 33 238 8 24 :=
  after_end 238 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a238u8)

theorem s33a238u0 : After 33 238 0 32 :=
  after_step 238 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a238u0) s33a238u8

theorem row33a238n1 : Block 33 238 1 :=
  after_row 238 32 (by decide) s33a238u0

theorem row33a237n2 : Block 33 237 2 :=
  @merge 33 237 1 1 row33a237n1 row33a238n1

theorem row33a236n3 : Block 33 236 3 :=
  @merge 33 236 1 2 row33a236n1 row33a237n2

theorem s33a239u8 : After 33 239 8 24 :=
  after_end 239 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a239u8)

theorem s33a239u0 : After 33 239 0 32 :=
  after_step 239 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a239u0) s33a239u8

theorem row33a239n1 : Block 33 239 1 :=
  after_row 239 32 (by decide) s33a239u0

theorem s33a240u8 : After 33 240 8 24 :=
  after_end 240 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a240u8)

theorem s33a240u0 : After 33 240 0 32 :=
  after_step 240 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a240u0) s33a240u8

theorem row33a240n1 : Block 33 240 1 :=
  after_row 240 32 (by decide) s33a240u0

theorem s33a241u8 : After 33 241 8 24 :=
  after_end 241 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a241u8)

theorem s33a241u0 : After 33 241 0 32 :=
  after_step 241 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a241u0) s33a241u8

theorem row33a241n1 : Block 33 241 1 :=
  after_row 241 32 (by decide) s33a241u0

theorem row33a240n2 : Block 33 240 2 :=
  @merge 33 240 1 1 row33a240n1 row33a241n1

theorem row33a239n3 : Block 33 239 3 :=
  @merge 33 239 1 2 row33a239n1 row33a240n2

theorem row33a236n6 : Block 33 236 6 :=
  @merge 33 236 3 3 row33a236n3 row33a239n3

theorem s33a242u8 : After 33 242 8 24 :=
  after_end 242 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a242u8)

theorem s33a242u0 : After 33 242 0 32 :=
  after_step 242 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a242u0) s33a242u8

theorem row33a242n1 : Block 33 242 1 :=
  after_row 242 32 (by decide) s33a242u0

theorem s33a243u8 : After 33 243 8 24 :=
  after_end 243 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a243u8)

theorem s33a243u0 : After 33 243 0 32 :=
  after_step 243 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a243u0) s33a243u8

theorem row33a243n1 : Block 33 243 1 :=
  after_row 243 32 (by decide) s33a243u0

theorem s33a244u8 : After 33 244 8 24 :=
  after_end 244 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a244u8)

theorem s33a244u0 : After 33 244 0 32 :=
  after_step 244 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a244u0) s33a244u8

theorem row33a244n1 : Block 33 244 1 :=
  after_row 244 32 (by decide) s33a244u0

theorem row33a243n2 : Block 33 243 2 :=
  @merge 33 243 1 1 row33a243n1 row33a244n1

theorem row33a242n3 : Block 33 242 3 :=
  @merge 33 242 1 2 row33a242n1 row33a243n2

theorem s33a245u8 : After 33 245 8 24 :=
  after_end 245 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a245u8)

theorem s33a245u0 : After 33 245 0 32 :=
  after_step 245 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a245u0) s33a245u8

theorem row33a245n1 : Block 33 245 1 :=
  after_row 245 32 (by decide) s33a245u0

theorem s33a246u8 : After 33 246 8 24 :=
  after_end 246 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a246u8)

theorem s33a246u0 : After 33 246 0 32 :=
  after_step 246 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a246u0) s33a246u8

theorem row33a246n1 : Block 33 246 1 :=
  after_row 246 32 (by decide) s33a246u0

theorem s33a247u8 : After 33 247 8 24 :=
  after_end 247 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a247u8)

theorem s33a247u0 : After 33 247 0 32 :=
  after_step 247 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a247u0) s33a247u8

theorem row33a247n1 : Block 33 247 1 :=
  after_row 247 32 (by decide) s33a247u0

theorem row33a246n2 : Block 33 246 2 :=
  @merge 33 246 1 1 row33a246n1 row33a247n1

theorem row33a245n3 : Block 33 245 3 :=
  @merge 33 245 1 2 row33a245n1 row33a246n2

theorem row33a242n6 : Block 33 242 6 :=
  @merge 33 242 3 3 row33a242n3 row33a245n3

theorem row33a236n12 : Block 33 236 12 :=
  @merge 33 236 6 6 row33a236n6 row33a242n6

theorem s33a248u8 : After 33 248 8 24 :=
  after_end 248 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a248u8)

theorem s33a248u0 : After 33 248 0 32 :=
  after_step 248 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a248u0) s33a248u8

theorem row33a248n1 : Block 33 248 1 :=
  after_row 248 32 (by decide) s33a248u0

theorem s33a249u8 : After 33 249 8 24 :=
  after_end 249 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a249u8)

theorem s33a249u0 : After 33 249 0 32 :=
  after_step 249 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a249u0) s33a249u8

theorem row33a249n1 : Block 33 249 1 :=
  after_row 249 32 (by decide) s33a249u0

theorem s33a250u8 : After 33 250 8 24 :=
  after_end 250 8 24 (by decide) (by decide) (Light.liftFew Light.cs33a250u8)

theorem s33a250u0 : After 33 250 0 32 :=
  after_step 250 0 24 7 (by decide) (by decide) (Light.liftEarly Light.cs33a250u0) s33a250u8

theorem row33a250n1 : Block 33 250 1 :=
  after_row 250 32 (by decide) s33a250u0

theorem row33a249n2 : Block 33 249 2 :=
  @merge 33 249 1 1 row33a249n1 row33a250n1

theorem row33a248n3 : Block 33 248 3 :=
  @merge 33 248 1 2 row33a248n1 row33a249n2

theorem s33a251u7 : After 33 251 7 25 :=
  after_end 251 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a251u7)

theorem s33a251u0 : After 33 251 0 32 :=
  after_step 251 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a251u0) s33a251u7

theorem row33a251n1 : Block 33 251 1 :=
  after_row 251 32 (by decide) s33a251u0

theorem s33a252u7 : After 33 252 7 25 :=
  after_end 252 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a252u7)

theorem s33a252u0 : After 33 252 0 32 :=
  after_step 252 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a252u0) s33a252u7

theorem row33a252n1 : Block 33 252 1 :=
  after_row 252 32 (by decide) s33a252u0

theorem s33a253u7 : After 33 253 7 25 :=
  after_end 253 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a253u7)

theorem s33a253u0 : After 33 253 0 32 :=
  after_step 253 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a253u0) s33a253u7

theorem row33a253n1 : Block 33 253 1 :=
  after_row 253 32 (by decide) s33a253u0

theorem row33a252n2 : Block 33 252 2 :=
  @merge 33 252 1 1 row33a252n1 row33a253n1

theorem row33a251n3 : Block 33 251 3 :=
  @merge 33 251 1 2 row33a251n1 row33a252n2

theorem row33a248n6 : Block 33 248 6 :=
  @merge 33 248 3 3 row33a248n3 row33a251n3

theorem s33a254u7 : After 33 254 7 25 :=
  after_end 254 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a254u7)

theorem s33a254u0 : After 33 254 0 32 :=
  after_step 254 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a254u0) s33a254u7

theorem row33a254n1 : Block 33 254 1 :=
  after_row 254 32 (by decide) s33a254u0

theorem s33a255u7 : After 33 255 7 25 :=
  after_end 255 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a255u7)

theorem s33a255u0 : After 33 255 0 32 :=
  after_step 255 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a255u0) s33a255u7

theorem row33a255n1 : Block 33 255 1 :=
  after_row 255 32 (by decide) s33a255u0

theorem s33a256u7 : After 33 256 7 25 :=
  after_end 256 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a256u7)

theorem s33a256u0 : After 33 256 0 32 :=
  after_step 256 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a256u0) s33a256u7

theorem row33a256n1 : Block 33 256 1 :=
  after_row 256 32 (by decide) s33a256u0

theorem row33a255n2 : Block 33 255 2 :=
  @merge 33 255 1 1 row33a255n1 row33a256n1

theorem row33a254n3 : Block 33 254 3 :=
  @merge 33 254 1 2 row33a254n1 row33a255n2

theorem s33a257u7 : After 33 257 7 25 :=
  after_end 257 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a257u7)

theorem s33a257u0 : After 33 257 0 32 :=
  after_step 257 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a257u0) s33a257u7

theorem row33a257n1 : Block 33 257 1 :=
  after_row 257 32 (by decide) s33a257u0

theorem s33a258u7 : After 33 258 7 25 :=
  after_end 258 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a258u7)

theorem s33a258u0 : After 33 258 0 32 :=
  after_step 258 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a258u0) s33a258u7

theorem row33a258n1 : Block 33 258 1 :=
  after_row 258 32 (by decide) s33a258u0

theorem s33a259u7 : After 33 259 7 25 :=
  after_end 259 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a259u7)

theorem s33a259u0 : After 33 259 0 32 :=
  after_step 259 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a259u0) s33a259u7

theorem row33a259n1 : Block 33 259 1 :=
  after_row 259 32 (by decide) s33a259u0

theorem row33a258n2 : Block 33 258 2 :=
  @merge 33 258 1 1 row33a258n1 row33a259n1

theorem row33a257n3 : Block 33 257 3 :=
  @merge 33 257 1 2 row33a257n1 row33a258n2

theorem row33a254n6 : Block 33 254 6 :=
  @merge 33 254 3 3 row33a254n3 row33a257n3

theorem row33a248n12 : Block 33 248 12 :=
  @merge 33 248 6 6 row33a248n6 row33a254n6

theorem row33a236n24 : Block 33 236 24 :=
  @merge 33 236 12 12 row33a236n12 row33a248n12

theorem s33a260u7 : After 33 260 7 25 :=
  after_end 260 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a260u7)

theorem s33a260u0 : After 33 260 0 32 :=
  after_step 260 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a260u0) s33a260u7

theorem row33a260n1 : Block 33 260 1 :=
  after_row 260 32 (by decide) s33a260u0

theorem s33a261u7 : After 33 261 7 25 :=
  after_end 261 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a261u7)

theorem s33a261u0 : After 33 261 0 32 :=
  after_step 261 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a261u0) s33a261u7

theorem row33a261n1 : Block 33 261 1 :=
  after_row 261 32 (by decide) s33a261u0

theorem s33a262u7 : After 33 262 7 25 :=
  after_end 262 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a262u7)

theorem s33a262u0 : After 33 262 0 32 :=
  after_step 262 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a262u0) s33a262u7

theorem row33a262n1 : Block 33 262 1 :=
  after_row 262 32 (by decide) s33a262u0

theorem row33a261n2 : Block 33 261 2 :=
  @merge 33 261 1 1 row33a261n1 row33a262n1

theorem row33a260n3 : Block 33 260 3 :=
  @merge 33 260 1 2 row33a260n1 row33a261n2

theorem s33a263u7 : After 33 263 7 25 :=
  after_end 263 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a263u7)

theorem s33a263u0 : After 33 263 0 32 :=
  after_step 263 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a263u0) s33a263u7

theorem row33a263n1 : Block 33 263 1 :=
  after_row 263 32 (by decide) s33a263u0

theorem s33a264u7 : After 33 264 7 25 :=
  after_end 264 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a264u7)

theorem s33a264u0 : After 33 264 0 32 :=
  after_step 264 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a264u0) s33a264u7

theorem row33a264n1 : Block 33 264 1 :=
  after_row 264 32 (by decide) s33a264u0

theorem s33a265u7 : After 33 265 7 25 :=
  after_end 265 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a265u7)

theorem s33a265u0 : After 33 265 0 32 :=
  after_step 265 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a265u0) s33a265u7

theorem row33a265n1 : Block 33 265 1 :=
  after_row 265 32 (by decide) s33a265u0

theorem row33a264n2 : Block 33 264 2 :=
  @merge 33 264 1 1 row33a264n1 row33a265n1

theorem row33a263n3 : Block 33 263 3 :=
  @merge 33 263 1 2 row33a263n1 row33a264n2

theorem row33a260n6 : Block 33 260 6 :=
  @merge 33 260 3 3 row33a260n3 row33a263n3

theorem s33a266u7 : After 33 266 7 25 :=
  after_end 266 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a266u7)

theorem s33a266u0 : After 33 266 0 32 :=
  after_step 266 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a266u0) s33a266u7

theorem row33a266n1 : Block 33 266 1 :=
  after_row 266 32 (by decide) s33a266u0

theorem s33a267u7 : After 33 267 7 25 :=
  after_end 267 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a267u7)

theorem s33a267u0 : After 33 267 0 32 :=
  after_step 267 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a267u0) s33a267u7

theorem row33a267n1 : Block 33 267 1 :=
  after_row 267 32 (by decide) s33a267u0

theorem s33a268u7 : After 33 268 7 25 :=
  after_end 268 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a268u7)

theorem s33a268u0 : After 33 268 0 32 :=
  after_step 268 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a268u0) s33a268u7

theorem row33a268n1 : Block 33 268 1 :=
  after_row 268 32 (by decide) s33a268u0

theorem row33a267n2 : Block 33 267 2 :=
  @merge 33 267 1 1 row33a267n1 row33a268n1

theorem row33a266n3 : Block 33 266 3 :=
  @merge 33 266 1 2 row33a266n1 row33a267n2

theorem s33a269u7 : After 33 269 7 25 :=
  after_end 269 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a269u7)

theorem s33a269u0 : After 33 269 0 32 :=
  after_step 269 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a269u0) s33a269u7

theorem row33a269n1 : Block 33 269 1 :=
  after_row 269 32 (by decide) s33a269u0

theorem s33a270u7 : After 33 270 7 25 :=
  after_end 270 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a270u7)

theorem s33a270u0 : After 33 270 0 32 :=
  after_step 270 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a270u0) s33a270u7

theorem row33a270n1 : Block 33 270 1 :=
  after_row 270 32 (by decide) s33a270u0

theorem s33a271u7 : After 33 271 7 25 :=
  after_end 271 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a271u7)

theorem s33a271u0 : After 33 271 0 32 :=
  after_step 271 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a271u0) s33a271u7

theorem row33a271n1 : Block 33 271 1 :=
  after_row 271 32 (by decide) s33a271u0

theorem row33a270n2 : Block 33 270 2 :=
  @merge 33 270 1 1 row33a270n1 row33a271n1

theorem row33a269n3 : Block 33 269 3 :=
  @merge 33 269 1 2 row33a269n1 row33a270n2

theorem row33a266n6 : Block 33 266 6 :=
  @merge 33 266 3 3 row33a266n3 row33a269n3

theorem row33a260n12 : Block 33 260 12 :=
  @merge 33 260 6 6 row33a260n6 row33a266n6

theorem s33a272u7 : After 33 272 7 25 :=
  after_end 272 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a272u7)

theorem s33a272u0 : After 33 272 0 32 :=
  after_step 272 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a272u0) s33a272u7

theorem row33a272n1 : Block 33 272 1 :=
  after_row 272 32 (by decide) s33a272u0

theorem s33a273u7 : After 33 273 7 25 :=
  after_end 273 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a273u7)

theorem s33a273u0 : After 33 273 0 32 :=
  after_step 273 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a273u0) s33a273u7

theorem row33a273n1 : Block 33 273 1 :=
  after_row 273 32 (by decide) s33a273u0

theorem s33a274u7 : After 33 274 7 25 :=
  after_end 274 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a274u7)

theorem s33a274u0 : After 33 274 0 32 :=
  after_step 274 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a274u0) s33a274u7

theorem row33a274n1 : Block 33 274 1 :=
  after_row 274 32 (by decide) s33a274u0

theorem row33a273n2 : Block 33 273 2 :=
  @merge 33 273 1 1 row33a273n1 row33a274n1

theorem row33a272n3 : Block 33 272 3 :=
  @merge 33 272 1 2 row33a272n1 row33a273n2

theorem s33a275u7 : After 33 275 7 25 :=
  after_end 275 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a275u7)

theorem s33a275u0 : After 33 275 0 32 :=
  after_step 275 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a275u0) s33a275u7

theorem row33a275n1 : Block 33 275 1 :=
  after_row 275 32 (by decide) s33a275u0

theorem s33a276u7 : After 33 276 7 25 :=
  after_end 276 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a276u7)

theorem s33a276u0 : After 33 276 0 32 :=
  after_step 276 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a276u0) s33a276u7

theorem row33a276n1 : Block 33 276 1 :=
  after_row 276 32 (by decide) s33a276u0

theorem s33a277u7 : After 33 277 7 25 :=
  after_end 277 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a277u7)

theorem s33a277u0 : After 33 277 0 32 :=
  after_step 277 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a277u0) s33a277u7

theorem row33a277n1 : Block 33 277 1 :=
  after_row 277 32 (by decide) s33a277u0

theorem row33a276n2 : Block 33 276 2 :=
  @merge 33 276 1 1 row33a276n1 row33a277n1

theorem row33a275n3 : Block 33 275 3 :=
  @merge 33 275 1 2 row33a275n1 row33a276n2

theorem row33a272n6 : Block 33 272 6 :=
  @merge 33 272 3 3 row33a272n3 row33a275n3

theorem s33a278u7 : After 33 278 7 25 :=
  after_end 278 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a278u7)

theorem s33a278u0 : After 33 278 0 32 :=
  after_step 278 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a278u0) s33a278u7

theorem row33a278n1 : Block 33 278 1 :=
  after_row 278 32 (by decide) s33a278u0

theorem s33a279u7 : After 33 279 7 25 :=
  after_end 279 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a279u7)

theorem s33a279u0 : After 33 279 0 32 :=
  after_step 279 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a279u0) s33a279u7

theorem row33a279n1 : Block 33 279 1 :=
  after_row 279 32 (by decide) s33a279u0

theorem s33a280u7 : After 33 280 7 25 :=
  after_end 280 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a280u7)

theorem s33a280u0 : After 33 280 0 32 :=
  after_step 280 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a280u0) s33a280u7

theorem row33a280n1 : Block 33 280 1 :=
  after_row 280 32 (by decide) s33a280u0

theorem row33a279n2 : Block 33 279 2 :=
  @merge 33 279 1 1 row33a279n1 row33a280n1

theorem row33a278n3 : Block 33 278 3 :=
  @merge 33 278 1 2 row33a278n1 row33a279n2

theorem s33a281u7 : After 33 281 7 25 :=
  after_end 281 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a281u7)

theorem s33a281u0 : After 33 281 0 32 :=
  after_step 281 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a281u0) s33a281u7

theorem row33a281n1 : Block 33 281 1 :=
  after_row 281 32 (by decide) s33a281u0

theorem s33a282u7 : After 33 282 7 25 :=
  after_end 282 7 25 (by decide) (by decide) (Light.liftFew Light.cs33a282u7)

theorem s33a282u0 : After 33 282 0 32 :=
  after_step 282 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a282u0) s33a282u7

theorem row33a282n1 : Block 33 282 1 :=
  after_row 282 32 (by decide) s33a282u0

theorem s33a283u16 : After 33 283 16 16 :=
  after_end 283 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a283u16)

theorem s33a283u7 : After 33 283 7 25 :=
  after_step 283 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a283u7) s33a283u16

theorem s33a283u0 : After 33 283 0 32 :=
  after_step 283 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a283u0) s33a283u7

theorem row33a283n1 : Block 33 283 1 :=
  after_row 283 32 (by decide) s33a283u0

theorem row33a282n2 : Block 33 282 2 :=
  @merge 33 282 1 1 row33a282n1 row33a283n1

theorem row33a281n3 : Block 33 281 3 :=
  @merge 33 281 1 2 row33a281n1 row33a282n2

theorem row33a278n6 : Block 33 278 6 :=
  @merge 33 278 3 3 row33a278n3 row33a281n3

theorem row33a272n12 : Block 33 272 12 :=
  @merge 33 272 6 6 row33a272n6 row33a278n6

theorem row33a260n24 : Block 33 260 24 :=
  @merge 33 260 12 12 row33a260n12 row33a272n12

theorem s33a284u16 : After 33 284 16 16 :=
  after_end 284 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a284u16)

theorem s33a284u7 : After 33 284 7 25 :=
  after_step 284 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a284u7) s33a284u16

theorem s33a284u0 : After 33 284 0 32 :=
  after_step 284 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a284u0) s33a284u7

theorem row33a284n1 : Block 33 284 1 :=
  after_row 284 32 (by decide) s33a284u0

theorem s33a285u16 : After 33 285 16 16 :=
  after_end 285 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a285u16)

theorem s33a285u7 : After 33 285 7 25 :=
  after_step 285 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a285u7) s33a285u16

theorem s33a285u0 : After 33 285 0 32 :=
  after_step 285 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a285u0) s33a285u7

theorem row33a285n1 : Block 33 285 1 :=
  after_row 285 32 (by decide) s33a285u0

theorem s33a286u16 : After 33 286 16 16 :=
  after_end 286 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a286u16)

theorem s33a286u7 : After 33 286 7 25 :=
  after_step 286 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a286u7) s33a286u16

theorem s33a286u0 : After 33 286 0 32 :=
  after_step 286 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a286u0) s33a286u7

theorem row33a286n1 : Block 33 286 1 :=
  after_row 286 32 (by decide) s33a286u0

theorem row33a285n2 : Block 33 285 2 :=
  @merge 33 285 1 1 row33a285n1 row33a286n1

theorem row33a284n3 : Block 33 284 3 :=
  @merge 33 284 1 2 row33a284n1 row33a285n2

theorem s33a287u16 : After 33 287 16 16 :=
  after_end 287 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a287u16)

theorem s33a287u7 : After 33 287 7 25 :=
  after_step 287 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a287u7) s33a287u16

theorem s33a287u0 : After 33 287 0 32 :=
  after_step 287 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a287u0) s33a287u7

theorem row33a287n1 : Block 33 287 1 :=
  after_row 287 32 (by decide) s33a287u0

theorem s33a288u16 : After 33 288 16 16 :=
  after_end 288 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a288u16)

theorem s33a288u7 : After 33 288 7 25 :=
  after_step 288 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a288u7) s33a288u16

theorem s33a288u0 : After 33 288 0 32 :=
  after_step 288 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a288u0) s33a288u7

theorem row33a288n1 : Block 33 288 1 :=
  after_row 288 32 (by decide) s33a288u0

theorem s33a289u16 : After 33 289 16 16 :=
  after_end 289 16 16 (by decide) (by decide) (Light.liftFew Light.cs33a289u16)

theorem s33a289u7 : After 33 289 7 25 :=
  after_step 289 7 16 8 (by decide) (by decide) (Light.liftEarly Light.cs33a289u7) s33a289u16

theorem s33a289u0 : After 33 289 0 32 :=
  after_step 289 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a289u0) s33a289u7

theorem row33a289n1 : Block 33 289 1 :=
  after_row 289 32 (by decide) s33a289u0

theorem row33a288n2 : Block 33 288 2 :=
  @merge 33 288 1 1 row33a288n1 row33a289n1

theorem row33a287n3 : Block 33 287 3 :=
  @merge 33 287 1 2 row33a287n1 row33a288n2

theorem row33a284n6 : Block 33 284 6 :=
  @merge 33 284 3 3 row33a284n3 row33a287n3

theorem s33a290u15 : After 33 290 15 17 :=
  after_end 290 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a290u15)

theorem s33a290u7 : After 33 290 7 25 :=
  after_step 290 7 17 7 (by decide) (by decide) (Light.liftEarly Light.cs33a290u7) s33a290u15

theorem s33a290u0 : After 33 290 0 32 :=
  after_step 290 0 25 6 (by decide) (by decide) (Light.liftEarly Light.cs33a290u0) s33a290u7

theorem row33a290n1 : Block 33 290 1 :=
  after_row 290 32 (by decide) s33a290u0

theorem s33a291u14 : After 33 291 14 18 :=
  after_end 291 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a291u14)

theorem s33a291u6 : After 33 291 6 26 :=
  after_step 291 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a291u6) s33a291u14

theorem s33a291u0 : After 33 291 0 32 :=
  after_step 291 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a291u0) s33a291u6

theorem row33a291n1 : Block 33 291 1 :=
  after_row 291 32 (by decide) s33a291u0

theorem s33a292u14 : After 33 292 14 18 :=
  after_end 292 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a292u14)

theorem s33a292u6 : After 33 292 6 26 :=
  after_step 292 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a292u6) s33a292u14

theorem s33a292u0 : After 33 292 0 32 :=
  after_step 292 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a292u0) s33a292u6

theorem row33a292n1 : Block 33 292 1 :=
  after_row 292 32 (by decide) s33a292u0

theorem row33a291n2 : Block 33 291 2 :=
  @merge 33 291 1 1 row33a291n1 row33a292n1

theorem row33a290n3 : Block 33 290 3 :=
  @merge 33 290 1 2 row33a290n1 row33a291n2

theorem s33a293u14 : After 33 293 14 18 :=
  after_end 293 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a293u14)

theorem s33a293u6 : After 33 293 6 26 :=
  after_step 293 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a293u6) s33a293u14

theorem s33a293u0 : After 33 293 0 32 :=
  after_step 293 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a293u0) s33a293u6

theorem row33a293n1 : Block 33 293 1 :=
  after_row 293 32 (by decide) s33a293u0

theorem s33a294u14 : After 33 294 14 18 :=
  after_end 294 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a294u14)

theorem s33a294u6 : After 33 294 6 26 :=
  after_step 294 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a294u6) s33a294u14

theorem s33a294u0 : After 33 294 0 32 :=
  after_step 294 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a294u0) s33a294u6

theorem row33a294n1 : Block 33 294 1 :=
  after_row 294 32 (by decide) s33a294u0

theorem s33a295u14 : After 33 295 14 18 :=
  after_end 295 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a295u14)

theorem s33a295u6 : After 33 295 6 26 :=
  after_step 295 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a295u6) s33a295u14

theorem s33a295u0 : After 33 295 0 32 :=
  after_step 295 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a295u0) s33a295u6

theorem row33a295n1 : Block 33 295 1 :=
  after_row 295 32 (by decide) s33a295u0

theorem row33a294n2 : Block 33 294 2 :=
  @merge 33 294 1 1 row33a294n1 row33a295n1

theorem row33a293n3 : Block 33 293 3 :=
  @merge 33 293 1 2 row33a293n1 row33a294n2

theorem row33a290n6 : Block 33 290 6 :=
  @merge 33 290 3 3 row33a290n3 row33a293n3

theorem row33a284n12 : Block 33 284 12 :=
  @merge 33 284 6 6 row33a284n6 row33a290n6

theorem s33a296u14 : After 33 296 14 18 :=
  after_end 296 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a296u14)

theorem s33a296u6 : After 33 296 6 26 :=
  after_step 296 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a296u6) s33a296u14

theorem s33a296u0 : After 33 296 0 32 :=
  after_step 296 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a296u0) s33a296u6

theorem row33a296n1 : Block 33 296 1 :=
  after_row 296 32 (by decide) s33a296u0

theorem s33a297u14 : After 33 297 14 18 :=
  after_end 297 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a297u14)

theorem s33a297u6 : After 33 297 6 26 :=
  after_step 297 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a297u6) s33a297u14

theorem s33a297u0 : After 33 297 0 32 :=
  after_step 297 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a297u0) s33a297u6

theorem row33a297n1 : Block 33 297 1 :=
  after_row 297 32 (by decide) s33a297u0

theorem s33a298u14 : After 33 298 14 18 :=
  after_end 298 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a298u14)

theorem s33a298u6 : After 33 298 6 26 :=
  after_step 298 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a298u6) s33a298u14

theorem s33a298u0 : After 33 298 0 32 :=
  after_step 298 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a298u0) s33a298u6

theorem row33a298n1 : Block 33 298 1 :=
  after_row 298 32 (by decide) s33a298u0

theorem row33a297n2 : Block 33 297 2 :=
  @merge 33 297 1 1 row33a297n1 row33a298n1

theorem row33a296n3 : Block 33 296 3 :=
  @merge 33 296 1 2 row33a296n1 row33a297n2

theorem s33a299u14 : After 33 299 14 18 :=
  after_end 299 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a299u14)

theorem s33a299u6 : After 33 299 6 26 :=
  after_step 299 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a299u6) s33a299u14

theorem s33a299u0 : After 33 299 0 32 :=
  after_step 299 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a299u0) s33a299u6

theorem row33a299n1 : Block 33 299 1 :=
  after_row 299 32 (by decide) s33a299u0

theorem s33a300u14 : After 33 300 14 18 :=
  after_end 300 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a300u14)

theorem s33a300u6 : After 33 300 6 26 :=
  after_step 300 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a300u6) s33a300u14

theorem s33a300u0 : After 33 300 0 32 :=
  after_step 300 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a300u0) s33a300u6

theorem row33a300n1 : Block 33 300 1 :=
  after_row 300 32 (by decide) s33a300u0

theorem s33a301u14 : After 33 301 14 18 :=
  after_end 301 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a301u14)

theorem s33a301u6 : After 33 301 6 26 :=
  after_step 301 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a301u6) s33a301u14

theorem s33a301u0 : After 33 301 0 32 :=
  after_step 301 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a301u0) s33a301u6

theorem row33a301n1 : Block 33 301 1 :=
  after_row 301 32 (by decide) s33a301u0

theorem row33a300n2 : Block 33 300 2 :=
  @merge 33 300 1 1 row33a300n1 row33a301n1

theorem row33a299n3 : Block 33 299 3 :=
  @merge 33 299 1 2 row33a299n1 row33a300n2

theorem row33a296n6 : Block 33 296 6 :=
  @merge 33 296 3 3 row33a296n3 row33a299n3

theorem s33a302u14 : After 33 302 14 18 :=
  after_end 302 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a302u14)

theorem s33a302u6 : After 33 302 6 26 :=
  after_step 302 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a302u6) s33a302u14

theorem s33a302u0 : After 33 302 0 32 :=
  after_step 302 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a302u0) s33a302u6

theorem row33a302n1 : Block 33 302 1 :=
  after_row 302 32 (by decide) s33a302u0

theorem s33a303u14 : After 33 303 14 18 :=
  after_end 303 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a303u14)

theorem s33a303u6 : After 33 303 6 26 :=
  after_step 303 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a303u6) s33a303u14

theorem s33a303u0 : After 33 303 0 32 :=
  after_step 303 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a303u0) s33a303u6

theorem row33a303n1 : Block 33 303 1 :=
  after_row 303 32 (by decide) s33a303u0

theorem s33a304u14 : After 33 304 14 18 :=
  after_end 304 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a304u14)

theorem s33a304u6 : After 33 304 6 26 :=
  after_step 304 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a304u6) s33a304u14

theorem s33a304u0 : After 33 304 0 32 :=
  after_step 304 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a304u0) s33a304u6

theorem row33a304n1 : Block 33 304 1 :=
  after_row 304 32 (by decide) s33a304u0

theorem row33a303n2 : Block 33 303 2 :=
  @merge 33 303 1 1 row33a303n1 row33a304n1

theorem row33a302n3 : Block 33 302 3 :=
  @merge 33 302 1 2 row33a302n1 row33a303n2

theorem s33a305u14 : After 33 305 14 18 :=
  after_end 305 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a305u14)

theorem s33a305u6 : After 33 305 6 26 :=
  after_step 305 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a305u6) s33a305u14

theorem s33a305u0 : After 33 305 0 32 :=
  after_step 305 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a305u0) s33a305u6

theorem row33a305n1 : Block 33 305 1 :=
  after_row 305 32 (by decide) s33a305u0

theorem s33a306u14 : After 33 306 14 18 :=
  after_end 306 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a306u14)

theorem s33a306u6 : After 33 306 6 26 :=
  after_step 306 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a306u6) s33a306u14

theorem s33a306u0 : After 33 306 0 32 :=
  after_step 306 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a306u0) s33a306u6

theorem row33a306n1 : Block 33 306 1 :=
  after_row 306 32 (by decide) s33a306u0

theorem s33a307u14 : After 33 307 14 18 :=
  after_end 307 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a307u14)

theorem s33a307u6 : After 33 307 6 26 :=
  after_step 307 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a307u6) s33a307u14

theorem s33a307u0 : After 33 307 0 32 :=
  after_step 307 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a307u0) s33a307u6

theorem row33a307n1 : Block 33 307 1 :=
  after_row 307 32 (by decide) s33a307u0

theorem row33a306n2 : Block 33 306 2 :=
  @merge 33 306 1 1 row33a306n1 row33a307n1

theorem row33a305n3 : Block 33 305 3 :=
  @merge 33 305 1 2 row33a305n1 row33a306n2

theorem row33a302n6 : Block 33 302 6 :=
  @merge 33 302 3 3 row33a302n3 row33a305n3

theorem row33a296n12 : Block 33 296 12 :=
  @merge 33 296 6 6 row33a296n6 row33a302n6

theorem row33a284n24 : Block 33 284 24 :=
  @merge 33 284 12 12 row33a284n12 row33a296n12

theorem s33a308u14 : After 33 308 14 18 :=
  after_end 308 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a308u14)

theorem s33a308u6 : After 33 308 6 26 :=
  after_step 308 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a308u6) s33a308u14

theorem s33a308u0 : After 33 308 0 32 :=
  after_step 308 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a308u0) s33a308u6

theorem row33a308n1 : Block 33 308 1 :=
  after_row 308 32 (by decide) s33a308u0

theorem s33a309u14 : After 33 309 14 18 :=
  after_end 309 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a309u14)

theorem s33a309u6 : After 33 309 6 26 :=
  after_step 309 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a309u6) s33a309u14

theorem s33a309u0 : After 33 309 0 32 :=
  after_step 309 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a309u0) s33a309u6

theorem row33a309n1 : Block 33 309 1 :=
  after_row 309 32 (by decide) s33a309u0

theorem s33a310u14 : After 33 310 14 18 :=
  after_end 310 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a310u14)

theorem s33a310u6 : After 33 310 6 26 :=
  after_step 310 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a310u6) s33a310u14

theorem s33a310u0 : After 33 310 0 32 :=
  after_step 310 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a310u0) s33a310u6

theorem row33a310n1 : Block 33 310 1 :=
  after_row 310 32 (by decide) s33a310u0

theorem row33a309n2 : Block 33 309 2 :=
  @merge 33 309 1 1 row33a309n1 row33a310n1

theorem row33a308n3 : Block 33 308 3 :=
  @merge 33 308 1 2 row33a308n1 row33a309n2

theorem s33a311u14 : After 33 311 14 18 :=
  after_end 311 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a311u14)

theorem s33a311u6 : After 33 311 6 26 :=
  after_step 311 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a311u6) s33a311u14

theorem s33a311u0 : After 33 311 0 32 :=
  after_step 311 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a311u0) s33a311u6

theorem row33a311n1 : Block 33 311 1 :=
  after_row 311 32 (by decide) s33a311u0

theorem s33a312u14 : After 33 312 14 18 :=
  after_end 312 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a312u14)

theorem s33a312u6 : After 33 312 6 26 :=
  after_step 312 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a312u6) s33a312u14

theorem s33a312u0 : After 33 312 0 32 :=
  after_step 312 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a312u0) s33a312u6

theorem row33a312n1 : Block 33 312 1 :=
  after_row 312 32 (by decide) s33a312u0

theorem s33a313u14 : After 33 313 14 18 :=
  after_end 313 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a313u14)

theorem s33a313u6 : After 33 313 6 26 :=
  after_step 313 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a313u6) s33a313u14

theorem s33a313u0 : After 33 313 0 32 :=
  after_step 313 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a313u0) s33a313u6

theorem row33a313n1 : Block 33 313 1 :=
  after_row 313 32 (by decide) s33a313u0

theorem row33a312n2 : Block 33 312 2 :=
  @merge 33 312 1 1 row33a312n1 row33a313n1

theorem row33a311n3 : Block 33 311 3 :=
  @merge 33 311 1 2 row33a311n1 row33a312n2

theorem row33a308n6 : Block 33 308 6 :=
  @merge 33 308 3 3 row33a308n3 row33a311n3

theorem s33a314u14 : After 33 314 14 18 :=
  after_end 314 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a314u14)

theorem s33a314u6 : After 33 314 6 26 :=
  after_step 314 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a314u6) s33a314u14

theorem s33a314u0 : After 33 314 0 32 :=
  after_step 314 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a314u0) s33a314u6

theorem row33a314n1 : Block 33 314 1 :=
  after_row 314 32 (by decide) s33a314u0

theorem s33a315u14 : After 33 315 14 18 :=
  after_end 315 14 18 (by decide) (by decide) (Light.liftFew Light.cs33a315u14)

theorem s33a315u6 : After 33 315 6 26 :=
  after_step 315 6 18 7 (by decide) (by decide) (Light.liftEarly Light.cs33a315u6) s33a315u14

theorem s33a315u0 : After 33 315 0 32 :=
  after_step 315 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a315u0) s33a315u6

theorem row33a315n1 : Block 33 315 1 :=
  after_row 315 32 (by decide) s33a315u0

theorem s33a316u13 : After 33 316 13 19 :=
  after_end 316 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a316u13)

theorem s33a316u6 : After 33 316 6 26 :=
  after_step 316 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a316u6) s33a316u13

theorem s33a316u0 : After 33 316 0 32 :=
  after_step 316 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a316u0) s33a316u6

theorem row33a316n1 : Block 33 316 1 :=
  after_row 316 32 (by decide) s33a316u0

theorem row33a315n2 : Block 33 315 2 :=
  @merge 33 315 1 1 row33a315n1 row33a316n1

theorem row33a314n3 : Block 33 314 3 :=
  @merge 33 314 1 2 row33a314n1 row33a315n2

theorem s33a317u13 : After 33 317 13 19 :=
  after_end 317 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a317u13)

theorem s33a317u6 : After 33 317 6 26 :=
  after_step 317 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a317u6) s33a317u13

theorem s33a317u0 : After 33 317 0 32 :=
  after_step 317 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a317u0) s33a317u6

theorem row33a317n1 : Block 33 317 1 :=
  after_row 317 32 (by decide) s33a317u0

theorem s33a318u13 : After 33 318 13 19 :=
  after_end 318 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a318u13)

theorem s33a318u6 : After 33 318 6 26 :=
  after_step 318 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a318u6) s33a318u13

theorem s33a318u0 : After 33 318 0 32 :=
  after_step 318 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a318u0) s33a318u6

theorem row33a318n1 : Block 33 318 1 :=
  after_row 318 32 (by decide) s33a318u0

theorem s33a319u13 : After 33 319 13 19 :=
  after_end 319 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a319u13)

theorem s33a319u6 : After 33 319 6 26 :=
  after_step 319 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a319u6) s33a319u13

theorem s33a319u0 : After 33 319 0 32 :=
  after_step 319 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a319u0) s33a319u6

theorem row33a319n1 : Block 33 319 1 :=
  after_row 319 32 (by decide) s33a319u0

theorem row33a318n2 : Block 33 318 2 :=
  @merge 33 318 1 1 row33a318n1 row33a319n1

theorem row33a317n3 : Block 33 317 3 :=
  @merge 33 317 1 2 row33a317n1 row33a318n2

theorem row33a314n6 : Block 33 314 6 :=
  @merge 33 314 3 3 row33a314n3 row33a317n3

theorem row33a308n12 : Block 33 308 12 :=
  @merge 33 308 6 6 row33a308n6 row33a314n6

theorem s33a320u13 : After 33 320 13 19 :=
  after_end 320 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a320u13)

theorem s33a320u6 : After 33 320 6 26 :=
  after_step 320 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a320u6) s33a320u13

theorem s33a320u0 : After 33 320 0 32 :=
  after_step 320 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a320u0) s33a320u6

theorem row33a320n1 : Block 33 320 1 :=
  after_row 320 32 (by decide) s33a320u0

theorem s33a321u13 : After 33 321 13 19 :=
  after_end 321 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a321u13)

theorem s33a321u6 : After 33 321 6 26 :=
  after_step 321 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a321u6) s33a321u13

theorem s33a321u0 : After 33 321 0 32 :=
  after_step 321 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a321u0) s33a321u6

theorem row33a321n1 : Block 33 321 1 :=
  after_row 321 32 (by decide) s33a321u0

theorem s33a322u13 : After 33 322 13 19 :=
  after_end 322 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a322u13)

theorem s33a322u6 : After 33 322 6 26 :=
  after_step 322 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a322u6) s33a322u13

theorem s33a322u0 : After 33 322 0 32 :=
  after_step 322 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a322u0) s33a322u6

theorem row33a322n1 : Block 33 322 1 :=
  after_row 322 32 (by decide) s33a322u0

theorem row33a321n2 : Block 33 321 2 :=
  @merge 33 321 1 1 row33a321n1 row33a322n1

theorem row33a320n3 : Block 33 320 3 :=
  @merge 33 320 1 2 row33a320n1 row33a321n2

theorem s33a323u13 : After 33 323 13 19 :=
  after_end 323 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a323u13)

theorem s33a323u6 : After 33 323 6 26 :=
  after_step 323 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a323u6) s33a323u13

theorem s33a323u0 : After 33 323 0 32 :=
  after_step 323 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a323u0) s33a323u6

theorem row33a323n1 : Block 33 323 1 :=
  after_row 323 32 (by decide) s33a323u0

theorem s33a324u13 : After 33 324 13 19 :=
  after_end 324 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a324u13)

theorem s33a324u6 : After 33 324 6 26 :=
  after_step 324 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a324u6) s33a324u13

theorem s33a324u0 : After 33 324 0 32 :=
  after_step 324 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a324u0) s33a324u6

theorem row33a324n1 : Block 33 324 1 :=
  after_row 324 32 (by decide) s33a324u0

theorem s33a325u13 : After 33 325 13 19 :=
  after_end 325 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a325u13)

theorem s33a325u6 : After 33 325 6 26 :=
  after_step 325 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a325u6) s33a325u13

theorem s33a325u0 : After 33 325 0 32 :=
  after_step 325 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a325u0) s33a325u6

theorem row33a325n1 : Block 33 325 1 :=
  after_row 325 32 (by decide) s33a325u0

theorem row33a324n2 : Block 33 324 2 :=
  @merge 33 324 1 1 row33a324n1 row33a325n1

theorem row33a323n3 : Block 33 323 3 :=
  @merge 33 323 1 2 row33a323n1 row33a324n2

theorem row33a320n6 : Block 33 320 6 :=
  @merge 33 320 3 3 row33a320n3 row33a323n3

theorem s33a326u13 : After 33 326 13 19 :=
  after_end 326 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a326u13)

theorem s33a326u6 : After 33 326 6 26 :=
  after_step 326 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a326u6) s33a326u13

theorem s33a326u0 : After 33 326 0 32 :=
  after_step 326 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a326u0) s33a326u6

theorem row33a326n1 : Block 33 326 1 :=
  after_row 326 32 (by decide) s33a326u0

theorem s33a327u13 : After 33 327 13 19 :=
  after_end 327 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a327u13)

theorem s33a327u6 : After 33 327 6 26 :=
  after_step 327 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a327u6) s33a327u13

theorem s33a327u0 : After 33 327 0 32 :=
  after_step 327 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a327u0) s33a327u6

theorem row33a327n1 : Block 33 327 1 :=
  after_row 327 32 (by decide) s33a327u0

theorem s33a328u13 : After 33 328 13 19 :=
  after_end 328 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a328u13)

theorem s33a328u6 : After 33 328 6 26 :=
  after_step 328 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a328u6) s33a328u13

theorem s33a328u0 : After 33 328 0 32 :=
  after_step 328 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a328u0) s33a328u6

theorem row33a328n1 : Block 33 328 1 :=
  after_row 328 32 (by decide) s33a328u0

theorem row33a327n2 : Block 33 327 2 :=
  @merge 33 327 1 1 row33a327n1 row33a328n1

theorem row33a326n3 : Block 33 326 3 :=
  @merge 33 326 1 2 row33a326n1 row33a327n2

theorem s33a329u13 : After 33 329 13 19 :=
  after_end 329 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a329u13)

theorem s33a329u6 : After 33 329 6 26 :=
  after_step 329 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a329u6) s33a329u13

theorem s33a329u0 : After 33 329 0 32 :=
  after_step 329 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a329u0) s33a329u6

theorem row33a329n1 : Block 33 329 1 :=
  after_row 329 32 (by decide) s33a329u0

theorem s33a330u13 : After 33 330 13 19 :=
  after_end 330 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a330u13)

theorem s33a330u6 : After 33 330 6 26 :=
  after_step 330 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a330u6) s33a330u13

theorem s33a330u0 : After 33 330 0 32 :=
  after_step 330 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a330u0) s33a330u6

theorem row33a330n1 : Block 33 330 1 :=
  after_row 330 32 (by decide) s33a330u0

theorem s33a331u13 : After 33 331 13 19 :=
  after_end 331 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a331u13)

theorem s33a331u6 : After 33 331 6 26 :=
  after_step 331 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a331u6) s33a331u13

theorem s33a331u0 : After 33 331 0 32 :=
  after_step 331 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a331u0) s33a331u6

theorem row33a331n1 : Block 33 331 1 :=
  after_row 331 32 (by decide) s33a331u0

theorem row33a330n2 : Block 33 330 2 :=
  @merge 33 330 1 1 row33a330n1 row33a331n1

theorem row33a329n3 : Block 33 329 3 :=
  @merge 33 329 1 2 row33a329n1 row33a330n2

theorem row33a326n6 : Block 33 326 6 :=
  @merge 33 326 3 3 row33a326n3 row33a329n3

theorem row33a320n12 : Block 33 320 12 :=
  @merge 33 320 6 6 row33a320n6 row33a326n6

theorem row33a308n24 : Block 33 308 24 :=
  @merge 33 308 12 12 row33a308n12 row33a320n12

theorem s33a332u13 : After 33 332 13 19 :=
  after_end 332 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a332u13)

theorem s33a332u6 : After 33 332 6 26 :=
  after_step 332 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a332u6) s33a332u13

theorem s33a332u0 : After 33 332 0 32 :=
  after_step 332 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a332u0) s33a332u6

theorem row33a332n1 : Block 33 332 1 :=
  after_row 332 32 (by decide) s33a332u0

theorem s33a333u13 : After 33 333 13 19 :=
  after_end 333 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a333u13)

theorem s33a333u6 : After 33 333 6 26 :=
  after_step 333 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a333u6) s33a333u13

theorem s33a333u0 : After 33 333 0 32 :=
  after_step 333 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a333u0) s33a333u6

theorem row33a333n1 : Block 33 333 1 :=
  after_row 333 32 (by decide) s33a333u0

theorem s33a334u13 : After 33 334 13 19 :=
  after_end 334 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a334u13)

theorem s33a334u6 : After 33 334 6 26 :=
  after_step 334 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a334u6) s33a334u13

theorem s33a334u0 : After 33 334 0 32 :=
  after_step 334 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a334u0) s33a334u6

theorem row33a334n1 : Block 33 334 1 :=
  after_row 334 32 (by decide) s33a334u0

theorem row33a333n2 : Block 33 333 2 :=
  @merge 33 333 1 1 row33a333n1 row33a334n1

theorem row33a332n3 : Block 33 332 3 :=
  @merge 33 332 1 2 row33a332n1 row33a333n2

theorem s33a335u13 : After 33 335 13 19 :=
  after_end 335 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a335u13)

theorem s33a335u6 : After 33 335 6 26 :=
  after_step 335 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a335u6) s33a335u13

theorem s33a335u0 : After 33 335 0 32 :=
  after_step 335 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a335u0) s33a335u6

theorem row33a335n1 : Block 33 335 1 :=
  after_row 335 32 (by decide) s33a335u0

theorem s33a336u13 : After 33 336 13 19 :=
  after_end 336 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a336u13)

theorem s33a336u6 : After 33 336 6 26 :=
  after_step 336 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a336u6) s33a336u13

theorem s33a336u0 : After 33 336 0 32 :=
  after_step 336 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a336u0) s33a336u6

theorem row33a336n1 : Block 33 336 1 :=
  after_row 336 32 (by decide) s33a336u0

theorem s33a337u13 : After 33 337 13 19 :=
  after_end 337 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a337u13)

theorem s33a337u6 : After 33 337 6 26 :=
  after_step 337 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a337u6) s33a337u13

theorem s33a337u0 : After 33 337 0 32 :=
  after_step 337 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a337u0) s33a337u6

theorem row33a337n1 : Block 33 337 1 :=
  after_row 337 32 (by decide) s33a337u0

theorem row33a336n2 : Block 33 336 2 :=
  @merge 33 336 1 1 row33a336n1 row33a337n1

theorem row33a335n3 : Block 33 335 3 :=
  @merge 33 335 1 2 row33a335n1 row33a336n2

theorem row33a332n6 : Block 33 332 6 :=
  @merge 33 332 3 3 row33a332n3 row33a335n3

theorem s33a338u13 : After 33 338 13 19 :=
  after_end 338 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a338u13)

theorem s33a338u6 : After 33 338 6 26 :=
  after_step 338 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a338u6) s33a338u13

theorem s33a338u0 : After 33 338 0 32 :=
  after_step 338 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a338u0) s33a338u6

theorem row33a338n1 : Block 33 338 1 :=
  after_row 338 32 (by decide) s33a338u0

theorem s33a339u13 : After 33 339 13 19 :=
  after_end 339 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a339u13)

theorem s33a339u6 : After 33 339 6 26 :=
  after_step 339 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a339u6) s33a339u13

theorem s33a339u0 : After 33 339 0 32 :=
  after_step 339 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a339u0) s33a339u6

theorem row33a339n1 : Block 33 339 1 :=
  after_row 339 32 (by decide) s33a339u0

theorem s33a340u13 : After 33 340 13 19 :=
  after_end 340 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a340u13)

theorem s33a340u6 : After 33 340 6 26 :=
  after_step 340 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a340u6) s33a340u13

theorem s33a340u0 : After 33 340 0 32 :=
  after_step 340 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a340u0) s33a340u6

theorem row33a340n1 : Block 33 340 1 :=
  after_row 340 32 (by decide) s33a340u0

theorem row33a339n2 : Block 33 339 2 :=
  @merge 33 339 1 1 row33a339n1 row33a340n1

theorem row33a338n3 : Block 33 338 3 :=
  @merge 33 338 1 2 row33a338n1 row33a339n2

theorem s33a341u13 : After 33 341 13 19 :=
  after_end 341 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a341u13)

theorem s33a341u6 : After 33 341 6 26 :=
  after_step 341 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a341u6) s33a341u13

theorem s33a341u0 : After 33 341 0 32 :=
  after_step 341 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a341u0) s33a341u6

theorem row33a341n1 : Block 33 341 1 :=
  after_row 341 32 (by decide) s33a341u0

theorem s33a342u13 : After 33 342 13 19 :=
  after_end 342 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a342u13)

theorem s33a342u6 : After 33 342 6 26 :=
  after_step 342 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a342u6) s33a342u13

theorem s33a342u0 : After 33 342 0 32 :=
  after_step 342 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a342u0) s33a342u6

theorem row33a342n1 : Block 33 342 1 :=
  after_row 342 32 (by decide) s33a342u0

theorem s33a343u13 : After 33 343 13 19 :=
  after_end 343 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a343u13)

theorem s33a343u6 : After 33 343 6 26 :=
  after_step 343 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a343u6) s33a343u13

theorem s33a343u0 : After 33 343 0 32 :=
  after_step 343 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a343u0) s33a343u6

theorem row33a343n1 : Block 33 343 1 :=
  after_row 343 32 (by decide) s33a343u0

theorem row33a342n2 : Block 33 342 2 :=
  @merge 33 342 1 1 row33a342n1 row33a343n1

theorem row33a341n3 : Block 33 341 3 :=
  @merge 33 341 1 2 row33a341n1 row33a342n2

theorem row33a338n6 : Block 33 338 6 :=
  @merge 33 338 3 3 row33a338n3 row33a341n3

theorem row33a332n12 : Block 33 332 12 :=
  @merge 33 332 6 6 row33a332n6 row33a338n6

theorem s33a344u13 : After 33 344 13 19 :=
  after_end 344 13 19 (by decide) (by decide) (Light.liftFew Light.cs33a344u13)

theorem s33a344u6 : After 33 344 6 26 :=
  after_step 344 6 19 6 (by decide) (by decide) (Light.liftEarly Light.cs33a344u6) s33a344u13

theorem s33a344u0 : After 33 344 0 32 :=
  after_step 344 0 26 5 (by decide) (by decide) (Light.liftEarly Light.cs33a344u0) s33a344u6

theorem row33a344n1 : Block 33 344 1 :=
  after_row 344 32 (by decide) s33a344u0

theorem s33a345u12 : After 33 345 12 20 :=
  after_end 345 12 20 (by decide) (by decide) (Light.liftFew Light.cs33a345u12)

theorem s33a345u5 : After 33 345 5 27 :=
  after_step 345 5 20 6 (by decide) (by decide) (Light.liftEarly Light.cs33a345u5) s33a345u12

theorem s33a345u0 : After 33 345 0 32 :=
  after_step 345 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a345u0) s33a345u5

theorem row33a345n1 : Block 33 345 1 :=
  after_row 345 32 (by decide) s33a345u0

theorem s33a346u12 : After 33 346 12 20 :=
  after_end 346 12 20 (by decide) (by decide) (Light.liftFew Light.cs33a346u12)

theorem s33a346u5 : After 33 346 5 27 :=
  after_step 346 5 20 6 (by decide) (by decide) (Light.liftEarly Light.cs33a346u5) s33a346u12

theorem s33a346u0 : After 33 346 0 32 :=
  after_step 346 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a346u0) s33a346u5

theorem row33a346n1 : Block 33 346 1 :=
  after_row 346 32 (by decide) s33a346u0

theorem row33a345n2 : Block 33 345 2 :=
  @merge 33 345 1 1 row33a345n1 row33a346n1

theorem row33a344n3 : Block 33 344 3 :=
  @merge 33 344 1 2 row33a344n1 row33a345n2

theorem s33a347u12 : After 33 347 12 20 :=
  after_end 347 12 20 (by decide) (by decide) (Light.liftFew Light.cs33a347u12)

theorem s33a347u5 : After 33 347 5 27 :=
  after_step 347 5 20 6 (by decide) (by decide) (Light.liftEarly Light.cs33a347u5) s33a347u12

theorem s33a347u0 : After 33 347 0 32 :=
  after_step 347 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a347u0) s33a347u5

theorem row33a347n1 : Block 33 347 1 :=
  after_row 347 32 (by decide) s33a347u0

theorem s33a348u12 : After 33 348 12 20 :=
  after_end 348 12 20 (by decide) (by decide) (Light.liftFew Light.cs33a348u12)

theorem s33a348u5 : After 33 348 5 27 :=
  after_step 348 5 20 6 (by decide) (by decide) (Light.liftEarly Light.cs33a348u5) s33a348u12

theorem s33a348u0 : After 33 348 0 32 :=
  after_step 348 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a348u0) s33a348u5

theorem row33a348n1 : Block 33 348 1 :=
  after_row 348 32 (by decide) s33a348u0

theorem s33a349u12 : After 33 349 12 20 :=
  after_end 349 12 20 (by decide) (by decide) (Light.liftFew Light.cs33a349u12)

theorem s33a349u5 : After 33 349 5 27 :=
  after_step 349 5 20 6 (by decide) (by decide) (Light.liftEarly Light.cs33a349u5) s33a349u12

theorem s33a349u0 : After 33 349 0 32 :=
  after_step 349 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a349u0) s33a349u5

theorem row33a349n1 : Block 33 349 1 :=
  after_row 349 32 (by decide) s33a349u0

theorem row33a348n2 : Block 33 348 2 :=
  @merge 33 348 1 1 row33a348n1 row33a349n1

theorem row33a347n3 : Block 33 347 3 :=
  @merge 33 347 1 2 row33a347n1 row33a348n2

theorem row33a344n6 : Block 33 344 6 :=
  @merge 33 344 3 3 row33a344n3 row33a347n3

theorem s33a350u12 : After 33 350 12 20 :=
  after_end 350 12 20 (by decide) (by decide) (Light.liftFew Light.cs33a350u12)

theorem s33a350u5 : After 33 350 5 27 :=
  after_step 350 5 20 6 (by decide) (by decide) (Light.liftEarly Light.cs33a350u5) s33a350u12

theorem s33a350u0 : After 33 350 0 32 :=
  after_step 350 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a350u0) s33a350u5

theorem row33a350n1 : Block 33 350 1 :=
  after_row 350 32 (by decide) s33a350u0

theorem s33a351u11 : After 33 351 11 21 :=
  after_end 351 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a351u11)

theorem s33a351u5 : After 33 351 5 27 :=
  after_step 351 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a351u5) s33a351u11

theorem s33a351u0 : After 33 351 0 32 :=
  after_step 351 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a351u0) s33a351u5

theorem row33a351n1 : Block 33 351 1 :=
  after_row 351 32 (by decide) s33a351u0

theorem s33a352u11 : After 33 352 11 21 :=
  after_end 352 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a352u11)

theorem s33a352u5 : After 33 352 5 27 :=
  after_step 352 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a352u5) s33a352u11

theorem s33a352u0 : After 33 352 0 32 :=
  after_step 352 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a352u0) s33a352u5

theorem row33a352n1 : Block 33 352 1 :=
  after_row 352 32 (by decide) s33a352u0

theorem row33a351n2 : Block 33 351 2 :=
  @merge 33 351 1 1 row33a351n1 row33a352n1

theorem row33a350n3 : Block 33 350 3 :=
  @merge 33 350 1 2 row33a350n1 row33a351n2

theorem s33a353u11 : After 33 353 11 21 :=
  after_end 353 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a353u11)

theorem s33a353u5 : After 33 353 5 27 :=
  after_step 353 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a353u5) s33a353u11

theorem s33a353u0 : After 33 353 0 32 :=
  after_step 353 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a353u0) s33a353u5

theorem row33a353n1 : Block 33 353 1 :=
  after_row 353 32 (by decide) s33a353u0

theorem s33a354u11 : After 33 354 11 21 :=
  after_end 354 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a354u11)

theorem s33a354u5 : After 33 354 5 27 :=
  after_step 354 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a354u5) s33a354u11

theorem s33a354u0 : After 33 354 0 32 :=
  after_step 354 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a354u0) s33a354u5

theorem row33a354n1 : Block 33 354 1 :=
  after_row 354 32 (by decide) s33a354u0

theorem s33a355u11 : After 33 355 11 21 :=
  after_end 355 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a355u11)

theorem s33a355u5 : After 33 355 5 27 :=
  after_step 355 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a355u5) s33a355u11

theorem s33a355u0 : After 33 355 0 32 :=
  after_step 355 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a355u0) s33a355u5

theorem row33a355n1 : Block 33 355 1 :=
  after_row 355 32 (by decide) s33a355u0

theorem row33a354n2 : Block 33 354 2 :=
  @merge 33 354 1 1 row33a354n1 row33a355n1

theorem row33a353n3 : Block 33 353 3 :=
  @merge 33 353 1 2 row33a353n1 row33a354n2

theorem row33a350n6 : Block 33 350 6 :=
  @merge 33 350 3 3 row33a350n3 row33a353n3

theorem row33a344n12 : Block 33 344 12 :=
  @merge 33 344 6 6 row33a344n6 row33a350n6

theorem row33a332n24 : Block 33 332 24 :=
  @merge 33 332 12 12 row33a332n12 row33a344n12

theorem s33a356u11 : After 33 356 11 21 :=
  after_end 356 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a356u11)

theorem s33a356u5 : After 33 356 5 27 :=
  after_step 356 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a356u5) s33a356u11

theorem s33a356u0 : After 33 356 0 32 :=
  after_step 356 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a356u0) s33a356u5

theorem row33a356n1 : Block 33 356 1 :=
  after_row 356 32 (by decide) s33a356u0

theorem s33a357u11 : After 33 357 11 21 :=
  after_end 357 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a357u11)

theorem s33a357u5 : After 33 357 5 27 :=
  after_step 357 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a357u5) s33a357u11

theorem s33a357u0 : After 33 357 0 32 :=
  after_step 357 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a357u0) s33a357u5

theorem row33a357n1 : Block 33 357 1 :=
  after_row 357 32 (by decide) s33a357u0

theorem s33a358u11 : After 33 358 11 21 :=
  after_end 358 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a358u11)

theorem s33a358u5 : After 33 358 5 27 :=
  after_step 358 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a358u5) s33a358u11

theorem s33a358u0 : After 33 358 0 32 :=
  after_step 358 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a358u0) s33a358u5

theorem row33a358n1 : Block 33 358 1 :=
  after_row 358 32 (by decide) s33a358u0

theorem row33a357n2 : Block 33 357 2 :=
  @merge 33 357 1 1 row33a357n1 row33a358n1

theorem row33a356n3 : Block 33 356 3 :=
  @merge 33 356 1 2 row33a356n1 row33a357n2

theorem s33a359u11 : After 33 359 11 21 :=
  after_end 359 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a359u11)

theorem s33a359u5 : After 33 359 5 27 :=
  after_step 359 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a359u5) s33a359u11

theorem s33a359u0 : After 33 359 0 32 :=
  after_step 359 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a359u0) s33a359u5

theorem row33a359n1 : Block 33 359 1 :=
  after_row 359 32 (by decide) s33a359u0

theorem s33a360u11 : After 33 360 11 21 :=
  after_end 360 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a360u11)

theorem s33a360u5 : After 33 360 5 27 :=
  after_step 360 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a360u5) s33a360u11

theorem s33a360u0 : After 33 360 0 32 :=
  after_step 360 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a360u0) s33a360u5

theorem row33a360n1 : Block 33 360 1 :=
  after_row 360 32 (by decide) s33a360u0

theorem s33a361u11 : After 33 361 11 21 :=
  after_end 361 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a361u11)

theorem s33a361u5 : After 33 361 5 27 :=
  after_step 361 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a361u5) s33a361u11

theorem s33a361u0 : After 33 361 0 32 :=
  after_step 361 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a361u0) s33a361u5

theorem row33a361n1 : Block 33 361 1 :=
  after_row 361 32 (by decide) s33a361u0

theorem row33a360n2 : Block 33 360 2 :=
  @merge 33 360 1 1 row33a360n1 row33a361n1

theorem row33a359n3 : Block 33 359 3 :=
  @merge 33 359 1 2 row33a359n1 row33a360n2

theorem row33a356n6 : Block 33 356 6 :=
  @merge 33 356 3 3 row33a356n3 row33a359n3

theorem s33a362u11 : After 33 362 11 21 :=
  after_end 362 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a362u11)

theorem s33a362u5 : After 33 362 5 27 :=
  after_step 362 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a362u5) s33a362u11

theorem s33a362u0 : After 33 362 0 32 :=
  after_step 362 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a362u0) s33a362u5

theorem row33a362n1 : Block 33 362 1 :=
  after_row 362 32 (by decide) s33a362u0

theorem s33a363u11 : After 33 363 11 21 :=
  after_end 363 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a363u11)

theorem s33a363u5 : After 33 363 5 27 :=
  after_step 363 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a363u5) s33a363u11

theorem s33a363u0 : After 33 363 0 32 :=
  after_step 363 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a363u0) s33a363u5

theorem row33a363n1 : Block 33 363 1 :=
  after_row 363 32 (by decide) s33a363u0

theorem s33a364u11 : After 33 364 11 21 :=
  after_end 364 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a364u11)

theorem s33a364u5 : After 33 364 5 27 :=
  after_step 364 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a364u5) s33a364u11

theorem s33a364u0 : After 33 364 0 32 :=
  after_step 364 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a364u0) s33a364u5

theorem row33a364n1 : Block 33 364 1 :=
  after_row 364 32 (by decide) s33a364u0

theorem row33a363n2 : Block 33 363 2 :=
  @merge 33 363 1 1 row33a363n1 row33a364n1

theorem row33a362n3 : Block 33 362 3 :=
  @merge 33 362 1 2 row33a362n1 row33a363n2

theorem s33a365u11 : After 33 365 11 21 :=
  after_end 365 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a365u11)

theorem s33a365u5 : After 33 365 5 27 :=
  after_step 365 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a365u5) s33a365u11

theorem s33a365u0 : After 33 365 0 32 :=
  after_step 365 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a365u0) s33a365u5

theorem row33a365n1 : Block 33 365 1 :=
  after_row 365 32 (by decide) s33a365u0

theorem s33a366u11 : After 33 366 11 21 :=
  after_end 366 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a366u11)

theorem s33a366u5 : After 33 366 5 27 :=
  after_step 366 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a366u5) s33a366u11

theorem s33a366u0 : After 33 366 0 32 :=
  after_step 366 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a366u0) s33a366u5

theorem row33a366n1 : Block 33 366 1 :=
  after_row 366 32 (by decide) s33a366u0

theorem s33a367u11 : After 33 367 11 21 :=
  after_end 367 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a367u11)

theorem s33a367u5 : After 33 367 5 27 :=
  after_step 367 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a367u5) s33a367u11

theorem s33a367u0 : After 33 367 0 32 :=
  after_step 367 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a367u0) s33a367u5

theorem row33a367n1 : Block 33 367 1 :=
  after_row 367 32 (by decide) s33a367u0

theorem row33a366n2 : Block 33 366 2 :=
  @merge 33 366 1 1 row33a366n1 row33a367n1

theorem row33a365n3 : Block 33 365 3 :=
  @merge 33 365 1 2 row33a365n1 row33a366n2

theorem row33a362n6 : Block 33 362 6 :=
  @merge 33 362 3 3 row33a362n3 row33a365n3

theorem row33a356n12 : Block 33 356 12 :=
  @merge 33 356 6 6 row33a356n6 row33a362n6

theorem s33a368u11 : After 33 368 11 21 :=
  after_end 368 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a368u11)

theorem s33a368u5 : After 33 368 5 27 :=
  after_step 368 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a368u5) s33a368u11

theorem s33a368u0 : After 33 368 0 32 :=
  after_step 368 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a368u0) s33a368u5

theorem row33a368n1 : Block 33 368 1 :=
  after_row 368 32 (by decide) s33a368u0

theorem s33a369u11 : After 33 369 11 21 :=
  after_end 369 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a369u11)

theorem s33a369u5 : After 33 369 5 27 :=
  after_step 369 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a369u5) s33a369u11

theorem s33a369u0 : After 33 369 0 32 :=
  after_step 369 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a369u0) s33a369u5

theorem row33a369n1 : Block 33 369 1 :=
  after_row 369 32 (by decide) s33a369u0

theorem s33a370u11 : After 33 370 11 21 :=
  after_end 370 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a370u11)

theorem s33a370u5 : After 33 370 5 27 :=
  after_step 370 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a370u5) s33a370u11

theorem s33a370u0 : After 33 370 0 32 :=
  after_step 370 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a370u0) s33a370u5

theorem row33a370n1 : Block 33 370 1 :=
  after_row 370 32 (by decide) s33a370u0

theorem row33a369n2 : Block 33 369 2 :=
  @merge 33 369 1 1 row33a369n1 row33a370n1

theorem row33a368n3 : Block 33 368 3 :=
  @merge 33 368 1 2 row33a368n1 row33a369n2

theorem s33a371u11 : After 33 371 11 21 :=
  after_end 371 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a371u11)

theorem s33a371u5 : After 33 371 5 27 :=
  after_step 371 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a371u5) s33a371u11

theorem s33a371u0 : After 33 371 0 32 :=
  after_step 371 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a371u0) s33a371u5

theorem row33a371n1 : Block 33 371 1 :=
  after_row 371 32 (by decide) s33a371u0

theorem s33a372u11 : After 33 372 11 21 :=
  after_end 372 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a372u11)

theorem s33a372u5 : After 33 372 5 27 :=
  after_step 372 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a372u5) s33a372u11

theorem s33a372u0 : After 33 372 0 32 :=
  after_step 372 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a372u0) s33a372u5

theorem row33a372n1 : Block 33 372 1 :=
  after_row 372 32 (by decide) s33a372u0

theorem s33a373u11 : After 33 373 11 21 :=
  after_end 373 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a373u11)

theorem s33a373u5 : After 33 373 5 27 :=
  after_step 373 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a373u5) s33a373u11

theorem s33a373u0 : After 33 373 0 32 :=
  after_step 373 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a373u0) s33a373u5

theorem row33a373n1 : Block 33 373 1 :=
  after_row 373 32 (by decide) s33a373u0

theorem row33a372n2 : Block 33 372 2 :=
  @merge 33 372 1 1 row33a372n1 row33a373n1

theorem row33a371n3 : Block 33 371 3 :=
  @merge 33 371 1 2 row33a371n1 row33a372n2

theorem row33a368n6 : Block 33 368 6 :=
  @merge 33 368 3 3 row33a368n3 row33a371n3

theorem s33a374u11 : After 33 374 11 21 :=
  after_end 374 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a374u11)

theorem s33a374u5 : After 33 374 5 27 :=
  after_step 374 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a374u5) s33a374u11

theorem s33a374u0 : After 33 374 0 32 :=
  after_step 374 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a374u0) s33a374u5

theorem row33a374n1 : Block 33 374 1 :=
  after_row 374 32 (by decide) s33a374u0

theorem s33a375u11 : After 33 375 11 21 :=
  after_end 375 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a375u11)

theorem s33a375u5 : After 33 375 5 27 :=
  after_step 375 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a375u5) s33a375u11

theorem s33a375u0 : After 33 375 0 32 :=
  after_step 375 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a375u0) s33a375u5

theorem row33a375n1 : Block 33 375 1 :=
  after_row 375 32 (by decide) s33a375u0

theorem s33a376u11 : After 33 376 11 21 :=
  after_end 376 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a376u11)

theorem s33a376u5 : After 33 376 5 27 :=
  after_step 376 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a376u5) s33a376u11

theorem s33a376u0 : After 33 376 0 32 :=
  after_step 376 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a376u0) s33a376u5

theorem row33a376n1 : Block 33 376 1 :=
  after_row 376 32 (by decide) s33a376u0

theorem row33a375n2 : Block 33 375 2 :=
  @merge 33 375 1 1 row33a375n1 row33a376n1

theorem row33a374n3 : Block 33 374 3 :=
  @merge 33 374 1 2 row33a374n1 row33a375n2

theorem s33a377u11 : After 33 377 11 21 :=
  after_end 377 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a377u11)

theorem s33a377u5 : After 33 377 5 27 :=
  after_step 377 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a377u5) s33a377u11

theorem s33a377u0 : After 33 377 0 32 :=
  after_step 377 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a377u0) s33a377u5

theorem row33a377n1 : Block 33 377 1 :=
  after_row 377 32 (by decide) s33a377u0

theorem s33a378u11 : After 33 378 11 21 :=
  after_end 378 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a378u11)

theorem s33a378u5 : After 33 378 5 27 :=
  after_step 378 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a378u5) s33a378u11

theorem s33a378u0 : After 33 378 0 32 :=
  after_step 378 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a378u0) s33a378u5

theorem row33a378n1 : Block 33 378 1 :=
  after_row 378 32 (by decide) s33a378u0

theorem s33a379u11 : After 33 379 11 21 :=
  after_end 379 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a379u11)

theorem s33a379u5 : After 33 379 5 27 :=
  after_step 379 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a379u5) s33a379u11

theorem s33a379u0 : After 33 379 0 32 :=
  after_step 379 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a379u0) s33a379u5

theorem row33a379n1 : Block 33 379 1 :=
  after_row 379 32 (by decide) s33a379u0

theorem row33a378n2 : Block 33 378 2 :=
  @merge 33 378 1 1 row33a378n1 row33a379n1

theorem row33a377n3 : Block 33 377 3 :=
  @merge 33 377 1 2 row33a377n1 row33a378n2

theorem row33a374n6 : Block 33 374 6 :=
  @merge 33 374 3 3 row33a374n3 row33a377n3

theorem row33a368n12 : Block 33 368 12 :=
  @merge 33 368 6 6 row33a368n6 row33a374n6

theorem row33a356n24 : Block 33 356 24 :=
  @merge 33 356 12 12 row33a356n12 row33a368n12

theorem s33a380u11 : After 33 380 11 21 :=
  after_end 380 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a380u11)

theorem s33a380u5 : After 33 380 5 27 :=
  after_step 380 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a380u5) s33a380u11

theorem s33a380u0 : After 33 380 0 32 :=
  after_step 380 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a380u0) s33a380u5

theorem row33a380n1 : Block 33 380 1 :=
  after_row 380 32 (by decide) s33a380u0

theorem s33a381u11 : After 33 381 11 21 :=
  after_end 381 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a381u11)

theorem s33a381u5 : After 33 381 5 27 :=
  after_step 381 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a381u5) s33a381u11

theorem s33a381u0 : After 33 381 0 32 :=
  after_step 381 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a381u0) s33a381u5

theorem row33a381n1 : Block 33 381 1 :=
  after_row 381 32 (by decide) s33a381u0

theorem s33a382u11 : After 33 382 11 21 :=
  after_end 382 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a382u11)

theorem s33a382u5 : After 33 382 5 27 :=
  after_step 382 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a382u5) s33a382u11

theorem s33a382u0 : After 33 382 0 32 :=
  after_step 382 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a382u0) s33a382u5

theorem row33a382n1 : Block 33 382 1 :=
  after_row 382 32 (by decide) s33a382u0

theorem row33a381n2 : Block 33 381 2 :=
  @merge 33 381 1 1 row33a381n1 row33a382n1

theorem row33a380n3 : Block 33 380 3 :=
  @merge 33 380 1 2 row33a380n1 row33a381n2

theorem s33a383u11 : After 33 383 11 21 :=
  after_end 383 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a383u11)

theorem s33a383u5 : After 33 383 5 27 :=
  after_step 383 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a383u5) s33a383u11

theorem s33a383u0 : After 33 383 0 32 :=
  after_step 383 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a383u0) s33a383u5

theorem row33a383n1 : Block 33 383 1 :=
  after_row 383 32 (by decide) s33a383u0

theorem s33a384u11 : After 33 384 11 21 :=
  after_end 384 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a384u11)

theorem s33a384u5 : After 33 384 5 27 :=
  after_step 384 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a384u5) s33a384u11

theorem s33a384u0 : After 33 384 0 32 :=
  after_step 384 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a384u0) s33a384u5

theorem row33a384n1 : Block 33 384 1 :=
  after_row 384 32 (by decide) s33a384u0

theorem s33a385u11 : After 33 385 11 21 :=
  after_end 385 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a385u11)

theorem s33a385u5 : After 33 385 5 27 :=
  after_step 385 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a385u5) s33a385u11

theorem s33a385u0 : After 33 385 0 32 :=
  after_step 385 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a385u0) s33a385u5

theorem row33a385n1 : Block 33 385 1 :=
  after_row 385 32 (by decide) s33a385u0

theorem row33a384n2 : Block 33 384 2 :=
  @merge 33 384 1 1 row33a384n1 row33a385n1

theorem row33a383n3 : Block 33 383 3 :=
  @merge 33 383 1 2 row33a383n1 row33a384n2

theorem row33a380n6 : Block 33 380 6 :=
  @merge 33 380 3 3 row33a380n3 row33a383n3

theorem s33a386u11 : After 33 386 11 21 :=
  after_end 386 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a386u11)

theorem s33a386u5 : After 33 386 5 27 :=
  after_step 386 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a386u5) s33a386u11

theorem s33a386u0 : After 33 386 0 32 :=
  after_step 386 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a386u0) s33a386u5

theorem row33a386n1 : Block 33 386 1 :=
  after_row 386 32 (by decide) s33a386u0

theorem s33a387u11 : After 33 387 11 21 :=
  after_end 387 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a387u11)

theorem s33a387u5 : After 33 387 5 27 :=
  after_step 387 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a387u5) s33a387u11

theorem s33a387u0 : After 33 387 0 32 :=
  after_step 387 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a387u0) s33a387u5

theorem row33a387n1 : Block 33 387 1 :=
  after_row 387 32 (by decide) s33a387u0

theorem s33a388u11 : After 33 388 11 21 :=
  after_end 388 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a388u11)

theorem s33a388u5 : After 33 388 5 27 :=
  after_step 388 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a388u5) s33a388u11

theorem s33a388u0 : After 33 388 0 32 :=
  after_step 388 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a388u0) s33a388u5

theorem row33a388n1 : Block 33 388 1 :=
  after_row 388 32 (by decide) s33a388u0

theorem row33a387n2 : Block 33 387 2 :=
  @merge 33 387 1 1 row33a387n1 row33a388n1

theorem row33a386n3 : Block 33 386 3 :=
  @merge 33 386 1 2 row33a386n1 row33a387n2

theorem s33a389u11 : After 33 389 11 21 :=
  after_end 389 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a389u11)

theorem s33a389u5 : After 33 389 5 27 :=
  after_step 389 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a389u5) s33a389u11

theorem s33a389u0 : After 33 389 0 32 :=
  after_step 389 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a389u0) s33a389u5

theorem row33a389n1 : Block 33 389 1 :=
  after_row 389 32 (by decide) s33a389u0

theorem s33a390u11 : After 33 390 11 21 :=
  after_end 390 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a390u11)

theorem s33a390u5 : After 33 390 5 27 :=
  after_step 390 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a390u5) s33a390u11

theorem s33a390u0 : After 33 390 0 32 :=
  after_step 390 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a390u0) s33a390u5

theorem row33a390n1 : Block 33 390 1 :=
  after_row 390 32 (by decide) s33a390u0

theorem s33a391u11 : After 33 391 11 21 :=
  after_end 391 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a391u11)

theorem s33a391u5 : After 33 391 5 27 :=
  after_step 391 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a391u5) s33a391u11

theorem s33a391u0 : After 33 391 0 32 :=
  after_step 391 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a391u0) s33a391u5

theorem row33a391n1 : Block 33 391 1 :=
  after_row 391 32 (by decide) s33a391u0

theorem row33a390n2 : Block 33 390 2 :=
  @merge 33 390 1 1 row33a390n1 row33a391n1

theorem row33a389n3 : Block 33 389 3 :=
  @merge 33 389 1 2 row33a389n1 row33a390n2

theorem row33a386n6 : Block 33 386 6 :=
  @merge 33 386 3 3 row33a386n3 row33a389n3

theorem row33a380n12 : Block 33 380 12 :=
  @merge 33 380 6 6 row33a380n6 row33a386n6

theorem s33a392u11 : After 33 392 11 21 :=
  after_end 392 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a392u11)

theorem s33a392u5 : After 33 392 5 27 :=
  after_step 392 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a392u5) s33a392u11

theorem s33a392u0 : After 33 392 0 32 :=
  after_step 392 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a392u0) s33a392u5

theorem row33a392n1 : Block 33 392 1 :=
  after_row 392 32 (by decide) s33a392u0

theorem s33a393u11 : After 33 393 11 21 :=
  after_end 393 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a393u11)

theorem s33a393u5 : After 33 393 5 27 :=
  after_step 393 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a393u5) s33a393u11

theorem s33a393u0 : After 33 393 0 32 :=
  after_step 393 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a393u0) s33a393u5

theorem row33a393n1 : Block 33 393 1 :=
  after_row 393 32 (by decide) s33a393u0

theorem s33a394u11 : After 33 394 11 21 :=
  after_end 394 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a394u11)

theorem s33a394u5 : After 33 394 5 27 :=
  after_step 394 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a394u5) s33a394u11

theorem s33a394u0 : After 33 394 0 32 :=
  after_step 394 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a394u0) s33a394u5

theorem row33a394n1 : Block 33 394 1 :=
  after_row 394 32 (by decide) s33a394u0

theorem row33a393n2 : Block 33 393 2 :=
  @merge 33 393 1 1 row33a393n1 row33a394n1

theorem row33a392n3 : Block 33 392 3 :=
  @merge 33 392 1 2 row33a392n1 row33a393n2

theorem s33a395u11 : After 33 395 11 21 :=
  after_end 395 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a395u11)

theorem s33a395u5 : After 33 395 5 27 :=
  after_step 395 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a395u5) s33a395u11

theorem s33a395u0 : After 33 395 0 32 :=
  after_step 395 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a395u0) s33a395u5

theorem row33a395n1 : Block 33 395 1 :=
  after_row 395 32 (by decide) s33a395u0

theorem s33a396u11 : After 33 396 11 21 :=
  after_end 396 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a396u11)

theorem s33a396u5 : After 33 396 5 27 :=
  after_step 396 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a396u5) s33a396u11

theorem s33a396u0 : After 33 396 0 32 :=
  after_step 396 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a396u0) s33a396u5

theorem row33a396n1 : Block 33 396 1 :=
  after_row 396 32 (by decide) s33a396u0

theorem s33a397u11 : After 33 397 11 21 :=
  after_end 397 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a397u11)

theorem s33a397u5 : After 33 397 5 27 :=
  after_step 397 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a397u5) s33a397u11

theorem s33a397u0 : After 33 397 0 32 :=
  after_step 397 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a397u0) s33a397u5

theorem row33a397n1 : Block 33 397 1 :=
  after_row 397 32 (by decide) s33a397u0

theorem row33a396n2 : Block 33 396 2 :=
  @merge 33 396 1 1 row33a396n1 row33a397n1

theorem row33a395n3 : Block 33 395 3 :=
  @merge 33 395 1 2 row33a395n1 row33a396n2

theorem row33a392n6 : Block 33 392 6 :=
  @merge 33 392 3 3 row33a392n3 row33a395n3

theorem s33a398u11 : After 33 398 11 21 :=
  after_end 398 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a398u11)

theorem s33a398u5 : After 33 398 5 27 :=
  after_step 398 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a398u5) s33a398u11

theorem s33a398u0 : After 33 398 0 32 :=
  after_step 398 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a398u0) s33a398u5

theorem row33a398n1 : Block 33 398 1 :=
  after_row 398 32 (by decide) s33a398u0

theorem s33a399u11 : After 33 399 11 21 :=
  after_end 399 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a399u11)

theorem s33a399u5 : After 33 399 5 27 :=
  after_step 399 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a399u5) s33a399u11

theorem s33a399u0 : After 33 399 0 32 :=
  after_step 399 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a399u0) s33a399u5

theorem row33a399n1 : Block 33 399 1 :=
  after_row 399 32 (by decide) s33a399u0

theorem s33a400u11 : After 33 400 11 21 :=
  after_end 400 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a400u11)

theorem s33a400u5 : After 33 400 5 27 :=
  after_step 400 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a400u5) s33a400u11

theorem s33a400u0 : After 33 400 0 32 :=
  after_step 400 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a400u0) s33a400u5

theorem row33a400n1 : Block 33 400 1 :=
  after_row 400 32 (by decide) s33a400u0

theorem row33a399n2 : Block 33 399 2 :=
  @merge 33 399 1 1 row33a399n1 row33a400n1

theorem row33a398n3 : Block 33 398 3 :=
  @merge 33 398 1 2 row33a398n1 row33a399n2

theorem s33a401u11 : After 33 401 11 21 :=
  after_end 401 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a401u11)

theorem s33a401u5 : After 33 401 5 27 :=
  after_step 401 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a401u5) s33a401u11

theorem s33a401u0 : After 33 401 0 32 :=
  after_step 401 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a401u0) s33a401u5

theorem row33a401n1 : Block 33 401 1 :=
  after_row 401 32 (by decide) s33a401u0

theorem s33a402u11 : After 33 402 11 21 :=
  after_end 402 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a402u11)

theorem s33a402u5 : After 33 402 5 27 :=
  after_step 402 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a402u5) s33a402u11

theorem s33a402u0 : After 33 402 0 32 :=
  after_step 402 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a402u0) s33a402u5

theorem row33a402n1 : Block 33 402 1 :=
  after_row 402 32 (by decide) s33a402u0

theorem s33a403u11 : After 33 403 11 21 :=
  after_end 403 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a403u11)

theorem s33a403u5 : After 33 403 5 27 :=
  after_step 403 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a403u5) s33a403u11

theorem s33a403u0 : After 33 403 0 32 :=
  after_step 403 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a403u0) s33a403u5

theorem row33a403n1 : Block 33 403 1 :=
  after_row 403 32 (by decide) s33a403u0

theorem row33a402n2 : Block 33 402 2 :=
  @merge 33 402 1 1 row33a402n1 row33a403n1

theorem row33a401n3 : Block 33 401 3 :=
  @merge 33 401 1 2 row33a401n1 row33a402n2

theorem row33a398n6 : Block 33 398 6 :=
  @merge 33 398 3 3 row33a398n3 row33a401n3

theorem row33a392n12 : Block 33 392 12 :=
  @merge 33 392 6 6 row33a392n6 row33a398n6

theorem row33a380n24 : Block 33 380 24 :=
  @merge 33 380 12 12 row33a380n12 row33a392n12

theorem s33a404u11 : After 33 404 11 21 :=
  after_end 404 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a404u11)

theorem s33a404u5 : After 33 404 5 27 :=
  after_step 404 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a404u5) s33a404u11

theorem s33a404u0 : After 33 404 0 32 :=
  after_step 404 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a404u0) s33a404u5

theorem row33a404n1 : Block 33 404 1 :=
  after_row 404 32 (by decide) s33a404u0

theorem s33a405u11 : After 33 405 11 21 :=
  after_end 405 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a405u11)

theorem s33a405u5 : After 33 405 5 27 :=
  after_step 405 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a405u5) s33a405u11

theorem s33a405u0 : After 33 405 0 32 :=
  after_step 405 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a405u0) s33a405u5

theorem row33a405n1 : Block 33 405 1 :=
  after_row 405 32 (by decide) s33a405u0

theorem s33a406u11 : After 33 406 11 21 :=
  after_end 406 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a406u11)

theorem s33a406u5 : After 33 406 5 27 :=
  after_step 406 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a406u5) s33a406u11

theorem s33a406u0 : After 33 406 0 32 :=
  after_step 406 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a406u0) s33a406u5

theorem row33a406n1 : Block 33 406 1 :=
  after_row 406 32 (by decide) s33a406u0

theorem row33a405n2 : Block 33 405 2 :=
  @merge 33 405 1 1 row33a405n1 row33a406n1

theorem row33a404n3 : Block 33 404 3 :=
  @merge 33 404 1 2 row33a404n1 row33a405n2

theorem s33a407u11 : After 33 407 11 21 :=
  after_end 407 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a407u11)

theorem s33a407u5 : After 33 407 5 27 :=
  after_step 407 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a407u5) s33a407u11

theorem s33a407u0 : After 33 407 0 32 :=
  after_step 407 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a407u0) s33a407u5

theorem row33a407n1 : Block 33 407 1 :=
  after_row 407 32 (by decide) s33a407u0

theorem s33a408u11 : After 33 408 11 21 :=
  after_end 408 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a408u11)

theorem s33a408u5 : After 33 408 5 27 :=
  after_step 408 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a408u5) s33a408u11

theorem s33a408u0 : After 33 408 0 32 :=
  after_step 408 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a408u0) s33a408u5

theorem row33a408n1 : Block 33 408 1 :=
  after_row 408 32 (by decide) s33a408u0

theorem s33a409u11 : After 33 409 11 21 :=
  after_end 409 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a409u11)

theorem s33a409u5 : After 33 409 5 27 :=
  after_step 409 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a409u5) s33a409u11

theorem s33a409u0 : After 33 409 0 32 :=
  after_step 409 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a409u0) s33a409u5

theorem row33a409n1 : Block 33 409 1 :=
  after_row 409 32 (by decide) s33a409u0

theorem row33a408n2 : Block 33 408 2 :=
  @merge 33 408 1 1 row33a408n1 row33a409n1

theorem row33a407n3 : Block 33 407 3 :=
  @merge 33 407 1 2 row33a407n1 row33a408n2

theorem row33a404n6 : Block 33 404 6 :=
  @merge 33 404 3 3 row33a404n3 row33a407n3

theorem s33a410u11 : After 33 410 11 21 :=
  after_end 410 11 21 (by decide) (by decide) (Light.liftFew Light.cs33a410u11)

theorem s33a410u5 : After 33 410 5 27 :=
  after_step 410 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a410u5) s33a410u11

theorem s33a410u0 : After 33 410 0 32 :=
  after_step 410 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a410u0) s33a410u5

theorem row33a410n1 : Block 33 410 1 :=
  after_row 410 32 (by decide) s33a410u0

theorem s33a411u18 : After 33 411 18 14 :=
  after_end 411 18 14 (by decide) (by decide) (Light.liftFew Light.cs33a411u18)

theorem s33a411u11 : After 33 411 11 21 :=
  after_step 411 11 14 6 (by decide) (by decide) (Light.liftEarly Light.cs33a411u11) s33a411u18

theorem s33a411u5 : After 33 411 5 27 :=
  after_step 411 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a411u5) s33a411u11

theorem s33a411u0 : After 33 411 0 32 :=
  after_step 411 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a411u0) s33a411u5

theorem row33a411n1 : Block 33 411 1 :=
  after_row 411 32 (by decide) s33a411u0

theorem s33a412u18 : After 33 412 18 14 :=
  after_end 412 18 14 (by decide) (by decide) (Light.liftFew Light.cs33a412u18)

theorem s33a412u11 : After 33 412 11 21 :=
  after_step 412 11 14 6 (by decide) (by decide) (Light.liftEarly Light.cs33a412u11) s33a412u18

theorem s33a412u5 : After 33 412 5 27 :=
  after_step 412 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a412u5) s33a412u11

theorem s33a412u0 : After 33 412 0 32 :=
  after_step 412 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a412u0) s33a412u5

theorem row33a412n1 : Block 33 412 1 :=
  after_row 412 32 (by decide) s33a412u0

theorem row33a411n2 : Block 33 411 2 :=
  @merge 33 411 1 1 row33a411n1 row33a412n1

theorem row33a410n3 : Block 33 410 3 :=
  @merge 33 410 1 2 row33a410n1 row33a411n2

theorem s33a413u18 : After 33 413 18 14 :=
  after_end 413 18 14 (by decide) (by decide) (Light.liftFew Light.cs33a413u18)

theorem s33a413u11 : After 33 413 11 21 :=
  after_step 413 11 14 6 (by decide) (by decide) (Light.liftEarly Light.cs33a413u11) s33a413u18

theorem s33a413u5 : After 33 413 5 27 :=
  after_step 413 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a413u5) s33a413u11

theorem s33a413u0 : After 33 413 0 32 :=
  after_step 413 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a413u0) s33a413u5

theorem row33a413n1 : Block 33 413 1 :=
  after_row 413 32 (by decide) s33a413u0

theorem s33a414u18 : After 33 414 18 14 :=
  after_end 414 18 14 (by decide) (by decide) (Light.liftFew Light.cs33a414u18)

theorem s33a414u11 : After 33 414 11 21 :=
  after_step 414 11 14 6 (by decide) (by decide) (Light.liftEarly Light.cs33a414u11) s33a414u18

theorem s33a414u5 : After 33 414 5 27 :=
  after_step 414 5 21 5 (by decide) (by decide) (Light.liftEarly Light.cs33a414u5) s33a414u11

theorem s33a414u0 : After 33 414 0 32 :=
  after_step 414 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a414u0) s33a414u5

theorem row33a414n1 : Block 33 414 1 :=
  after_row 414 32 (by decide) s33a414u0

theorem s33a415u17 : After 33 415 17 15 :=
  after_end 415 17 15 (by decide) (by decide) (Light.liftFew Light.cs33a415u17)

theorem s33a415u10 : After 33 415 10 22 :=
  after_step 415 10 15 6 (by decide) (by decide) (Light.liftEarly Light.cs33a415u10) s33a415u17

theorem s33a415u5 : After 33 415 5 27 :=
  after_step 415 5 22 4 (by decide) (by decide) (Light.liftEarly Light.cs33a415u5) s33a415u10

theorem s33a415u0 : After 33 415 0 32 :=
  after_step 415 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a415u0) s33a415u5

theorem row33a415n1 : Block 33 415 1 :=
  after_row 415 32 (by decide) s33a415u0

theorem row33a414n2 : Block 33 414 2 :=
  @merge 33 414 1 1 row33a414n1 row33a415n1

theorem row33a413n3 : Block 33 413 3 :=
  @merge 33 413 1 2 row33a413n1 row33a414n2

theorem row33a410n6 : Block 33 410 6 :=
  @merge 33 410 3 3 row33a410n3 row33a413n3

theorem row33a404n12 : Block 33 404 12 :=
  @merge 33 404 6 6 row33a404n6 row33a410n6

theorem s33a416u17 : After 33 416 17 15 :=
  after_end 416 17 15 (by decide) (by decide) (Light.liftFew Light.cs33a416u17)

theorem s33a416u10 : After 33 416 10 22 :=
  after_step 416 10 15 6 (by decide) (by decide) (Light.liftEarly Light.cs33a416u10) s33a416u17

theorem s33a416u5 : After 33 416 5 27 :=
  after_step 416 5 22 4 (by decide) (by decide) (Light.liftEarly Light.cs33a416u5) s33a416u10

theorem s33a416u0 : After 33 416 0 32 :=
  after_step 416 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a416u0) s33a416u5

theorem row33a416n1 : Block 33 416 1 :=
  after_row 416 32 (by decide) s33a416u0

theorem s33a417u17 : After 33 417 17 15 :=
  after_end 417 17 15 (by decide) (by decide) (Light.liftFew Light.cs33a417u17)

theorem s33a417u10 : After 33 417 10 22 :=
  after_step 417 10 15 6 (by decide) (by decide) (Light.liftEarly Light.cs33a417u10) s33a417u17

theorem s33a417u5 : After 33 417 5 27 :=
  after_step 417 5 22 4 (by decide) (by decide) (Light.liftEarly Light.cs33a417u5) s33a417u10

theorem s33a417u0 : After 33 417 0 32 :=
  after_step 417 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a417u0) s33a417u5

theorem row33a417n1 : Block 33 417 1 :=
  after_row 417 32 (by decide) s33a417u0

theorem s33a418u17 : After 33 418 17 15 :=
  after_end 418 17 15 (by decide) (by decide) (Light.liftFew Light.cs33a418u17)

theorem s33a418u10 : After 33 418 10 22 :=
  after_step 418 10 15 6 (by decide) (by decide) (Light.liftEarly Light.cs33a418u10) s33a418u17

theorem s33a418u5 : After 33 418 5 27 :=
  after_step 418 5 22 4 (by decide) (by decide) (Light.liftEarly Light.cs33a418u5) s33a418u10

theorem s33a418u0 : After 33 418 0 32 :=
  after_step 418 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a418u0) s33a418u5

theorem row33a418n1 : Block 33 418 1 :=
  after_row 418 32 (by decide) s33a418u0

theorem row33a417n2 : Block 33 417 2 :=
  @merge 33 417 1 1 row33a417n1 row33a418n1

theorem row33a416n3 : Block 33 416 3 :=
  @merge 33 416 1 2 row33a416n1 row33a417n2

theorem s33a419u17 : After 33 419 17 15 :=
  after_end 419 17 15 (by decide) (by decide) (Light.liftFew Light.cs33a419u17)

theorem s33a419u10 : After 33 419 10 22 :=
  after_step 419 10 15 6 (by decide) (by decide) (Light.liftEarly Light.cs33a419u10) s33a419u17

theorem s33a419u5 : After 33 419 5 27 :=
  after_step 419 5 22 4 (by decide) (by decide) (Light.liftEarly Light.cs33a419u5) s33a419u10

theorem s33a419u0 : After 33 419 0 32 :=
  after_step 419 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a419u0) s33a419u5

theorem row33a419n1 : Block 33 419 1 :=
  after_row 419 32 (by decide) s33a419u0

theorem s33a420u17 : After 33 420 17 15 :=
  after_end 420 17 15 (by decide) (by decide) (Light.liftFew Light.cs33a420u17)

theorem s33a420u10 : After 33 420 10 22 :=
  after_step 420 10 15 6 (by decide) (by decide) (Light.liftEarly Light.cs33a420u10) s33a420u17

theorem s33a420u5 : After 33 420 5 27 :=
  after_step 420 5 22 4 (by decide) (by decide) (Light.liftEarly Light.cs33a420u5) s33a420u10

theorem s33a420u0 : After 33 420 0 32 :=
  after_step 420 0 27 4 (by decide) (by decide) (Light.liftEarly Light.cs33a420u0) s33a420u5

theorem row33a420n1 : Block 33 420 1 :=
  after_row 420 32 (by decide) s33a420u0

theorem s33a421u15 : After 33 421 15 17 :=
  after_end 421 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a421u15)

theorem s33a421u9 : After 33 421 9 23 :=
  after_step 421 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a421u9) s33a421u15

theorem s33a421u4 : After 33 421 4 28 :=
  after_step 421 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a421u4) s33a421u9

theorem s33a421u0 : After 33 421 0 32 :=
  after_step 421 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a421u0) s33a421u4

theorem row33a421n1 : Block 33 421 1 :=
  after_row 421 32 (by decide) s33a421u0

theorem row33a420n2 : Block 33 420 2 :=
  @merge 33 420 1 1 row33a420n1 row33a421n1

theorem row33a419n3 : Block 33 419 3 :=
  @merge 33 419 1 2 row33a419n1 row33a420n2

theorem row33a416n6 : Block 33 416 6 :=
  @merge 33 416 3 3 row33a416n3 row33a419n3

theorem s33a422u15 : After 33 422 15 17 :=
  after_end 422 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a422u15)

theorem s33a422u9 : After 33 422 9 23 :=
  after_step 422 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a422u9) s33a422u15

theorem s33a422u4 : After 33 422 4 28 :=
  after_step 422 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a422u4) s33a422u9

theorem s33a422u0 : After 33 422 0 32 :=
  after_step 422 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a422u0) s33a422u4

theorem row33a422n1 : Block 33 422 1 :=
  after_row 422 32 (by decide) s33a422u0

theorem s33a423u15 : After 33 423 15 17 :=
  after_end 423 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a423u15)

theorem s33a423u9 : After 33 423 9 23 :=
  after_step 423 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a423u9) s33a423u15

theorem s33a423u4 : After 33 423 4 28 :=
  after_step 423 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a423u4) s33a423u9

theorem s33a423u0 : After 33 423 0 32 :=
  after_step 423 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a423u0) s33a423u4

theorem row33a423n1 : Block 33 423 1 :=
  after_row 423 32 (by decide) s33a423u0

theorem s33a424u15 : After 33 424 15 17 :=
  after_end 424 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a424u15)

theorem s33a424u9 : After 33 424 9 23 :=
  after_step 424 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a424u9) s33a424u15

theorem s33a424u4 : After 33 424 4 28 :=
  after_step 424 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a424u4) s33a424u9

theorem s33a424u0 : After 33 424 0 32 :=
  after_step 424 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a424u0) s33a424u4

theorem row33a424n1 : Block 33 424 1 :=
  after_row 424 32 (by decide) s33a424u0

theorem row33a423n2 : Block 33 423 2 :=
  @merge 33 423 1 1 row33a423n1 row33a424n1

theorem row33a422n3 : Block 33 422 3 :=
  @merge 33 422 1 2 row33a422n1 row33a423n2

theorem s33a425u15 : After 33 425 15 17 :=
  after_end 425 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a425u15)

theorem s33a425u9 : After 33 425 9 23 :=
  after_step 425 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a425u9) s33a425u15

theorem s33a425u4 : After 33 425 4 28 :=
  after_step 425 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a425u4) s33a425u9

theorem s33a425u0 : After 33 425 0 32 :=
  after_step 425 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a425u0) s33a425u4

theorem row33a425n1 : Block 33 425 1 :=
  after_row 425 32 (by decide) s33a425u0

theorem s33a426u15 : After 33 426 15 17 :=
  after_end 426 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a426u15)

theorem s33a426u9 : After 33 426 9 23 :=
  after_step 426 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a426u9) s33a426u15

theorem s33a426u4 : After 33 426 4 28 :=
  after_step 426 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a426u4) s33a426u9

theorem s33a426u0 : After 33 426 0 32 :=
  after_step 426 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a426u0) s33a426u4

theorem row33a426n1 : Block 33 426 1 :=
  after_row 426 32 (by decide) s33a426u0

theorem s33a427u15 : After 33 427 15 17 :=
  after_end 427 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a427u15)

theorem s33a427u9 : After 33 427 9 23 :=
  after_step 427 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a427u9) s33a427u15

theorem s33a427u4 : After 33 427 4 28 :=
  after_step 427 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a427u4) s33a427u9

theorem s33a427u0 : After 33 427 0 32 :=
  after_step 427 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a427u0) s33a427u4

theorem row33a427n1 : Block 33 427 1 :=
  after_row 427 32 (by decide) s33a427u0

theorem row33a426n2 : Block 33 426 2 :=
  @merge 33 426 1 1 row33a426n1 row33a427n1

theorem row33a425n3 : Block 33 425 3 :=
  @merge 33 425 1 2 row33a425n1 row33a426n2

theorem row33a422n6 : Block 33 422 6 :=
  @merge 33 422 3 3 row33a422n3 row33a425n3

theorem row33a416n12 : Block 33 416 12 :=
  @merge 33 416 6 6 row33a416n6 row33a422n6

theorem row33a404n24 : Block 33 404 24 :=
  @merge 33 404 12 12 row33a404n12 row33a416n12

theorem s33a428u15 : After 33 428 15 17 :=
  after_end 428 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a428u15)

theorem s33a428u9 : After 33 428 9 23 :=
  after_step 428 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a428u9) s33a428u15

theorem s33a428u4 : After 33 428 4 28 :=
  after_step 428 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a428u4) s33a428u9

theorem s33a428u0 : After 33 428 0 32 :=
  after_step 428 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a428u0) s33a428u4

theorem row33a428n1 : Block 33 428 1 :=
  after_row 428 32 (by decide) s33a428u0

theorem s33a429u15 : After 33 429 15 17 :=
  after_end 429 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a429u15)

theorem s33a429u9 : After 33 429 9 23 :=
  after_step 429 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a429u9) s33a429u15

theorem s33a429u4 : After 33 429 4 28 :=
  after_step 429 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a429u4) s33a429u9

theorem s33a429u0 : After 33 429 0 32 :=
  after_step 429 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a429u0) s33a429u4

theorem row33a429n1 : Block 33 429 1 :=
  after_row 429 32 (by decide) s33a429u0

theorem s33a430u15 : After 33 430 15 17 :=
  after_end 430 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a430u15)

theorem s33a430u9 : After 33 430 9 23 :=
  after_step 430 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a430u9) s33a430u15

theorem s33a430u4 : After 33 430 4 28 :=
  after_step 430 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a430u4) s33a430u9

theorem s33a430u0 : After 33 430 0 32 :=
  after_step 430 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a430u0) s33a430u4

theorem row33a430n1 : Block 33 430 1 :=
  after_row 430 32 (by decide) s33a430u0

theorem row33a429n2 : Block 33 429 2 :=
  @merge 33 429 1 1 row33a429n1 row33a430n1

theorem row33a428n3 : Block 33 428 3 :=
  @merge 33 428 1 2 row33a428n1 row33a429n2

theorem s33a431u15 : After 33 431 15 17 :=
  after_end 431 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a431u15)

theorem s33a431u9 : After 33 431 9 23 :=
  after_step 431 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a431u9) s33a431u15

theorem s33a431u4 : After 33 431 4 28 :=
  after_step 431 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a431u4) s33a431u9

theorem s33a431u0 : After 33 431 0 32 :=
  after_step 431 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a431u0) s33a431u4

theorem row33a431n1 : Block 33 431 1 :=
  after_row 431 32 (by decide) s33a431u0

theorem s33a432u15 : After 33 432 15 17 :=
  after_end 432 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a432u15)

theorem s33a432u9 : After 33 432 9 23 :=
  after_step 432 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a432u9) s33a432u15

theorem s33a432u4 : After 33 432 4 28 :=
  after_step 432 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a432u4) s33a432u9

theorem s33a432u0 : After 33 432 0 32 :=
  after_step 432 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a432u0) s33a432u4

theorem row33a432n1 : Block 33 432 1 :=
  after_row 432 32 (by decide) s33a432u0

theorem s33a433u15 : After 33 433 15 17 :=
  after_end 433 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a433u15)

theorem s33a433u9 : After 33 433 9 23 :=
  after_step 433 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a433u9) s33a433u15

theorem s33a433u4 : After 33 433 4 28 :=
  after_step 433 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a433u4) s33a433u9

theorem s33a433u0 : After 33 433 0 32 :=
  after_step 433 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a433u0) s33a433u4

theorem row33a433n1 : Block 33 433 1 :=
  after_row 433 32 (by decide) s33a433u0

theorem row33a432n2 : Block 33 432 2 :=
  @merge 33 432 1 1 row33a432n1 row33a433n1

theorem row33a431n3 : Block 33 431 3 :=
  @merge 33 431 1 2 row33a431n1 row33a432n2

theorem row33a428n6 : Block 33 428 6 :=
  @merge 33 428 3 3 row33a428n3 row33a431n3

theorem s33a434u15 : After 33 434 15 17 :=
  after_end 434 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a434u15)

theorem s33a434u9 : After 33 434 9 23 :=
  after_step 434 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a434u9) s33a434u15

theorem s33a434u4 : After 33 434 4 28 :=
  after_step 434 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a434u4) s33a434u9

theorem s33a434u0 : After 33 434 0 32 :=
  after_step 434 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a434u0) s33a434u4

theorem row33a434n1 : Block 33 434 1 :=
  after_row 434 32 (by decide) s33a434u0

theorem s33a435u15 : After 33 435 15 17 :=
  after_end 435 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a435u15)

theorem s33a435u9 : After 33 435 9 23 :=
  after_step 435 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a435u9) s33a435u15

theorem s33a435u4 : After 33 435 4 28 :=
  after_step 435 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a435u4) s33a435u9

theorem s33a435u0 : After 33 435 0 32 :=
  after_step 435 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a435u0) s33a435u4

theorem row33a435n1 : Block 33 435 1 :=
  after_row 435 32 (by decide) s33a435u0

theorem s33a436u15 : After 33 436 15 17 :=
  after_end 436 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a436u15)

theorem s33a436u9 : After 33 436 9 23 :=
  after_step 436 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a436u9) s33a436u15

theorem s33a436u4 : After 33 436 4 28 :=
  after_step 436 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a436u4) s33a436u9

theorem s33a436u0 : After 33 436 0 32 :=
  after_step 436 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a436u0) s33a436u4

theorem row33a436n1 : Block 33 436 1 :=
  after_row 436 32 (by decide) s33a436u0

theorem row33a435n2 : Block 33 435 2 :=
  @merge 33 435 1 1 row33a435n1 row33a436n1

theorem row33a434n3 : Block 33 434 3 :=
  @merge 33 434 1 2 row33a434n1 row33a435n2

theorem s33a437u15 : After 33 437 15 17 :=
  after_end 437 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a437u15)

theorem s33a437u9 : After 33 437 9 23 :=
  after_step 437 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a437u9) s33a437u15

theorem s33a437u4 : After 33 437 4 28 :=
  after_step 437 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a437u4) s33a437u9

theorem s33a437u0 : After 33 437 0 32 :=
  after_step 437 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a437u0) s33a437u4

theorem row33a437n1 : Block 33 437 1 :=
  after_row 437 32 (by decide) s33a437u0

theorem s33a438u15 : After 33 438 15 17 :=
  after_end 438 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a438u15)

theorem s33a438u9 : After 33 438 9 23 :=
  after_step 438 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a438u9) s33a438u15

theorem s33a438u4 : After 33 438 4 28 :=
  after_step 438 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a438u4) s33a438u9

theorem s33a438u0 : After 33 438 0 32 :=
  after_step 438 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a438u0) s33a438u4

theorem row33a438n1 : Block 33 438 1 :=
  after_row 438 32 (by decide) s33a438u0

theorem s33a439u15 : After 33 439 15 17 :=
  after_end 439 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a439u15)

theorem s33a439u9 : After 33 439 9 23 :=
  after_step 439 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a439u9) s33a439u15

theorem s33a439u4 : After 33 439 4 28 :=
  after_step 439 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a439u4) s33a439u9

theorem s33a439u0 : After 33 439 0 32 :=
  after_step 439 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a439u0) s33a439u4

theorem row33a439n1 : Block 33 439 1 :=
  after_row 439 32 (by decide) s33a439u0

theorem row33a438n2 : Block 33 438 2 :=
  @merge 33 438 1 1 row33a438n1 row33a439n1

theorem row33a437n3 : Block 33 437 3 :=
  @merge 33 437 1 2 row33a437n1 row33a438n2

theorem row33a434n6 : Block 33 434 6 :=
  @merge 33 434 3 3 row33a434n3 row33a437n3

theorem row33a428n12 : Block 33 428 12 :=
  @merge 33 428 6 6 row33a428n6 row33a434n6

theorem s33a440u15 : After 33 440 15 17 :=
  after_end 440 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a440u15)

theorem s33a440u9 : After 33 440 9 23 :=
  after_step 440 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a440u9) s33a440u15

theorem s33a440u4 : After 33 440 4 28 :=
  after_step 440 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a440u4) s33a440u9

theorem s33a440u0 : After 33 440 0 32 :=
  after_step 440 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a440u0) s33a440u4

theorem row33a440n1 : Block 33 440 1 :=
  after_row 440 32 (by decide) s33a440u0

theorem s33a441u15 : After 33 441 15 17 :=
  after_end 441 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a441u15)

theorem s33a441u9 : After 33 441 9 23 :=
  after_step 441 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a441u9) s33a441u15

theorem s33a441u4 : After 33 441 4 28 :=
  after_step 441 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a441u4) s33a441u9

theorem s33a441u0 : After 33 441 0 32 :=
  after_step 441 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a441u0) s33a441u4

theorem row33a441n1 : Block 33 441 1 :=
  after_row 441 32 (by decide) s33a441u0

theorem s33a442u15 : After 33 442 15 17 :=
  after_end 442 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a442u15)

theorem s33a442u9 : After 33 442 9 23 :=
  after_step 442 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a442u9) s33a442u15

theorem s33a442u4 : After 33 442 4 28 :=
  after_step 442 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a442u4) s33a442u9

theorem s33a442u0 : After 33 442 0 32 :=
  after_step 442 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a442u0) s33a442u4

theorem row33a442n1 : Block 33 442 1 :=
  after_row 442 32 (by decide) s33a442u0

theorem row33a441n2 : Block 33 441 2 :=
  @merge 33 441 1 1 row33a441n1 row33a442n1

theorem row33a440n3 : Block 33 440 3 :=
  @merge 33 440 1 2 row33a440n1 row33a441n2

theorem s33a443u15 : After 33 443 15 17 :=
  after_end 443 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a443u15)

theorem s33a443u9 : After 33 443 9 23 :=
  after_step 443 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a443u9) s33a443u15

theorem s33a443u4 : After 33 443 4 28 :=
  after_step 443 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a443u4) s33a443u9

theorem s33a443u0 : After 33 443 0 32 :=
  after_step 443 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a443u0) s33a443u4

theorem row33a443n1 : Block 33 443 1 :=
  after_row 443 32 (by decide) s33a443u0

theorem s33a444u15 : After 33 444 15 17 :=
  after_end 444 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a444u15)

theorem s33a444u9 : After 33 444 9 23 :=
  after_step 444 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a444u9) s33a444u15

theorem s33a444u4 : After 33 444 4 28 :=
  after_step 444 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a444u4) s33a444u9

theorem s33a444u0 : After 33 444 0 32 :=
  after_step 444 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a444u0) s33a444u4

theorem row33a444n1 : Block 33 444 1 :=
  after_row 444 32 (by decide) s33a444u0

theorem s33a445u15 : After 33 445 15 17 :=
  after_end 445 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a445u15)

theorem s33a445u9 : After 33 445 9 23 :=
  after_step 445 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a445u9) s33a445u15

theorem s33a445u4 : After 33 445 4 28 :=
  after_step 445 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a445u4) s33a445u9

theorem s33a445u0 : After 33 445 0 32 :=
  after_step 445 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a445u0) s33a445u4

theorem row33a445n1 : Block 33 445 1 :=
  after_row 445 32 (by decide) s33a445u0

theorem row33a444n2 : Block 33 444 2 :=
  @merge 33 444 1 1 row33a444n1 row33a445n1

theorem row33a443n3 : Block 33 443 3 :=
  @merge 33 443 1 2 row33a443n1 row33a444n2

theorem row33a440n6 : Block 33 440 6 :=
  @merge 33 440 3 3 row33a440n3 row33a443n3

theorem s33a446u15 : After 33 446 15 17 :=
  after_end 446 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a446u15)

theorem s33a446u9 : After 33 446 9 23 :=
  after_step 446 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a446u9) s33a446u15

theorem s33a446u4 : After 33 446 4 28 :=
  after_step 446 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a446u4) s33a446u9

theorem s33a446u0 : After 33 446 0 32 :=
  after_step 446 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a446u0) s33a446u4

theorem row33a446n1 : Block 33 446 1 :=
  after_row 446 32 (by decide) s33a446u0

theorem s33a447u15 : After 33 447 15 17 :=
  after_end 447 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a447u15)

theorem s33a447u9 : After 33 447 9 23 :=
  after_step 447 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a447u9) s33a447u15

theorem s33a447u4 : After 33 447 4 28 :=
  after_step 447 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a447u4) s33a447u9

theorem s33a447u0 : After 33 447 0 32 :=
  after_step 447 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a447u0) s33a447u4

theorem row33a447n1 : Block 33 447 1 :=
  after_row 447 32 (by decide) s33a447u0

theorem s33a448u15 : After 33 448 15 17 :=
  after_end 448 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a448u15)

theorem s33a448u9 : After 33 448 9 23 :=
  after_step 448 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a448u9) s33a448u15

theorem s33a448u4 : After 33 448 4 28 :=
  after_step 448 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a448u4) s33a448u9

theorem s33a448u0 : After 33 448 0 32 :=
  after_step 448 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a448u0) s33a448u4

theorem row33a448n1 : Block 33 448 1 :=
  after_row 448 32 (by decide) s33a448u0

theorem row33a447n2 : Block 33 447 2 :=
  @merge 33 447 1 1 row33a447n1 row33a448n1

theorem row33a446n3 : Block 33 446 3 :=
  @merge 33 446 1 2 row33a446n1 row33a447n2

theorem s33a449u15 : After 33 449 15 17 :=
  after_end 449 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a449u15)

theorem s33a449u9 : After 33 449 9 23 :=
  after_step 449 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a449u9) s33a449u15

theorem s33a449u4 : After 33 449 4 28 :=
  after_step 449 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a449u4) s33a449u9

theorem s33a449u0 : After 33 449 0 32 :=
  after_step 449 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a449u0) s33a449u4

theorem row33a449n1 : Block 33 449 1 :=
  after_row 449 32 (by decide) s33a449u0

theorem s33a450u15 : After 33 450 15 17 :=
  after_end 450 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a450u15)

theorem s33a450u9 : After 33 450 9 23 :=
  after_step 450 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a450u9) s33a450u15

theorem s33a450u4 : After 33 450 4 28 :=
  after_step 450 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a450u4) s33a450u9

theorem s33a450u0 : After 33 450 0 32 :=
  after_step 450 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a450u0) s33a450u4

theorem row33a450n1 : Block 33 450 1 :=
  after_row 450 32 (by decide) s33a450u0

theorem s33a451u15 : After 33 451 15 17 :=
  after_end 451 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a451u15)

theorem s33a451u9 : After 33 451 9 23 :=
  after_step 451 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a451u9) s33a451u15

theorem s33a451u4 : After 33 451 4 28 :=
  after_step 451 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a451u4) s33a451u9

theorem s33a451u0 : After 33 451 0 32 :=
  after_step 451 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a451u0) s33a451u4

theorem row33a451n1 : Block 33 451 1 :=
  after_row 451 32 (by decide) s33a451u0

theorem row33a450n2 : Block 33 450 2 :=
  @merge 33 450 1 1 row33a450n1 row33a451n1

theorem row33a449n3 : Block 33 449 3 :=
  @merge 33 449 1 2 row33a449n1 row33a450n2

theorem row33a446n6 : Block 33 446 6 :=
  @merge 33 446 3 3 row33a446n3 row33a449n3

theorem row33a440n12 : Block 33 440 12 :=
  @merge 33 440 6 6 row33a440n6 row33a446n6

theorem row33a428n24 : Block 33 428 24 :=
  @merge 33 428 12 12 row33a428n12 row33a440n12

theorem s33a452u15 : After 33 452 15 17 :=
  after_end 452 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a452u15)

theorem s33a452u9 : After 33 452 9 23 :=
  after_step 452 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a452u9) s33a452u15

theorem s33a452u4 : After 33 452 4 28 :=
  after_step 452 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a452u4) s33a452u9

theorem s33a452u0 : After 33 452 0 32 :=
  after_step 452 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a452u0) s33a452u4

theorem row33a452n1 : Block 33 452 1 :=
  after_row 452 32 (by decide) s33a452u0

theorem s33a453u15 : After 33 453 15 17 :=
  after_end 453 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a453u15)

theorem s33a453u9 : After 33 453 9 23 :=
  after_step 453 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a453u9) s33a453u15

theorem s33a453u4 : After 33 453 4 28 :=
  after_step 453 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a453u4) s33a453u9

theorem s33a453u0 : After 33 453 0 32 :=
  after_step 453 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a453u0) s33a453u4

theorem row33a453n1 : Block 33 453 1 :=
  after_row 453 32 (by decide) s33a453u0

theorem row33a452n2 : Block 33 452 2 :=
  @merge 33 452 1 1 row33a452n1 row33a453n1

theorem s33a454u15 : After 33 454 15 17 :=
  after_end 454 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a454u15)

theorem s33a454u9 : After 33 454 9 23 :=
  after_step 454 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a454u9) s33a454u15

theorem s33a454u4 : After 33 454 4 28 :=
  after_step 454 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a454u4) s33a454u9

theorem s33a454u0 : After 33 454 0 32 :=
  after_step 454 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a454u0) s33a454u4

theorem row33a454n1 : Block 33 454 1 :=
  after_row 454 32 (by decide) s33a454u0

theorem s33a455u15 : After 33 455 15 17 :=
  after_end 455 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a455u15)

theorem s33a455u9 : After 33 455 9 23 :=
  after_step 455 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a455u9) s33a455u15

theorem s33a455u4 : After 33 455 4 28 :=
  after_step 455 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a455u4) s33a455u9

theorem s33a455u0 : After 33 455 0 32 :=
  after_step 455 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a455u0) s33a455u4

theorem row33a455n1 : Block 33 455 1 :=
  after_row 455 32 (by decide) s33a455u0

theorem s33a456u15 : After 33 456 15 17 :=
  after_end 456 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a456u15)

theorem s33a456u9 : After 33 456 9 23 :=
  after_step 456 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a456u9) s33a456u15

theorem s33a456u4 : After 33 456 4 28 :=
  after_step 456 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a456u4) s33a456u9

theorem s33a456u0 : After 33 456 0 32 :=
  after_step 456 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a456u0) s33a456u4

theorem row33a456n1 : Block 33 456 1 :=
  after_row 456 32 (by decide) s33a456u0

theorem row33a455n2 : Block 33 455 2 :=
  @merge 33 455 1 1 row33a455n1 row33a456n1

theorem row33a454n3 : Block 33 454 3 :=
  @merge 33 454 1 2 row33a454n1 row33a455n2

theorem row33a452n5 : Block 33 452 5 :=
  @merge 33 452 2 3 row33a452n2 row33a454n3

theorem s33a457u15 : After 33 457 15 17 :=
  after_end 457 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a457u15)

theorem s33a457u9 : After 33 457 9 23 :=
  after_step 457 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a457u9) s33a457u15

theorem s33a457u4 : After 33 457 4 28 :=
  after_step 457 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a457u4) s33a457u9

theorem s33a457u0 : After 33 457 0 32 :=
  after_step 457 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a457u0) s33a457u4

theorem row33a457n1 : Block 33 457 1 :=
  after_row 457 32 (by decide) s33a457u0

theorem s33a458u15 : After 33 458 15 17 :=
  after_end 458 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a458u15)

theorem s33a458u9 : After 33 458 9 23 :=
  after_step 458 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a458u9) s33a458u15

theorem s33a458u4 : After 33 458 4 28 :=
  after_step 458 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a458u4) s33a458u9

theorem s33a458u0 : After 33 458 0 32 :=
  after_step 458 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a458u0) s33a458u4

theorem row33a458n1 : Block 33 458 1 :=
  after_row 458 32 (by decide) s33a458u0

theorem s33a459u15 : After 33 459 15 17 :=
  after_end 459 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a459u15)

theorem s33a459u9 : After 33 459 9 23 :=
  after_step 459 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a459u9) s33a459u15

theorem s33a459u4 : After 33 459 4 28 :=
  after_step 459 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a459u4) s33a459u9

theorem s33a459u0 : After 33 459 0 32 :=
  after_step 459 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a459u0) s33a459u4

theorem row33a459n1 : Block 33 459 1 :=
  after_row 459 32 (by decide) s33a459u0

theorem row33a458n2 : Block 33 458 2 :=
  @merge 33 458 1 1 row33a458n1 row33a459n1

theorem row33a457n3 : Block 33 457 3 :=
  @merge 33 457 1 2 row33a457n1 row33a458n2

theorem s33a460u15 : After 33 460 15 17 :=
  after_end 460 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a460u15)

theorem s33a460u9 : After 33 460 9 23 :=
  after_step 460 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a460u9) s33a460u15

theorem s33a460u4 : After 33 460 4 28 :=
  after_step 460 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a460u4) s33a460u9

theorem s33a460u0 : After 33 460 0 32 :=
  after_step 460 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a460u0) s33a460u4

theorem row33a460n1 : Block 33 460 1 :=
  after_row 460 32 (by decide) s33a460u0

theorem s33a461u15 : After 33 461 15 17 :=
  after_end 461 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a461u15)

theorem s33a461u9 : After 33 461 9 23 :=
  after_step 461 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a461u9) s33a461u15

theorem s33a461u4 : After 33 461 4 28 :=
  after_step 461 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a461u4) s33a461u9

theorem s33a461u0 : After 33 461 0 32 :=
  after_step 461 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a461u0) s33a461u4

theorem row33a461n1 : Block 33 461 1 :=
  after_row 461 32 (by decide) s33a461u0

theorem s33a462u15 : After 33 462 15 17 :=
  after_end 462 15 17 (by decide) (by decide) (Light.liftFew Light.cs33a462u15)

theorem s33a462u9 : After 33 462 9 23 :=
  after_step 462 9 17 5 (by decide) (by decide) (Light.liftEarly Light.cs33a462u9) s33a462u15

theorem s33a462u4 : After 33 462 4 28 :=
  after_step 462 4 23 4 (by decide) (by decide) (Light.liftEarly Light.cs33a462u4) s33a462u9

theorem s33a462u0 : After 33 462 0 32 :=
  after_step 462 0 28 3 (by decide) (by decide) (Light.liftEarly Light.cs33a462u0) s33a462u4

theorem row33a462n1 : Block 33 462 1 :=
  after_row 462 32 (by decide) s33a462u0

theorem row33a461n2 : Block 33 461 2 :=
  @merge 33 461 1 1 row33a461n1 row33a462n1

theorem row33a460n3 : Block 33 460 3 :=
  @merge 33 460 1 2 row33a460n1 row33a461n2

theorem row33a457n6 : Block 33 457 6 :=
  @merge 33 457 3 3 row33a457n3 row33a460n3

theorem row33a452n11 : Block 33 452 11 :=
  @merge 33 452 5 6 row33a452n5 row33a457n6

theorem row33a68n48 : Block 33 68 48 :=
  @merge 33 68 24 24 row33a68n24 row33a92n24

theorem row33a116n48 : Block 33 116 48 :=
  @merge 33 116 24 24 row33a116n24 row33a140n24

theorem row33a68n96 : Block 33 68 96 :=
  @merge 33 68 48 48 row33a68n48 row33a116n48

theorem row33a164n48 : Block 33 164 48 :=
  @merge 33 164 24 24 row33a164n24 row33a188n24

theorem row33a212n48 : Block 33 212 48 :=
  @merge 33 212 24 24 row33a212n24 row33a236n24

theorem row33a164n96 : Block 33 164 96 :=
  @merge 33 164 48 48 row33a164n48 row33a212n48

theorem row33a68n192 : Block 33 68 192 :=
  @merge 33 68 96 96 row33a68n96 row33a164n96

theorem row33a260n48 : Block 33 260 48 :=
  @merge 33 260 24 24 row33a260n24 row33a284n24

theorem row33a308n48 : Block 33 308 48 :=
  @merge 33 308 24 24 row33a308n24 row33a332n24

theorem row33a260n96 : Block 33 260 96 :=
  @merge 33 260 48 48 row33a260n48 row33a308n48

theorem row33a356n48 : Block 33 356 48 :=
  @merge 33 356 24 24 row33a356n24 row33a380n24

theorem row33a428n35 : Block 33 428 35 :=
  @merge 33 428 24 11 row33a428n24 row33a452n11

theorem row33a404n59 : Block 33 404 59 :=
  @merge 33 404 24 35 row33a404n24 row33a428n35

theorem row33a356n107 : Block 33 356 107 :=
  @merge 33 356 48 59 row33a356n48 row33a404n59

theorem row33a260n203 : Block 33 260 203 :=
  @merge 33 260 96 107 row33a260n96 row33a356n107

theorem row33a68n395 : Block 33 68 395 :=
  @merge 33 68 192 203 row33a68n192 row33a260n203

end PathPeriods.SearchBatch
