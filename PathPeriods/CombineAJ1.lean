module

public import PathPeriods.LightProof
public import PathPeriods.DataM35A72N24
public import PathPeriods.DataM35A96N24
public import PathPeriods.DataM35A120N24
public import PathPeriods.DataM35A144N24
public import PathPeriods.DataM35A168N24
public import PathPeriods.DataM35A192N24
public import PathPeriods.DataM35A216N24
public import PathPeriods.DataM35A240N24
public import PathPeriods.DataM35A264N24
public import PathPeriods.DataM35A288N24
public import PathPeriods.DataM35A312N24
public import PathPeriods.DataM35A336N24
public import PathPeriods.DataM35A360N24
public import PathPeriods.DataM35A384N24
public import PathPeriods.DataM35A408N24
public import PathPeriods.DataM35A432N24
public import PathPeriods.DataM35A456N24
public import PathPeriods.DataM35A480N11

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s35a72u0 : After 35 72 0 34 :=
  after_end 72 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a72u0)

theorem row35a72n1 : Block 35 72 1 :=
  after_row 72 34 (by decide) s35a72u0

theorem s35a73u0 : After 35 73 0 34 :=
  after_end 73 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a73u0)

theorem row35a73n1 : Block 35 73 1 :=
  after_row 73 34 (by decide) s35a73u0

theorem s35a74u0 : After 35 74 0 34 :=
  after_end 74 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a74u0)

theorem row35a74n1 : Block 35 74 1 :=
  after_row 74 34 (by decide) s35a74u0

theorem row35a73n2 : Block 35 73 2 :=
  @merge 35 73 1 1 row35a73n1 row35a74n1

theorem row35a72n3 : Block 35 72 3 :=
  @merge 35 72 1 2 row35a72n1 row35a73n2

theorem s35a75u0 : After 35 75 0 34 :=
  after_end 75 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a75u0)

theorem row35a75n1 : Block 35 75 1 :=
  after_row 75 34 (by decide) s35a75u0

theorem s35a76u0 : After 35 76 0 34 :=
  after_end 76 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a76u0)

theorem row35a76n1 : Block 35 76 1 :=
  after_row 76 34 (by decide) s35a76u0

theorem s35a77u0 : After 35 77 0 34 :=
  after_end 77 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a77u0)

theorem row35a77n1 : Block 35 77 1 :=
  after_row 77 34 (by decide) s35a77u0

theorem row35a76n2 : Block 35 76 2 :=
  @merge 35 76 1 1 row35a76n1 row35a77n1

theorem row35a75n3 : Block 35 75 3 :=
  @merge 35 75 1 2 row35a75n1 row35a76n2

theorem row35a72n6 : Block 35 72 6 :=
  @merge 35 72 3 3 row35a72n3 row35a75n3

theorem s35a78u0 : After 35 78 0 34 :=
  after_end 78 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a78u0)

theorem row35a78n1 : Block 35 78 1 :=
  after_row 78 34 (by decide) s35a78u0

theorem s35a79u0 : After 35 79 0 34 :=
  after_end 79 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a79u0)

theorem row35a79n1 : Block 35 79 1 :=
  after_row 79 34 (by decide) s35a79u0

theorem s35a80u0 : After 35 80 0 34 :=
  after_end 80 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a80u0)

theorem row35a80n1 : Block 35 80 1 :=
  after_row 80 34 (by decide) s35a80u0

theorem row35a79n2 : Block 35 79 2 :=
  @merge 35 79 1 1 row35a79n1 row35a80n1

theorem row35a78n3 : Block 35 78 3 :=
  @merge 35 78 1 2 row35a78n1 row35a79n2

theorem s35a81u0 : After 35 81 0 34 :=
  after_end 81 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a81u0)

theorem row35a81n1 : Block 35 81 1 :=
  after_row 81 34 (by decide) s35a81u0

theorem s35a82u0 : After 35 82 0 34 :=
  after_end 82 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a82u0)

theorem row35a82n1 : Block 35 82 1 :=
  after_row 82 34 (by decide) s35a82u0

theorem s35a83u0 : After 35 83 0 34 :=
  after_end 83 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a83u0)

theorem row35a83n1 : Block 35 83 1 :=
  after_row 83 34 (by decide) s35a83u0

theorem row35a82n2 : Block 35 82 2 :=
  @merge 35 82 1 1 row35a82n1 row35a83n1

theorem row35a81n3 : Block 35 81 3 :=
  @merge 35 81 1 2 row35a81n1 row35a82n2

theorem row35a78n6 : Block 35 78 6 :=
  @merge 35 78 3 3 row35a78n3 row35a81n3

theorem row35a72n12 : Block 35 72 12 :=
  @merge 35 72 6 6 row35a72n6 row35a78n6

theorem s35a84u0 : After 35 84 0 34 :=
  after_end 84 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a84u0)

theorem row35a84n1 : Block 35 84 1 :=
  after_row 84 34 (by decide) s35a84u0

theorem s35a85u0 : After 35 85 0 34 :=
  after_end 85 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a85u0)

theorem row35a85n1 : Block 35 85 1 :=
  after_row 85 34 (by decide) s35a85u0

theorem s35a86u0 : After 35 86 0 34 :=
  after_end 86 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a86u0)

theorem row35a86n1 : Block 35 86 1 :=
  after_row 86 34 (by decide) s35a86u0

theorem row35a85n2 : Block 35 85 2 :=
  @merge 35 85 1 1 row35a85n1 row35a86n1

theorem row35a84n3 : Block 35 84 3 :=
  @merge 35 84 1 2 row35a84n1 row35a85n2

theorem s35a87u0 : After 35 87 0 34 :=
  after_end 87 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a87u0)

theorem row35a87n1 : Block 35 87 1 :=
  after_row 87 34 (by decide) s35a87u0

theorem s35a88u0 : After 35 88 0 34 :=
  after_end 88 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a88u0)

theorem row35a88n1 : Block 35 88 1 :=
  after_row 88 34 (by decide) s35a88u0

theorem s35a89u0 : After 35 89 0 34 :=
  after_end 89 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a89u0)

theorem row35a89n1 : Block 35 89 1 :=
  after_row 89 34 (by decide) s35a89u0

theorem row35a88n2 : Block 35 88 2 :=
  @merge 35 88 1 1 row35a88n1 row35a89n1

theorem row35a87n3 : Block 35 87 3 :=
  @merge 35 87 1 2 row35a87n1 row35a88n2

theorem row35a84n6 : Block 35 84 6 :=
  @merge 35 84 3 3 row35a84n3 row35a87n3

theorem s35a90u0 : After 35 90 0 34 :=
  after_end 90 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a90u0)

theorem row35a90n1 : Block 35 90 1 :=
  after_row 90 34 (by decide) s35a90u0

theorem s35a91u0 : After 35 91 0 34 :=
  after_end 91 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a91u0)

theorem row35a91n1 : Block 35 91 1 :=
  after_row 91 34 (by decide) s35a91u0

theorem s35a92u0 : After 35 92 0 34 :=
  after_end 92 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a92u0)

theorem row35a92n1 : Block 35 92 1 :=
  after_row 92 34 (by decide) s35a92u0

theorem row35a91n2 : Block 35 91 2 :=
  @merge 35 91 1 1 row35a91n1 row35a92n1

theorem row35a90n3 : Block 35 90 3 :=
  @merge 35 90 1 2 row35a90n1 row35a91n2

theorem s35a93u0 : After 35 93 0 34 :=
  after_end 93 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a93u0)

theorem row35a93n1 : Block 35 93 1 :=
  after_row 93 34 (by decide) s35a93u0

theorem s35a94u0 : After 35 94 0 34 :=
  after_end 94 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a94u0)

theorem row35a94n1 : Block 35 94 1 :=
  after_row 94 34 (by decide) s35a94u0

theorem s35a95u0 : After 35 95 0 34 :=
  after_end 95 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a95u0)

theorem row35a95n1 : Block 35 95 1 :=
  after_row 95 34 (by decide) s35a95u0

theorem row35a94n2 : Block 35 94 2 :=
  @merge 35 94 1 1 row35a94n1 row35a95n1

theorem row35a93n3 : Block 35 93 3 :=
  @merge 35 93 1 2 row35a93n1 row35a94n2

theorem row35a90n6 : Block 35 90 6 :=
  @merge 35 90 3 3 row35a90n3 row35a93n3

theorem row35a84n12 : Block 35 84 12 :=
  @merge 35 84 6 6 row35a84n6 row35a90n6

theorem row35a72n24 : Block 35 72 24 :=
  @merge 35 72 12 12 row35a72n12 row35a84n12

theorem s35a96u0 : After 35 96 0 34 :=
  after_end 96 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a96u0)

theorem row35a96n1 : Block 35 96 1 :=
  after_row 96 34 (by decide) s35a96u0

theorem s35a97u0 : After 35 97 0 34 :=
  after_end 97 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a97u0)

theorem row35a97n1 : Block 35 97 1 :=
  after_row 97 34 (by decide) s35a97u0

theorem s35a98u0 : After 35 98 0 34 :=
  after_end 98 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a98u0)

theorem row35a98n1 : Block 35 98 1 :=
  after_row 98 34 (by decide) s35a98u0

theorem row35a97n2 : Block 35 97 2 :=
  @merge 35 97 1 1 row35a97n1 row35a98n1

theorem row35a96n3 : Block 35 96 3 :=
  @merge 35 96 1 2 row35a96n1 row35a97n2

theorem s35a99u0 : After 35 99 0 34 :=
  after_end 99 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a99u0)

theorem row35a99n1 : Block 35 99 1 :=
  after_row 99 34 (by decide) s35a99u0

theorem s35a100u0 : After 35 100 0 34 :=
  after_end 100 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a100u0)

theorem row35a100n1 : Block 35 100 1 :=
  after_row 100 34 (by decide) s35a100u0

theorem s35a101u0 : After 35 101 0 34 :=
  after_end 101 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a101u0)

theorem row35a101n1 : Block 35 101 1 :=
  after_row 101 34 (by decide) s35a101u0

theorem row35a100n2 : Block 35 100 2 :=
  @merge 35 100 1 1 row35a100n1 row35a101n1

theorem row35a99n3 : Block 35 99 3 :=
  @merge 35 99 1 2 row35a99n1 row35a100n2

theorem row35a96n6 : Block 35 96 6 :=
  @merge 35 96 3 3 row35a96n3 row35a99n3

theorem s35a102u0 : After 35 102 0 34 :=
  after_end 102 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a102u0)

theorem row35a102n1 : Block 35 102 1 :=
  after_row 102 34 (by decide) s35a102u0

theorem s35a103u0 : After 35 103 0 34 :=
  after_end 103 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a103u0)

theorem row35a103n1 : Block 35 103 1 :=
  after_row 103 34 (by decide) s35a103u0

theorem s35a104u0 : After 35 104 0 34 :=
  after_end 104 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a104u0)

theorem row35a104n1 : Block 35 104 1 :=
  after_row 104 34 (by decide) s35a104u0

theorem row35a103n2 : Block 35 103 2 :=
  @merge 35 103 1 1 row35a103n1 row35a104n1

theorem row35a102n3 : Block 35 102 3 :=
  @merge 35 102 1 2 row35a102n1 row35a103n2

theorem s35a105u0 : After 35 105 0 34 :=
  after_end 105 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a105u0)

theorem row35a105n1 : Block 35 105 1 :=
  after_row 105 34 (by decide) s35a105u0

theorem s35a106u0 : After 35 106 0 34 :=
  after_end 106 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a106u0)

theorem row35a106n1 : Block 35 106 1 :=
  after_row 106 34 (by decide) s35a106u0

theorem s35a107u0 : After 35 107 0 34 :=
  after_end 107 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a107u0)

theorem row35a107n1 : Block 35 107 1 :=
  after_row 107 34 (by decide) s35a107u0

theorem row35a106n2 : Block 35 106 2 :=
  @merge 35 106 1 1 row35a106n1 row35a107n1

theorem row35a105n3 : Block 35 105 3 :=
  @merge 35 105 1 2 row35a105n1 row35a106n2

theorem row35a102n6 : Block 35 102 6 :=
  @merge 35 102 3 3 row35a102n3 row35a105n3

theorem row35a96n12 : Block 35 96 12 :=
  @merge 35 96 6 6 row35a96n6 row35a102n6

theorem s35a108u0 : After 35 108 0 34 :=
  after_end 108 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a108u0)

theorem row35a108n1 : Block 35 108 1 :=
  after_row 108 34 (by decide) s35a108u0

theorem s35a109u0 : After 35 109 0 34 :=
  after_end 109 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a109u0)

theorem row35a109n1 : Block 35 109 1 :=
  after_row 109 34 (by decide) s35a109u0

theorem s35a110u0 : After 35 110 0 34 :=
  after_end 110 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a110u0)

theorem row35a110n1 : Block 35 110 1 :=
  after_row 110 34 (by decide) s35a110u0

theorem row35a109n2 : Block 35 109 2 :=
  @merge 35 109 1 1 row35a109n1 row35a110n1

theorem row35a108n3 : Block 35 108 3 :=
  @merge 35 108 1 2 row35a108n1 row35a109n2

theorem s35a111u0 : After 35 111 0 34 :=
  after_end 111 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a111u0)

theorem row35a111n1 : Block 35 111 1 :=
  after_row 111 34 (by decide) s35a111u0

theorem s35a112u0 : After 35 112 0 34 :=
  after_end 112 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a112u0)

theorem row35a112n1 : Block 35 112 1 :=
  after_row 112 34 (by decide) s35a112u0

theorem s35a113u0 : After 35 113 0 34 :=
  after_end 113 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a113u0)

theorem row35a113n1 : Block 35 113 1 :=
  after_row 113 34 (by decide) s35a113u0

theorem row35a112n2 : Block 35 112 2 :=
  @merge 35 112 1 1 row35a112n1 row35a113n1

theorem row35a111n3 : Block 35 111 3 :=
  @merge 35 111 1 2 row35a111n1 row35a112n2

theorem row35a108n6 : Block 35 108 6 :=
  @merge 35 108 3 3 row35a108n3 row35a111n3

theorem s35a114u0 : After 35 114 0 34 :=
  after_end 114 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a114u0)

theorem row35a114n1 : Block 35 114 1 :=
  after_row 114 34 (by decide) s35a114u0

theorem s35a115u0 : After 35 115 0 34 :=
  after_end 115 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a115u0)

theorem row35a115n1 : Block 35 115 1 :=
  after_row 115 34 (by decide) s35a115u0

theorem s35a116u0 : After 35 116 0 34 :=
  after_end 116 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a116u0)

theorem row35a116n1 : Block 35 116 1 :=
  after_row 116 34 (by decide) s35a116u0

theorem row35a115n2 : Block 35 115 2 :=
  @merge 35 115 1 1 row35a115n1 row35a116n1

theorem row35a114n3 : Block 35 114 3 :=
  @merge 35 114 1 2 row35a114n1 row35a115n2

theorem s35a117u0 : After 35 117 0 34 :=
  after_end 117 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a117u0)

theorem row35a117n1 : Block 35 117 1 :=
  after_row 117 34 (by decide) s35a117u0

theorem s35a118u0 : After 35 118 0 34 :=
  after_end 118 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a118u0)

theorem row35a118n1 : Block 35 118 1 :=
  after_row 118 34 (by decide) s35a118u0

theorem s35a119u0 : After 35 119 0 34 :=
  after_end 119 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a119u0)

theorem row35a119n1 : Block 35 119 1 :=
  after_row 119 34 (by decide) s35a119u0

theorem row35a118n2 : Block 35 118 2 :=
  @merge 35 118 1 1 row35a118n1 row35a119n1

theorem row35a117n3 : Block 35 117 3 :=
  @merge 35 117 1 2 row35a117n1 row35a118n2

theorem row35a114n6 : Block 35 114 6 :=
  @merge 35 114 3 3 row35a114n3 row35a117n3

theorem row35a108n12 : Block 35 108 12 :=
  @merge 35 108 6 6 row35a108n6 row35a114n6

theorem row35a96n24 : Block 35 96 24 :=
  @merge 35 96 12 12 row35a96n12 row35a108n12

theorem s35a120u0 : After 35 120 0 34 :=
  after_end 120 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a120u0)

theorem row35a120n1 : Block 35 120 1 :=
  after_row 120 34 (by decide) s35a120u0

theorem s35a121u0 : After 35 121 0 34 :=
  after_end 121 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a121u0)

theorem row35a121n1 : Block 35 121 1 :=
  after_row 121 34 (by decide) s35a121u0

theorem s35a122u0 : After 35 122 0 34 :=
  after_end 122 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a122u0)

theorem row35a122n1 : Block 35 122 1 :=
  after_row 122 34 (by decide) s35a122u0

theorem row35a121n2 : Block 35 121 2 :=
  @merge 35 121 1 1 row35a121n1 row35a122n1

theorem row35a120n3 : Block 35 120 3 :=
  @merge 35 120 1 2 row35a120n1 row35a121n2

theorem s35a123u0 : After 35 123 0 34 :=
  after_end 123 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a123u0)

theorem row35a123n1 : Block 35 123 1 :=
  after_row 123 34 (by decide) s35a123u0

theorem s35a124u0 : After 35 124 0 34 :=
  after_end 124 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a124u0)

theorem row35a124n1 : Block 35 124 1 :=
  after_row 124 34 (by decide) s35a124u0

theorem s35a125u0 : After 35 125 0 34 :=
  after_end 125 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a125u0)

theorem row35a125n1 : Block 35 125 1 :=
  after_row 125 34 (by decide) s35a125u0

theorem row35a124n2 : Block 35 124 2 :=
  @merge 35 124 1 1 row35a124n1 row35a125n1

theorem row35a123n3 : Block 35 123 3 :=
  @merge 35 123 1 2 row35a123n1 row35a124n2

theorem row35a120n6 : Block 35 120 6 :=
  @merge 35 120 3 3 row35a120n3 row35a123n3

theorem s35a126u0 : After 35 126 0 34 :=
  after_end 126 0 34 (by decide) (by decide) (Light.liftFew Light.cs35a126u0)

theorem row35a126n1 : Block 35 126 1 :=
  after_row 126 34 (by decide) s35a126u0

theorem s35a127u12 : After 35 127 12 22 :=
  after_end 127 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a127u12)

theorem s35a127u0 : After 35 127 0 34 :=
  after_step 127 0 22 11 (by decide) (by decide) (Light.liftEarly Light.cs35a127u0) s35a127u12

theorem row35a127n1 : Block 35 127 1 :=
  after_row 127 34 (by decide) s35a127u0

theorem s35a128u12 : After 35 128 12 22 :=
  after_end 128 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a128u12)

theorem s35a128u0 : After 35 128 0 34 :=
  after_step 128 0 22 11 (by decide) (by decide) (Light.liftEarly Light.cs35a128u0) s35a128u12

theorem row35a128n1 : Block 35 128 1 :=
  after_row 128 34 (by decide) s35a128u0

theorem row35a127n2 : Block 35 127 2 :=
  @merge 35 127 1 1 row35a127n1 row35a128n1

theorem row35a126n3 : Block 35 126 3 :=
  @merge 35 126 1 2 row35a126n1 row35a127n2

theorem s35a129u12 : After 35 129 12 22 :=
  after_end 129 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a129u12)

theorem s35a129u0 : After 35 129 0 34 :=
  after_step 129 0 22 11 (by decide) (by decide) (Light.liftEarly Light.cs35a129u0) s35a129u12

theorem row35a129n1 : Block 35 129 1 :=
  after_row 129 34 (by decide) s35a129u0

theorem s35a130u12 : After 35 130 12 22 :=
  after_end 130 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a130u12)

theorem s35a130u0 : After 35 130 0 34 :=
  after_step 130 0 22 11 (by decide) (by decide) (Light.liftEarly Light.cs35a130u0) s35a130u12

theorem row35a130n1 : Block 35 130 1 :=
  after_row 130 34 (by decide) s35a130u0

theorem s35a131u12 : After 35 131 12 22 :=
  after_end 131 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a131u12)

theorem s35a131u0 : After 35 131 0 34 :=
  after_step 131 0 22 11 (by decide) (by decide) (Light.liftEarly Light.cs35a131u0) s35a131u12

theorem row35a131n1 : Block 35 131 1 :=
  after_row 131 34 (by decide) s35a131u0

theorem row35a130n2 : Block 35 130 2 :=
  @merge 35 130 1 1 row35a130n1 row35a131n1

theorem row35a129n3 : Block 35 129 3 :=
  @merge 35 129 1 2 row35a129n1 row35a130n2

theorem row35a126n6 : Block 35 126 6 :=
  @merge 35 126 3 3 row35a126n3 row35a129n3

theorem row35a120n12 : Block 35 120 12 :=
  @merge 35 120 6 6 row35a120n6 row35a126n6

theorem s35a132u12 : After 35 132 12 22 :=
  after_end 132 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a132u12)

theorem s35a132u0 : After 35 132 0 34 :=
  after_step 132 0 22 11 (by decide) (by decide) (Light.liftEarly Light.cs35a132u0) s35a132u12

theorem row35a132n1 : Block 35 132 1 :=
  after_row 132 34 (by decide) s35a132u0

theorem s35a133u11 : After 35 133 11 23 :=
  after_end 133 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a133u11)

theorem s35a133u0 : After 35 133 0 34 :=
  after_step 133 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a133u0) s35a133u11

theorem row35a133n1 : Block 35 133 1 :=
  after_row 133 34 (by decide) s35a133u0

theorem s35a134u11 : After 35 134 11 23 :=
  after_end 134 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a134u11)

theorem s35a134u0 : After 35 134 0 34 :=
  after_step 134 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a134u0) s35a134u11

theorem row35a134n1 : Block 35 134 1 :=
  after_row 134 34 (by decide) s35a134u0

theorem row35a133n2 : Block 35 133 2 :=
  @merge 35 133 1 1 row35a133n1 row35a134n1

theorem row35a132n3 : Block 35 132 3 :=
  @merge 35 132 1 2 row35a132n1 row35a133n2

theorem s35a135u11 : After 35 135 11 23 :=
  after_end 135 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a135u11)

theorem s35a135u0 : After 35 135 0 34 :=
  after_step 135 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a135u0) s35a135u11

theorem row35a135n1 : Block 35 135 1 :=
  after_row 135 34 (by decide) s35a135u0

theorem s35a136u11 : After 35 136 11 23 :=
  after_end 136 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a136u11)

theorem s35a136u0 : After 35 136 0 34 :=
  after_step 136 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a136u0) s35a136u11

theorem row35a136n1 : Block 35 136 1 :=
  after_row 136 34 (by decide) s35a136u0

theorem s35a137u11 : After 35 137 11 23 :=
  after_end 137 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a137u11)

theorem s35a137u0 : After 35 137 0 34 :=
  after_step 137 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a137u0) s35a137u11

theorem row35a137n1 : Block 35 137 1 :=
  after_row 137 34 (by decide) s35a137u0

theorem row35a136n2 : Block 35 136 2 :=
  @merge 35 136 1 1 row35a136n1 row35a137n1

theorem row35a135n3 : Block 35 135 3 :=
  @merge 35 135 1 2 row35a135n1 row35a136n2

theorem row35a132n6 : Block 35 132 6 :=
  @merge 35 132 3 3 row35a132n3 row35a135n3

theorem s35a138u11 : After 35 138 11 23 :=
  after_end 138 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a138u11)

theorem s35a138u0 : After 35 138 0 34 :=
  after_step 138 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a138u0) s35a138u11

theorem row35a138n1 : Block 35 138 1 :=
  after_row 138 34 (by decide) s35a138u0

theorem s35a139u11 : After 35 139 11 23 :=
  after_end 139 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a139u11)

theorem s35a139u0 : After 35 139 0 34 :=
  after_step 139 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a139u0) s35a139u11

theorem row35a139n1 : Block 35 139 1 :=
  after_row 139 34 (by decide) s35a139u0

theorem s35a140u11 : After 35 140 11 23 :=
  after_end 140 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a140u11)

theorem s35a140u0 : After 35 140 0 34 :=
  after_step 140 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a140u0) s35a140u11

theorem row35a140n1 : Block 35 140 1 :=
  after_row 140 34 (by decide) s35a140u0

theorem row35a139n2 : Block 35 139 2 :=
  @merge 35 139 1 1 row35a139n1 row35a140n1

theorem row35a138n3 : Block 35 138 3 :=
  @merge 35 138 1 2 row35a138n1 row35a139n2

theorem s35a141u11 : After 35 141 11 23 :=
  after_end 141 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a141u11)

theorem s35a141u0 : After 35 141 0 34 :=
  after_step 141 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a141u0) s35a141u11

theorem row35a141n1 : Block 35 141 1 :=
  after_row 141 34 (by decide) s35a141u0

theorem s35a142u11 : After 35 142 11 23 :=
  after_end 142 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a142u11)

theorem s35a142u0 : After 35 142 0 34 :=
  after_step 142 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a142u0) s35a142u11

theorem row35a142n1 : Block 35 142 1 :=
  after_row 142 34 (by decide) s35a142u0

theorem s35a143u11 : After 35 143 11 23 :=
  after_end 143 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a143u11)

theorem s35a143u0 : After 35 143 0 34 :=
  after_step 143 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a143u0) s35a143u11

theorem row35a143n1 : Block 35 143 1 :=
  after_row 143 34 (by decide) s35a143u0

theorem row35a142n2 : Block 35 142 2 :=
  @merge 35 142 1 1 row35a142n1 row35a143n1

theorem row35a141n3 : Block 35 141 3 :=
  @merge 35 141 1 2 row35a141n1 row35a142n2

theorem row35a138n6 : Block 35 138 6 :=
  @merge 35 138 3 3 row35a138n3 row35a141n3

theorem row35a132n12 : Block 35 132 12 :=
  @merge 35 132 6 6 row35a132n6 row35a138n6

theorem row35a120n24 : Block 35 120 24 :=
  @merge 35 120 12 12 row35a120n12 row35a132n12

theorem s35a144u11 : After 35 144 11 23 :=
  after_end 144 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a144u11)

theorem s35a144u0 : After 35 144 0 34 :=
  after_step 144 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a144u0) s35a144u11

theorem row35a144n1 : Block 35 144 1 :=
  after_row 144 34 (by decide) s35a144u0

theorem s35a145u11 : After 35 145 11 23 :=
  after_end 145 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a145u11)

theorem s35a145u0 : After 35 145 0 34 :=
  after_step 145 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a145u0) s35a145u11

theorem row35a145n1 : Block 35 145 1 :=
  after_row 145 34 (by decide) s35a145u0

theorem s35a146u11 : After 35 146 11 23 :=
  after_end 146 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a146u11)

theorem s35a146u0 : After 35 146 0 34 :=
  after_step 146 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a146u0) s35a146u11

theorem row35a146n1 : Block 35 146 1 :=
  after_row 146 34 (by decide) s35a146u0

theorem row35a145n2 : Block 35 145 2 :=
  @merge 35 145 1 1 row35a145n1 row35a146n1

theorem row35a144n3 : Block 35 144 3 :=
  @merge 35 144 1 2 row35a144n1 row35a145n2

theorem s35a147u11 : After 35 147 11 23 :=
  after_end 147 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a147u11)

theorem s35a147u0 : After 35 147 0 34 :=
  after_step 147 0 23 10 (by decide) (by decide) (Light.liftEarly Light.cs35a147u0) s35a147u11

theorem row35a147n1 : Block 35 147 1 :=
  after_row 147 34 (by decide) s35a147u0

theorem s35a148u10 : After 35 148 10 24 :=
  after_end 148 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a148u10)

theorem s35a148u0 : After 35 148 0 34 :=
  after_step 148 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a148u0) s35a148u10

theorem row35a148n1 : Block 35 148 1 :=
  after_row 148 34 (by decide) s35a148u0

theorem s35a149u10 : After 35 149 10 24 :=
  after_end 149 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a149u10)

theorem s35a149u0 : After 35 149 0 34 :=
  after_step 149 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a149u0) s35a149u10

theorem row35a149n1 : Block 35 149 1 :=
  after_row 149 34 (by decide) s35a149u0

theorem row35a148n2 : Block 35 148 2 :=
  @merge 35 148 1 1 row35a148n1 row35a149n1

theorem row35a147n3 : Block 35 147 3 :=
  @merge 35 147 1 2 row35a147n1 row35a148n2

theorem row35a144n6 : Block 35 144 6 :=
  @merge 35 144 3 3 row35a144n3 row35a147n3

theorem s35a150u10 : After 35 150 10 24 :=
  after_end 150 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a150u10)

theorem s35a150u0 : After 35 150 0 34 :=
  after_step 150 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a150u0) s35a150u10

theorem row35a150n1 : Block 35 150 1 :=
  after_row 150 34 (by decide) s35a150u0

theorem s35a151u10 : After 35 151 10 24 :=
  after_end 151 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a151u10)

theorem s35a151u0 : After 35 151 0 34 :=
  after_step 151 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a151u0) s35a151u10

theorem row35a151n1 : Block 35 151 1 :=
  after_row 151 34 (by decide) s35a151u0

theorem s35a152u10 : After 35 152 10 24 :=
  after_end 152 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a152u10)

theorem s35a152u0 : After 35 152 0 34 :=
  after_step 152 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a152u0) s35a152u10

theorem row35a152n1 : Block 35 152 1 :=
  after_row 152 34 (by decide) s35a152u0

theorem row35a151n2 : Block 35 151 2 :=
  @merge 35 151 1 1 row35a151n1 row35a152n1

theorem row35a150n3 : Block 35 150 3 :=
  @merge 35 150 1 2 row35a150n1 row35a151n2

theorem s35a153u10 : After 35 153 10 24 :=
  after_end 153 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a153u10)

theorem s35a153u0 : After 35 153 0 34 :=
  after_step 153 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a153u0) s35a153u10

theorem row35a153n1 : Block 35 153 1 :=
  after_row 153 34 (by decide) s35a153u0

theorem s35a154u10 : After 35 154 10 24 :=
  after_end 154 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a154u10)

theorem s35a154u0 : After 35 154 0 34 :=
  after_step 154 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a154u0) s35a154u10

theorem row35a154n1 : Block 35 154 1 :=
  after_row 154 34 (by decide) s35a154u0

theorem s35a155u10 : After 35 155 10 24 :=
  after_end 155 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a155u10)

theorem s35a155u0 : After 35 155 0 34 :=
  after_step 155 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a155u0) s35a155u10

theorem row35a155n1 : Block 35 155 1 :=
  after_row 155 34 (by decide) s35a155u0

theorem row35a154n2 : Block 35 154 2 :=
  @merge 35 154 1 1 row35a154n1 row35a155n1

theorem row35a153n3 : Block 35 153 3 :=
  @merge 35 153 1 2 row35a153n1 row35a154n2

theorem row35a150n6 : Block 35 150 6 :=
  @merge 35 150 3 3 row35a150n3 row35a153n3

theorem row35a144n12 : Block 35 144 12 :=
  @merge 35 144 6 6 row35a144n6 row35a150n6

theorem s35a156u10 : After 35 156 10 24 :=
  after_end 156 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a156u10)

theorem s35a156u0 : After 35 156 0 34 :=
  after_step 156 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a156u0) s35a156u10

theorem row35a156n1 : Block 35 156 1 :=
  after_row 156 34 (by decide) s35a156u0

theorem s35a157u10 : After 35 157 10 24 :=
  after_end 157 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a157u10)

theorem s35a157u0 : After 35 157 0 34 :=
  after_step 157 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a157u0) s35a157u10

theorem row35a157n1 : Block 35 157 1 :=
  after_row 157 34 (by decide) s35a157u0

theorem s35a158u10 : After 35 158 10 24 :=
  after_end 158 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a158u10)

theorem s35a158u0 : After 35 158 0 34 :=
  after_step 158 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a158u0) s35a158u10

theorem row35a158n1 : Block 35 158 1 :=
  after_row 158 34 (by decide) s35a158u0

theorem row35a157n2 : Block 35 157 2 :=
  @merge 35 157 1 1 row35a157n1 row35a158n1

theorem row35a156n3 : Block 35 156 3 :=
  @merge 35 156 1 2 row35a156n1 row35a157n2

theorem s35a159u10 : After 35 159 10 24 :=
  after_end 159 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a159u10)

theorem s35a159u0 : After 35 159 0 34 :=
  after_step 159 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a159u0) s35a159u10

theorem row35a159n1 : Block 35 159 1 :=
  after_row 159 34 (by decide) s35a159u0

theorem s35a160u10 : After 35 160 10 24 :=
  after_end 160 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a160u10)

theorem s35a160u0 : After 35 160 0 34 :=
  after_step 160 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a160u0) s35a160u10

theorem row35a160n1 : Block 35 160 1 :=
  after_row 160 34 (by decide) s35a160u0

theorem s35a161u10 : After 35 161 10 24 :=
  after_end 161 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a161u10)

theorem s35a161u0 : After 35 161 0 34 :=
  after_step 161 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a161u0) s35a161u10

theorem row35a161n1 : Block 35 161 1 :=
  after_row 161 34 (by decide) s35a161u0

theorem row35a160n2 : Block 35 160 2 :=
  @merge 35 160 1 1 row35a160n1 row35a161n1

theorem row35a159n3 : Block 35 159 3 :=
  @merge 35 159 1 2 row35a159n1 row35a160n2

theorem row35a156n6 : Block 35 156 6 :=
  @merge 35 156 3 3 row35a156n3 row35a159n3

theorem s35a162u10 : After 35 162 10 24 :=
  after_end 162 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a162u10)

theorem s35a162u0 : After 35 162 0 34 :=
  after_step 162 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a162u0) s35a162u10

theorem row35a162n1 : Block 35 162 1 :=
  after_row 162 34 (by decide) s35a162u0

theorem s35a163u10 : After 35 163 10 24 :=
  after_end 163 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a163u10)

theorem s35a163u0 : After 35 163 0 34 :=
  after_step 163 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a163u0) s35a163u10

theorem row35a163n1 : Block 35 163 1 :=
  after_row 163 34 (by decide) s35a163u0

theorem s35a164u10 : After 35 164 10 24 :=
  after_end 164 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a164u10)

theorem s35a164u0 : After 35 164 0 34 :=
  after_step 164 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a164u0) s35a164u10

theorem row35a164n1 : Block 35 164 1 :=
  after_row 164 34 (by decide) s35a164u0

theorem row35a163n2 : Block 35 163 2 :=
  @merge 35 163 1 1 row35a163n1 row35a164n1

theorem row35a162n3 : Block 35 162 3 :=
  @merge 35 162 1 2 row35a162n1 row35a163n2

theorem s35a165u10 : After 35 165 10 24 :=
  after_end 165 10 24 (by decide) (by decide) (Light.liftFew Light.cs35a165u10)

theorem s35a165u0 : After 35 165 0 34 :=
  after_step 165 0 24 9 (by decide) (by decide) (Light.liftEarly Light.cs35a165u0) s35a165u10

theorem row35a165n1 : Block 35 165 1 :=
  after_row 165 34 (by decide) s35a165u0

theorem s35a166u9 : After 35 166 9 25 :=
  after_end 166 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a166u9)

theorem s35a166u0 : After 35 166 0 34 :=
  after_step 166 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a166u0) s35a166u9

theorem row35a166n1 : Block 35 166 1 :=
  after_row 166 34 (by decide) s35a166u0

theorem s35a167u9 : After 35 167 9 25 :=
  after_end 167 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a167u9)

theorem s35a167u0 : After 35 167 0 34 :=
  after_step 167 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a167u0) s35a167u9

theorem row35a167n1 : Block 35 167 1 :=
  after_row 167 34 (by decide) s35a167u0

theorem row35a166n2 : Block 35 166 2 :=
  @merge 35 166 1 1 row35a166n1 row35a167n1

theorem row35a165n3 : Block 35 165 3 :=
  @merge 35 165 1 2 row35a165n1 row35a166n2

theorem row35a162n6 : Block 35 162 6 :=
  @merge 35 162 3 3 row35a162n3 row35a165n3

theorem row35a156n12 : Block 35 156 12 :=
  @merge 35 156 6 6 row35a156n6 row35a162n6

theorem row35a144n24 : Block 35 144 24 :=
  @merge 35 144 12 12 row35a144n12 row35a156n12

theorem s35a168u9 : After 35 168 9 25 :=
  after_end 168 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a168u9)

theorem s35a168u0 : After 35 168 0 34 :=
  after_step 168 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a168u0) s35a168u9

theorem row35a168n1 : Block 35 168 1 :=
  after_row 168 34 (by decide) s35a168u0

theorem s35a169u9 : After 35 169 9 25 :=
  after_end 169 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a169u9)

theorem s35a169u0 : After 35 169 0 34 :=
  after_step 169 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a169u0) s35a169u9

theorem row35a169n1 : Block 35 169 1 :=
  after_row 169 34 (by decide) s35a169u0

theorem s35a170u9 : After 35 170 9 25 :=
  after_end 170 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a170u9)

theorem s35a170u0 : After 35 170 0 34 :=
  after_step 170 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a170u0) s35a170u9

theorem row35a170n1 : Block 35 170 1 :=
  after_row 170 34 (by decide) s35a170u0

theorem row35a169n2 : Block 35 169 2 :=
  @merge 35 169 1 1 row35a169n1 row35a170n1

theorem row35a168n3 : Block 35 168 3 :=
  @merge 35 168 1 2 row35a168n1 row35a169n2

theorem s35a171u9 : After 35 171 9 25 :=
  after_end 171 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a171u9)

theorem s35a171u0 : After 35 171 0 34 :=
  after_step 171 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a171u0) s35a171u9

theorem row35a171n1 : Block 35 171 1 :=
  after_row 171 34 (by decide) s35a171u0

theorem s35a172u9 : After 35 172 9 25 :=
  after_end 172 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a172u9)

theorem s35a172u0 : After 35 172 0 34 :=
  after_step 172 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a172u0) s35a172u9

theorem row35a172n1 : Block 35 172 1 :=
  after_row 172 34 (by decide) s35a172u0

theorem s35a173u9 : After 35 173 9 25 :=
  after_end 173 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a173u9)

theorem s35a173u0 : After 35 173 0 34 :=
  after_step 173 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a173u0) s35a173u9

theorem row35a173n1 : Block 35 173 1 :=
  after_row 173 34 (by decide) s35a173u0

theorem row35a172n2 : Block 35 172 2 :=
  @merge 35 172 1 1 row35a172n1 row35a173n1

theorem row35a171n3 : Block 35 171 3 :=
  @merge 35 171 1 2 row35a171n1 row35a172n2

theorem row35a168n6 : Block 35 168 6 :=
  @merge 35 168 3 3 row35a168n3 row35a171n3

theorem s35a174u9 : After 35 174 9 25 :=
  after_end 174 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a174u9)

theorem s35a174u0 : After 35 174 0 34 :=
  after_step 174 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a174u0) s35a174u9

theorem row35a174n1 : Block 35 174 1 :=
  after_row 174 34 (by decide) s35a174u0

theorem s35a175u9 : After 35 175 9 25 :=
  after_end 175 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a175u9)

theorem s35a175u0 : After 35 175 0 34 :=
  after_step 175 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a175u0) s35a175u9

theorem row35a175n1 : Block 35 175 1 :=
  after_row 175 34 (by decide) s35a175u0

theorem s35a176u9 : After 35 176 9 25 :=
  after_end 176 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a176u9)

theorem s35a176u0 : After 35 176 0 34 :=
  after_step 176 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a176u0) s35a176u9

theorem row35a176n1 : Block 35 176 1 :=
  after_row 176 34 (by decide) s35a176u0

theorem row35a175n2 : Block 35 175 2 :=
  @merge 35 175 1 1 row35a175n1 row35a176n1

theorem row35a174n3 : Block 35 174 3 :=
  @merge 35 174 1 2 row35a174n1 row35a175n2

theorem s35a177u9 : After 35 177 9 25 :=
  after_end 177 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a177u9)

theorem s35a177u0 : After 35 177 0 34 :=
  after_step 177 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a177u0) s35a177u9

theorem row35a177n1 : Block 35 177 1 :=
  after_row 177 34 (by decide) s35a177u0

theorem s35a178u9 : After 35 178 9 25 :=
  after_end 178 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a178u9)

theorem s35a178u0 : After 35 178 0 34 :=
  after_step 178 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a178u0) s35a178u9

theorem row35a178n1 : Block 35 178 1 :=
  after_row 178 34 (by decide) s35a178u0

theorem s35a179u9 : After 35 179 9 25 :=
  after_end 179 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a179u9)

theorem s35a179u0 : After 35 179 0 34 :=
  after_step 179 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a179u0) s35a179u9

theorem row35a179n1 : Block 35 179 1 :=
  after_row 179 34 (by decide) s35a179u0

theorem row35a178n2 : Block 35 178 2 :=
  @merge 35 178 1 1 row35a178n1 row35a179n1

theorem row35a177n3 : Block 35 177 3 :=
  @merge 35 177 1 2 row35a177n1 row35a178n2

theorem row35a174n6 : Block 35 174 6 :=
  @merge 35 174 3 3 row35a174n3 row35a177n3

theorem row35a168n12 : Block 35 168 12 :=
  @merge 35 168 6 6 row35a168n6 row35a174n6

theorem s35a180u9 : After 35 180 9 25 :=
  after_end 180 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a180u9)

theorem s35a180u0 : After 35 180 0 34 :=
  after_step 180 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a180u0) s35a180u9

theorem row35a180n1 : Block 35 180 1 :=
  after_row 180 34 (by decide) s35a180u0

theorem s35a181u9 : After 35 181 9 25 :=
  after_end 181 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a181u9)

theorem s35a181u0 : After 35 181 0 34 :=
  after_step 181 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a181u0) s35a181u9

theorem row35a181n1 : Block 35 181 1 :=
  after_row 181 34 (by decide) s35a181u0

theorem s35a182u9 : After 35 182 9 25 :=
  after_end 182 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a182u9)

theorem s35a182u0 : After 35 182 0 34 :=
  after_step 182 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a182u0) s35a182u9

theorem row35a182n1 : Block 35 182 1 :=
  after_row 182 34 (by decide) s35a182u0

theorem row35a181n2 : Block 35 181 2 :=
  @merge 35 181 1 1 row35a181n1 row35a182n1

theorem row35a180n3 : Block 35 180 3 :=
  @merge 35 180 1 2 row35a180n1 row35a181n2

theorem s35a183u9 : After 35 183 9 25 :=
  after_end 183 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a183u9)

theorem s35a183u0 : After 35 183 0 34 :=
  after_step 183 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a183u0) s35a183u9

theorem row35a183n1 : Block 35 183 1 :=
  after_row 183 34 (by decide) s35a183u0

theorem s35a184u9 : After 35 184 9 25 :=
  after_end 184 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a184u9)

theorem s35a184u0 : After 35 184 0 34 :=
  after_step 184 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a184u0) s35a184u9

theorem row35a184n1 : Block 35 184 1 :=
  after_row 184 34 (by decide) s35a184u0

theorem s35a185u9 : After 35 185 9 25 :=
  after_end 185 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a185u9)

theorem s35a185u0 : After 35 185 0 34 :=
  after_step 185 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a185u0) s35a185u9

theorem row35a185n1 : Block 35 185 1 :=
  after_row 185 34 (by decide) s35a185u0

theorem row35a184n2 : Block 35 184 2 :=
  @merge 35 184 1 1 row35a184n1 row35a185n1

theorem row35a183n3 : Block 35 183 3 :=
  @merge 35 183 1 2 row35a183n1 row35a184n2

theorem row35a180n6 : Block 35 180 6 :=
  @merge 35 180 3 3 row35a180n3 row35a183n3

theorem s35a186u9 : After 35 186 9 25 :=
  after_end 186 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a186u9)

theorem s35a186u0 : After 35 186 0 34 :=
  after_step 186 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a186u0) s35a186u9

theorem row35a186n1 : Block 35 186 1 :=
  after_row 186 34 (by decide) s35a186u0

theorem s35a187u9 : After 35 187 9 25 :=
  after_end 187 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a187u9)

theorem s35a187u0 : After 35 187 0 34 :=
  after_step 187 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a187u0) s35a187u9

theorem row35a187n1 : Block 35 187 1 :=
  after_row 187 34 (by decide) s35a187u0

theorem s35a188u9 : After 35 188 9 25 :=
  after_end 188 9 25 (by decide) (by decide) (Light.liftFew Light.cs35a188u9)

theorem s35a188u0 : After 35 188 0 34 :=
  after_step 188 0 25 8 (by decide) (by decide) (Light.liftEarly Light.cs35a188u0) s35a188u9

theorem row35a188n1 : Block 35 188 1 :=
  after_row 188 34 (by decide) s35a188u0

theorem row35a187n2 : Block 35 187 2 :=
  @merge 35 187 1 1 row35a187n1 row35a188n1

theorem row35a186n3 : Block 35 186 3 :=
  @merge 35 186 1 2 row35a186n1 row35a187n2

theorem s35a189u8 : After 35 189 8 26 :=
  after_end 189 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a189u8)

theorem s35a189u0 : After 35 189 0 34 :=
  after_step 189 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a189u0) s35a189u8

theorem row35a189n1 : Block 35 189 1 :=
  after_row 189 34 (by decide) s35a189u0

theorem s35a190u8 : After 35 190 8 26 :=
  after_end 190 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a190u8)

theorem s35a190u0 : After 35 190 0 34 :=
  after_step 190 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a190u0) s35a190u8

theorem row35a190n1 : Block 35 190 1 :=
  after_row 190 34 (by decide) s35a190u0

theorem s35a191u8 : After 35 191 8 26 :=
  after_end 191 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a191u8)

theorem s35a191u0 : After 35 191 0 34 :=
  after_step 191 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a191u0) s35a191u8

theorem row35a191n1 : Block 35 191 1 :=
  after_row 191 34 (by decide) s35a191u0

theorem row35a190n2 : Block 35 190 2 :=
  @merge 35 190 1 1 row35a190n1 row35a191n1

theorem row35a189n3 : Block 35 189 3 :=
  @merge 35 189 1 2 row35a189n1 row35a190n2

theorem row35a186n6 : Block 35 186 6 :=
  @merge 35 186 3 3 row35a186n3 row35a189n3

theorem row35a180n12 : Block 35 180 12 :=
  @merge 35 180 6 6 row35a180n6 row35a186n6

theorem row35a168n24 : Block 35 168 24 :=
  @merge 35 168 12 12 row35a168n12 row35a180n12

theorem s35a192u8 : After 35 192 8 26 :=
  after_end 192 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a192u8)

theorem s35a192u0 : After 35 192 0 34 :=
  after_step 192 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a192u0) s35a192u8

theorem row35a192n1 : Block 35 192 1 :=
  after_row 192 34 (by decide) s35a192u0

theorem s35a193u8 : After 35 193 8 26 :=
  after_end 193 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a193u8)

theorem s35a193u0 : After 35 193 0 34 :=
  after_step 193 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a193u0) s35a193u8

theorem row35a193n1 : Block 35 193 1 :=
  after_row 193 34 (by decide) s35a193u0

theorem s35a194u8 : After 35 194 8 26 :=
  after_end 194 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a194u8)

theorem s35a194u0 : After 35 194 0 34 :=
  after_step 194 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a194u0) s35a194u8

theorem row35a194n1 : Block 35 194 1 :=
  after_row 194 34 (by decide) s35a194u0

theorem row35a193n2 : Block 35 193 2 :=
  @merge 35 193 1 1 row35a193n1 row35a194n1

theorem row35a192n3 : Block 35 192 3 :=
  @merge 35 192 1 2 row35a192n1 row35a193n2

theorem s35a195u8 : After 35 195 8 26 :=
  after_end 195 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a195u8)

theorem s35a195u0 : After 35 195 0 34 :=
  after_step 195 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a195u0) s35a195u8

theorem row35a195n1 : Block 35 195 1 :=
  after_row 195 34 (by decide) s35a195u0

theorem s35a196u8 : After 35 196 8 26 :=
  after_end 196 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a196u8)

theorem s35a196u0 : After 35 196 0 34 :=
  after_step 196 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a196u0) s35a196u8

theorem row35a196n1 : Block 35 196 1 :=
  after_row 196 34 (by decide) s35a196u0

theorem s35a197u8 : After 35 197 8 26 :=
  after_end 197 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a197u8)

theorem s35a197u0 : After 35 197 0 34 :=
  after_step 197 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a197u0) s35a197u8

theorem row35a197n1 : Block 35 197 1 :=
  after_row 197 34 (by decide) s35a197u0

theorem row35a196n2 : Block 35 196 2 :=
  @merge 35 196 1 1 row35a196n1 row35a197n1

theorem row35a195n3 : Block 35 195 3 :=
  @merge 35 195 1 2 row35a195n1 row35a196n2

theorem row35a192n6 : Block 35 192 6 :=
  @merge 35 192 3 3 row35a192n3 row35a195n3

theorem s35a198u8 : After 35 198 8 26 :=
  after_end 198 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a198u8)

theorem s35a198u0 : After 35 198 0 34 :=
  after_step 198 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a198u0) s35a198u8

theorem row35a198n1 : Block 35 198 1 :=
  after_row 198 34 (by decide) s35a198u0

theorem s35a199u8 : After 35 199 8 26 :=
  after_end 199 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a199u8)

theorem s35a199u0 : After 35 199 0 34 :=
  after_step 199 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a199u0) s35a199u8

theorem row35a199n1 : Block 35 199 1 :=
  after_row 199 34 (by decide) s35a199u0

theorem s35a200u8 : After 35 200 8 26 :=
  after_end 200 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a200u8)

theorem s35a200u0 : After 35 200 0 34 :=
  after_step 200 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a200u0) s35a200u8

theorem row35a200n1 : Block 35 200 1 :=
  after_row 200 34 (by decide) s35a200u0

theorem row35a199n2 : Block 35 199 2 :=
  @merge 35 199 1 1 row35a199n1 row35a200n1

theorem row35a198n3 : Block 35 198 3 :=
  @merge 35 198 1 2 row35a198n1 row35a199n2

theorem s35a201u8 : After 35 201 8 26 :=
  after_end 201 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a201u8)

theorem s35a201u0 : After 35 201 0 34 :=
  after_step 201 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a201u0) s35a201u8

theorem row35a201n1 : Block 35 201 1 :=
  after_row 201 34 (by decide) s35a201u0

theorem s35a202u8 : After 35 202 8 26 :=
  after_end 202 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a202u8)

theorem s35a202u0 : After 35 202 0 34 :=
  after_step 202 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a202u0) s35a202u8

theorem row35a202n1 : Block 35 202 1 :=
  after_row 202 34 (by decide) s35a202u0

theorem s35a203u8 : After 35 203 8 26 :=
  after_end 203 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a203u8)

theorem s35a203u0 : After 35 203 0 34 :=
  after_step 203 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a203u0) s35a203u8

theorem row35a203n1 : Block 35 203 1 :=
  after_row 203 34 (by decide) s35a203u0

theorem row35a202n2 : Block 35 202 2 :=
  @merge 35 202 1 1 row35a202n1 row35a203n1

theorem row35a201n3 : Block 35 201 3 :=
  @merge 35 201 1 2 row35a201n1 row35a202n2

theorem row35a198n6 : Block 35 198 6 :=
  @merge 35 198 3 3 row35a198n3 row35a201n3

theorem row35a192n12 : Block 35 192 12 :=
  @merge 35 192 6 6 row35a192n6 row35a198n6

theorem s35a204u8 : After 35 204 8 26 :=
  after_end 204 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a204u8)

theorem s35a204u0 : After 35 204 0 34 :=
  after_step 204 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a204u0) s35a204u8

theorem row35a204n1 : Block 35 204 1 :=
  after_row 204 34 (by decide) s35a204u0

theorem s35a205u8 : After 35 205 8 26 :=
  after_end 205 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a205u8)

theorem s35a205u0 : After 35 205 0 34 :=
  after_step 205 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a205u0) s35a205u8

theorem row35a205n1 : Block 35 205 1 :=
  after_row 205 34 (by decide) s35a205u0

theorem s35a206u8 : After 35 206 8 26 :=
  after_end 206 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a206u8)

theorem s35a206u0 : After 35 206 0 34 :=
  after_step 206 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a206u0) s35a206u8

theorem row35a206n1 : Block 35 206 1 :=
  after_row 206 34 (by decide) s35a206u0

theorem row35a205n2 : Block 35 205 2 :=
  @merge 35 205 1 1 row35a205n1 row35a206n1

theorem row35a204n3 : Block 35 204 3 :=
  @merge 35 204 1 2 row35a204n1 row35a205n2

theorem s35a207u8 : After 35 207 8 26 :=
  after_end 207 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a207u8)

theorem s35a207u0 : After 35 207 0 34 :=
  after_step 207 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a207u0) s35a207u8

theorem row35a207n1 : Block 35 207 1 :=
  after_row 207 34 (by decide) s35a207u0

theorem s35a208u8 : After 35 208 8 26 :=
  after_end 208 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a208u8)

theorem s35a208u0 : After 35 208 0 34 :=
  after_step 208 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a208u0) s35a208u8

theorem row35a208n1 : Block 35 208 1 :=
  after_row 208 34 (by decide) s35a208u0

theorem s35a209u8 : After 35 209 8 26 :=
  after_end 209 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a209u8)

theorem s35a209u0 : After 35 209 0 34 :=
  after_step 209 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a209u0) s35a209u8

theorem row35a209n1 : Block 35 209 1 :=
  after_row 209 34 (by decide) s35a209u0

theorem row35a208n2 : Block 35 208 2 :=
  @merge 35 208 1 1 row35a208n1 row35a209n1

theorem row35a207n3 : Block 35 207 3 :=
  @merge 35 207 1 2 row35a207n1 row35a208n2

theorem row35a204n6 : Block 35 204 6 :=
  @merge 35 204 3 3 row35a204n3 row35a207n3

theorem s35a210u8 : After 35 210 8 26 :=
  after_end 210 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a210u8)

theorem s35a210u0 : After 35 210 0 34 :=
  after_step 210 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a210u0) s35a210u8

theorem row35a210n1 : Block 35 210 1 :=
  after_row 210 34 (by decide) s35a210u0

theorem s35a211u8 : After 35 211 8 26 :=
  after_end 211 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a211u8)

theorem s35a211u0 : After 35 211 0 34 :=
  after_step 211 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a211u0) s35a211u8

theorem row35a211n1 : Block 35 211 1 :=
  after_row 211 34 (by decide) s35a211u0

theorem s35a212u8 : After 35 212 8 26 :=
  after_end 212 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a212u8)

theorem s35a212u0 : After 35 212 0 34 :=
  after_step 212 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a212u0) s35a212u8

theorem row35a212n1 : Block 35 212 1 :=
  after_row 212 34 (by decide) s35a212u0

theorem row35a211n2 : Block 35 211 2 :=
  @merge 35 211 1 1 row35a211n1 row35a212n1

theorem row35a210n3 : Block 35 210 3 :=
  @merge 35 210 1 2 row35a210n1 row35a211n2

theorem s35a213u8 : After 35 213 8 26 :=
  after_end 213 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a213u8)

theorem s35a213u0 : After 35 213 0 34 :=
  after_step 213 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a213u0) s35a213u8

theorem row35a213n1 : Block 35 213 1 :=
  after_row 213 34 (by decide) s35a213u0

theorem s35a214u8 : After 35 214 8 26 :=
  after_end 214 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a214u8)

theorem s35a214u0 : After 35 214 0 34 :=
  after_step 214 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a214u0) s35a214u8

theorem row35a214n1 : Block 35 214 1 :=
  after_row 214 34 (by decide) s35a214u0

theorem s35a215u8 : After 35 215 8 26 :=
  after_end 215 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a215u8)

theorem s35a215u0 : After 35 215 0 34 :=
  after_step 215 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a215u0) s35a215u8

theorem row35a215n1 : Block 35 215 1 :=
  after_row 215 34 (by decide) s35a215u0

theorem row35a214n2 : Block 35 214 2 :=
  @merge 35 214 1 1 row35a214n1 row35a215n1

theorem row35a213n3 : Block 35 213 3 :=
  @merge 35 213 1 2 row35a213n1 row35a214n2

theorem row35a210n6 : Block 35 210 6 :=
  @merge 35 210 3 3 row35a210n3 row35a213n3

theorem row35a204n12 : Block 35 204 12 :=
  @merge 35 204 6 6 row35a204n6 row35a210n6

theorem row35a192n24 : Block 35 192 24 :=
  @merge 35 192 12 12 row35a192n12 row35a204n12

theorem s35a216u8 : After 35 216 8 26 :=
  after_end 216 8 26 (by decide) (by decide) (Light.liftFew Light.cs35a216u8)

theorem s35a216u0 : After 35 216 0 34 :=
  after_step 216 0 26 7 (by decide) (by decide) (Light.liftEarly Light.cs35a216u0) s35a216u8

theorem row35a216n1 : Block 35 216 1 :=
  after_row 216 34 (by decide) s35a216u0

theorem s35a217u7 : After 35 217 7 27 :=
  after_end 217 7 27 (by decide) (by decide) (Light.liftFew Light.cs35a217u7)

theorem s35a217u0 : After 35 217 0 34 :=
  after_step 217 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a217u0) s35a217u7

theorem row35a217n1 : Block 35 217 1 :=
  after_row 217 34 (by decide) s35a217u0

theorem s35a218u7 : After 35 218 7 27 :=
  after_end 218 7 27 (by decide) (by decide) (Light.liftFew Light.cs35a218u7)

theorem s35a218u0 : After 35 218 0 34 :=
  after_step 218 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a218u0) s35a218u7

theorem row35a218n1 : Block 35 218 1 :=
  after_row 218 34 (by decide) s35a218u0

theorem row35a217n2 : Block 35 217 2 :=
  @merge 35 217 1 1 row35a217n1 row35a218n1

theorem row35a216n3 : Block 35 216 3 :=
  @merge 35 216 1 2 row35a216n1 row35a217n2

theorem s35a219u7 : After 35 219 7 27 :=
  after_end 219 7 27 (by decide) (by decide) (Light.liftFew Light.cs35a219u7)

theorem s35a219u0 : After 35 219 0 34 :=
  after_step 219 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a219u0) s35a219u7

theorem row35a219n1 : Block 35 219 1 :=
  after_row 219 34 (by decide) s35a219u0

theorem s35a220u7 : After 35 220 7 27 :=
  after_end 220 7 27 (by decide) (by decide) (Light.liftFew Light.cs35a220u7)

theorem s35a220u0 : After 35 220 0 34 :=
  after_step 220 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a220u0) s35a220u7

theorem row35a220n1 : Block 35 220 1 :=
  after_row 220 34 (by decide) s35a220u0

theorem s35a221u16 : After 35 221 16 18 :=
  after_end 221 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a221u16)

theorem s35a221u7 : After 35 221 7 27 :=
  after_step 221 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a221u7) s35a221u16

theorem s35a221u0 : After 35 221 0 34 :=
  after_step 221 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a221u0) s35a221u7

theorem row35a221n1 : Block 35 221 1 :=
  after_row 221 34 (by decide) s35a221u0

theorem row35a220n2 : Block 35 220 2 :=
  @merge 35 220 1 1 row35a220n1 row35a221n1

theorem row35a219n3 : Block 35 219 3 :=
  @merge 35 219 1 2 row35a219n1 row35a220n2

theorem row35a216n6 : Block 35 216 6 :=
  @merge 35 216 3 3 row35a216n3 row35a219n3

theorem s35a222u16 : After 35 222 16 18 :=
  after_end 222 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a222u16)

theorem s35a222u7 : After 35 222 7 27 :=
  after_step 222 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a222u7) s35a222u16

theorem s35a222u0 : After 35 222 0 34 :=
  after_step 222 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a222u0) s35a222u7

theorem row35a222n1 : Block 35 222 1 :=
  after_row 222 34 (by decide) s35a222u0

theorem s35a223u16 : After 35 223 16 18 :=
  after_end 223 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a223u16)

theorem s35a223u7 : After 35 223 7 27 :=
  after_step 223 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a223u7) s35a223u16

theorem s35a223u0 : After 35 223 0 34 :=
  after_step 223 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a223u0) s35a223u7

theorem row35a223n1 : Block 35 223 1 :=
  after_row 223 34 (by decide) s35a223u0

theorem s35a224u16 : After 35 224 16 18 :=
  after_end 224 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a224u16)

theorem s35a224u7 : After 35 224 7 27 :=
  after_step 224 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a224u7) s35a224u16

theorem s35a224u0 : After 35 224 0 34 :=
  after_step 224 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a224u0) s35a224u7

theorem row35a224n1 : Block 35 224 1 :=
  after_row 224 34 (by decide) s35a224u0

theorem row35a223n2 : Block 35 223 2 :=
  @merge 35 223 1 1 row35a223n1 row35a224n1

theorem row35a222n3 : Block 35 222 3 :=
  @merge 35 222 1 2 row35a222n1 row35a223n2

theorem s35a225u16 : After 35 225 16 18 :=
  after_end 225 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a225u16)

theorem s35a225u7 : After 35 225 7 27 :=
  after_step 225 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a225u7) s35a225u16

theorem s35a225u0 : After 35 225 0 34 :=
  after_step 225 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a225u0) s35a225u7

theorem row35a225n1 : Block 35 225 1 :=
  after_row 225 34 (by decide) s35a225u0

theorem s35a226u16 : After 35 226 16 18 :=
  after_end 226 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a226u16)

theorem s35a226u7 : After 35 226 7 27 :=
  after_step 226 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a226u7) s35a226u16

theorem s35a226u0 : After 35 226 0 34 :=
  after_step 226 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a226u0) s35a226u7

theorem row35a226n1 : Block 35 226 1 :=
  after_row 226 34 (by decide) s35a226u0

theorem s35a227u16 : After 35 227 16 18 :=
  after_end 227 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a227u16)

theorem s35a227u7 : After 35 227 7 27 :=
  after_step 227 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a227u7) s35a227u16

theorem s35a227u0 : After 35 227 0 34 :=
  after_step 227 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a227u0) s35a227u7

theorem row35a227n1 : Block 35 227 1 :=
  after_row 227 34 (by decide) s35a227u0

theorem row35a226n2 : Block 35 226 2 :=
  @merge 35 226 1 1 row35a226n1 row35a227n1

theorem row35a225n3 : Block 35 225 3 :=
  @merge 35 225 1 2 row35a225n1 row35a226n2

theorem row35a222n6 : Block 35 222 6 :=
  @merge 35 222 3 3 row35a222n3 row35a225n3

theorem row35a216n12 : Block 35 216 12 :=
  @merge 35 216 6 6 row35a216n6 row35a222n6

theorem s35a228u16 : After 35 228 16 18 :=
  after_end 228 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a228u16)

theorem s35a228u7 : After 35 228 7 27 :=
  after_step 228 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a228u7) s35a228u16

theorem s35a228u0 : After 35 228 0 34 :=
  after_step 228 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a228u0) s35a228u7

theorem row35a228n1 : Block 35 228 1 :=
  after_row 228 34 (by decide) s35a228u0

theorem s35a229u16 : After 35 229 16 18 :=
  after_end 229 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a229u16)

theorem s35a229u7 : After 35 229 7 27 :=
  after_step 229 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a229u7) s35a229u16

theorem s35a229u0 : After 35 229 0 34 :=
  after_step 229 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a229u0) s35a229u7

theorem row35a229n1 : Block 35 229 1 :=
  after_row 229 34 (by decide) s35a229u0

theorem s35a230u16 : After 35 230 16 18 :=
  after_end 230 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a230u16)

theorem s35a230u7 : After 35 230 7 27 :=
  after_step 230 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a230u7) s35a230u16

theorem s35a230u0 : After 35 230 0 34 :=
  after_step 230 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a230u0) s35a230u7

theorem row35a230n1 : Block 35 230 1 :=
  after_row 230 34 (by decide) s35a230u0

theorem row35a229n2 : Block 35 229 2 :=
  @merge 35 229 1 1 row35a229n1 row35a230n1

theorem row35a228n3 : Block 35 228 3 :=
  @merge 35 228 1 2 row35a228n1 row35a229n2

theorem s35a231u16 : After 35 231 16 18 :=
  after_end 231 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a231u16)

theorem s35a231u7 : After 35 231 7 27 :=
  after_step 231 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a231u7) s35a231u16

theorem s35a231u0 : After 35 231 0 34 :=
  after_step 231 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a231u0) s35a231u7

theorem row35a231n1 : Block 35 231 1 :=
  after_row 231 34 (by decide) s35a231u0

theorem s35a232u16 : After 35 232 16 18 :=
  after_end 232 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a232u16)

theorem s35a232u7 : After 35 232 7 27 :=
  after_step 232 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a232u7) s35a232u16

theorem s35a232u0 : After 35 232 0 34 :=
  after_step 232 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a232u0) s35a232u7

theorem row35a232n1 : Block 35 232 1 :=
  after_row 232 34 (by decide) s35a232u0

theorem s35a233u16 : After 35 233 16 18 :=
  after_end 233 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a233u16)

theorem s35a233u7 : After 35 233 7 27 :=
  after_step 233 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a233u7) s35a233u16

theorem s35a233u0 : After 35 233 0 34 :=
  after_step 233 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a233u0) s35a233u7

theorem row35a233n1 : Block 35 233 1 :=
  after_row 233 34 (by decide) s35a233u0

theorem row35a232n2 : Block 35 232 2 :=
  @merge 35 232 1 1 row35a232n1 row35a233n1

theorem row35a231n3 : Block 35 231 3 :=
  @merge 35 231 1 2 row35a231n1 row35a232n2

theorem row35a228n6 : Block 35 228 6 :=
  @merge 35 228 3 3 row35a228n3 row35a231n3

theorem s35a234u16 : After 35 234 16 18 :=
  after_end 234 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a234u16)

theorem s35a234u7 : After 35 234 7 27 :=
  after_step 234 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a234u7) s35a234u16

theorem s35a234u0 : After 35 234 0 34 :=
  after_step 234 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a234u0) s35a234u7

theorem row35a234n1 : Block 35 234 1 :=
  after_row 234 34 (by decide) s35a234u0

theorem s35a235u16 : After 35 235 16 18 :=
  after_end 235 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a235u16)

theorem s35a235u7 : After 35 235 7 27 :=
  after_step 235 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a235u7) s35a235u16

theorem s35a235u0 : After 35 235 0 34 :=
  after_step 235 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a235u0) s35a235u7

theorem row35a235n1 : Block 35 235 1 :=
  after_row 235 34 (by decide) s35a235u0

theorem s35a236u16 : After 35 236 16 18 :=
  after_end 236 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a236u16)

theorem s35a236u7 : After 35 236 7 27 :=
  after_step 236 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a236u7) s35a236u16

theorem s35a236u0 : After 35 236 0 34 :=
  after_step 236 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a236u0) s35a236u7

theorem row35a236n1 : Block 35 236 1 :=
  after_row 236 34 (by decide) s35a236u0

theorem row35a235n2 : Block 35 235 2 :=
  @merge 35 235 1 1 row35a235n1 row35a236n1

theorem row35a234n3 : Block 35 234 3 :=
  @merge 35 234 1 2 row35a234n1 row35a235n2

theorem s35a237u16 : After 35 237 16 18 :=
  after_end 237 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a237u16)

theorem s35a237u7 : After 35 237 7 27 :=
  after_step 237 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a237u7) s35a237u16

theorem s35a237u0 : After 35 237 0 34 :=
  after_step 237 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a237u0) s35a237u7

theorem row35a237n1 : Block 35 237 1 :=
  after_row 237 34 (by decide) s35a237u0

theorem s35a238u16 : After 35 238 16 18 :=
  after_end 238 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a238u16)

theorem s35a238u7 : After 35 238 7 27 :=
  after_step 238 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a238u7) s35a238u16

theorem s35a238u0 : After 35 238 0 34 :=
  after_step 238 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a238u0) s35a238u7

theorem row35a238n1 : Block 35 238 1 :=
  after_row 238 34 (by decide) s35a238u0

theorem s35a239u16 : After 35 239 16 18 :=
  after_end 239 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a239u16)

theorem s35a239u7 : After 35 239 7 27 :=
  after_step 239 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a239u7) s35a239u16

theorem s35a239u0 : After 35 239 0 34 :=
  after_step 239 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a239u0) s35a239u7

theorem row35a239n1 : Block 35 239 1 :=
  after_row 239 34 (by decide) s35a239u0

theorem row35a238n2 : Block 35 238 2 :=
  @merge 35 238 1 1 row35a238n1 row35a239n1

theorem row35a237n3 : Block 35 237 3 :=
  @merge 35 237 1 2 row35a237n1 row35a238n2

theorem row35a234n6 : Block 35 234 6 :=
  @merge 35 234 3 3 row35a234n3 row35a237n3

theorem row35a228n12 : Block 35 228 12 :=
  @merge 35 228 6 6 row35a228n6 row35a234n6

theorem row35a216n24 : Block 35 216 24 :=
  @merge 35 216 12 12 row35a216n12 row35a228n12

theorem s35a240u16 : After 35 240 16 18 :=
  after_end 240 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a240u16)

theorem s35a240u7 : After 35 240 7 27 :=
  after_step 240 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a240u7) s35a240u16

theorem s35a240u0 : After 35 240 0 34 :=
  after_step 240 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a240u0) s35a240u7

theorem row35a240n1 : Block 35 240 1 :=
  after_row 240 34 (by decide) s35a240u0

theorem s35a241u16 : After 35 241 16 18 :=
  after_end 241 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a241u16)

theorem s35a241u7 : After 35 241 7 27 :=
  after_step 241 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a241u7) s35a241u16

theorem s35a241u0 : After 35 241 0 34 :=
  after_step 241 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a241u0) s35a241u7

theorem row35a241n1 : Block 35 241 1 :=
  after_row 241 34 (by decide) s35a241u0

theorem s35a242u16 : After 35 242 16 18 :=
  after_end 242 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a242u16)

theorem s35a242u7 : After 35 242 7 27 :=
  after_step 242 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a242u7) s35a242u16

theorem s35a242u0 : After 35 242 0 34 :=
  after_step 242 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a242u0) s35a242u7

theorem row35a242n1 : Block 35 242 1 :=
  after_row 242 34 (by decide) s35a242u0

theorem row35a241n2 : Block 35 241 2 :=
  @merge 35 241 1 1 row35a241n1 row35a242n1

theorem row35a240n3 : Block 35 240 3 :=
  @merge 35 240 1 2 row35a240n1 row35a241n2

theorem s35a243u16 : After 35 243 16 18 :=
  after_end 243 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a243u16)

theorem s35a243u7 : After 35 243 7 27 :=
  after_step 243 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a243u7) s35a243u16

theorem s35a243u0 : After 35 243 0 34 :=
  after_step 243 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a243u0) s35a243u7

theorem row35a243n1 : Block 35 243 1 :=
  after_row 243 34 (by decide) s35a243u0

theorem s35a244u16 : After 35 244 16 18 :=
  after_end 244 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a244u16)

theorem s35a244u7 : After 35 244 7 27 :=
  after_step 244 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a244u7) s35a244u16

theorem s35a244u0 : After 35 244 0 34 :=
  after_step 244 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a244u0) s35a244u7

theorem row35a244n1 : Block 35 244 1 :=
  after_row 244 34 (by decide) s35a244u0

theorem s35a245u16 : After 35 245 16 18 :=
  after_end 245 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a245u16)

theorem s35a245u7 : After 35 245 7 27 :=
  after_step 245 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a245u7) s35a245u16

theorem s35a245u0 : After 35 245 0 34 :=
  after_step 245 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a245u0) s35a245u7

theorem row35a245n1 : Block 35 245 1 :=
  after_row 245 34 (by decide) s35a245u0

theorem row35a244n2 : Block 35 244 2 :=
  @merge 35 244 1 1 row35a244n1 row35a245n1

theorem row35a243n3 : Block 35 243 3 :=
  @merge 35 243 1 2 row35a243n1 row35a244n2

theorem row35a240n6 : Block 35 240 6 :=
  @merge 35 240 3 3 row35a240n3 row35a243n3

theorem s35a246u16 : After 35 246 16 18 :=
  after_end 246 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a246u16)

theorem s35a246u7 : After 35 246 7 27 :=
  after_step 246 7 18 8 (by decide) (by decide) (Light.liftEarly Light.cs35a246u7) s35a246u16

theorem s35a246u0 : After 35 246 0 34 :=
  after_step 246 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a246u0) s35a246u7

theorem row35a246n1 : Block 35 246 1 :=
  after_row 246 34 (by decide) s35a246u0

theorem s35a247u15 : After 35 247 15 19 :=
  after_end 247 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a247u15)

theorem s35a247u7 : After 35 247 7 27 :=
  after_step 247 7 19 7 (by decide) (by decide) (Light.liftEarly Light.cs35a247u7) s35a247u15

theorem s35a247u0 : After 35 247 0 34 :=
  after_step 247 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a247u0) s35a247u7

theorem row35a247n1 : Block 35 247 1 :=
  after_row 247 34 (by decide) s35a247u0

theorem s35a248u15 : After 35 248 15 19 :=
  after_end 248 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a248u15)

theorem s35a248u7 : After 35 248 7 27 :=
  after_step 248 7 19 7 (by decide) (by decide) (Light.liftEarly Light.cs35a248u7) s35a248u15

theorem s35a248u0 : After 35 248 0 34 :=
  after_step 248 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a248u0) s35a248u7

theorem row35a248n1 : Block 35 248 1 :=
  after_row 248 34 (by decide) s35a248u0

theorem row35a247n2 : Block 35 247 2 :=
  @merge 35 247 1 1 row35a247n1 row35a248n1

theorem row35a246n3 : Block 35 246 3 :=
  @merge 35 246 1 2 row35a246n1 row35a247n2

theorem s35a249u15 : After 35 249 15 19 :=
  after_end 249 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a249u15)

theorem s35a249u7 : After 35 249 7 27 :=
  after_step 249 7 19 7 (by decide) (by decide) (Light.liftEarly Light.cs35a249u7) s35a249u15

theorem s35a249u0 : After 35 249 0 34 :=
  after_step 249 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a249u0) s35a249u7

theorem row35a249n1 : Block 35 249 1 :=
  after_row 249 34 (by decide) s35a249u0

theorem s35a250u15 : After 35 250 15 19 :=
  after_end 250 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a250u15)

theorem s35a250u7 : After 35 250 7 27 :=
  after_step 250 7 19 7 (by decide) (by decide) (Light.liftEarly Light.cs35a250u7) s35a250u15

theorem s35a250u0 : After 35 250 0 34 :=
  after_step 250 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a250u0) s35a250u7

theorem row35a250n1 : Block 35 250 1 :=
  after_row 250 34 (by decide) s35a250u0

theorem s35a251u15 : After 35 251 15 19 :=
  after_end 251 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a251u15)

theorem s35a251u7 : After 35 251 7 27 :=
  after_step 251 7 19 7 (by decide) (by decide) (Light.liftEarly Light.cs35a251u7) s35a251u15

theorem s35a251u0 : After 35 251 0 34 :=
  after_step 251 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a251u0) s35a251u7

theorem row35a251n1 : Block 35 251 1 :=
  after_row 251 34 (by decide) s35a251u0

theorem row35a250n2 : Block 35 250 2 :=
  @merge 35 250 1 1 row35a250n1 row35a251n1

theorem row35a249n3 : Block 35 249 3 :=
  @merge 35 249 1 2 row35a249n1 row35a250n2

theorem row35a246n6 : Block 35 246 6 :=
  @merge 35 246 3 3 row35a246n3 row35a249n3

theorem row35a240n12 : Block 35 240 12 :=
  @merge 35 240 6 6 row35a240n6 row35a246n6

theorem s35a252u15 : After 35 252 15 19 :=
  after_end 252 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a252u15)

theorem s35a252u7 : After 35 252 7 27 :=
  after_step 252 7 19 7 (by decide) (by decide) (Light.liftEarly Light.cs35a252u7) s35a252u15

theorem s35a252u0 : After 35 252 0 34 :=
  after_step 252 0 27 6 (by decide) (by decide) (Light.liftEarly Light.cs35a252u0) s35a252u7

theorem row35a252n1 : Block 35 252 1 :=
  after_row 252 34 (by decide) s35a252u0

theorem s35a253u14 : After 35 253 14 20 :=
  after_end 253 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a253u14)

theorem s35a253u6 : After 35 253 6 28 :=
  after_step 253 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a253u6) s35a253u14

theorem s35a253u0 : After 35 253 0 34 :=
  after_step 253 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a253u0) s35a253u6

theorem row35a253n1 : Block 35 253 1 :=
  after_row 253 34 (by decide) s35a253u0

theorem s35a254u14 : After 35 254 14 20 :=
  after_end 254 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a254u14)

theorem s35a254u6 : After 35 254 6 28 :=
  after_step 254 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a254u6) s35a254u14

theorem s35a254u0 : After 35 254 0 34 :=
  after_step 254 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a254u0) s35a254u6

theorem row35a254n1 : Block 35 254 1 :=
  after_row 254 34 (by decide) s35a254u0

theorem row35a253n2 : Block 35 253 2 :=
  @merge 35 253 1 1 row35a253n1 row35a254n1

theorem row35a252n3 : Block 35 252 3 :=
  @merge 35 252 1 2 row35a252n1 row35a253n2

theorem s35a255u14 : After 35 255 14 20 :=
  after_end 255 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a255u14)

theorem s35a255u6 : After 35 255 6 28 :=
  after_step 255 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a255u6) s35a255u14

theorem s35a255u0 : After 35 255 0 34 :=
  after_step 255 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a255u0) s35a255u6

theorem row35a255n1 : Block 35 255 1 :=
  after_row 255 34 (by decide) s35a255u0

theorem s35a256u14 : After 35 256 14 20 :=
  after_end 256 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a256u14)

theorem s35a256u6 : After 35 256 6 28 :=
  after_step 256 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a256u6) s35a256u14

theorem s35a256u0 : After 35 256 0 34 :=
  after_step 256 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a256u0) s35a256u6

theorem row35a256n1 : Block 35 256 1 :=
  after_row 256 34 (by decide) s35a256u0

theorem s35a257u14 : After 35 257 14 20 :=
  after_end 257 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a257u14)

theorem s35a257u6 : After 35 257 6 28 :=
  after_step 257 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a257u6) s35a257u14

theorem s35a257u0 : After 35 257 0 34 :=
  after_step 257 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a257u0) s35a257u6

theorem row35a257n1 : Block 35 257 1 :=
  after_row 257 34 (by decide) s35a257u0

theorem row35a256n2 : Block 35 256 2 :=
  @merge 35 256 1 1 row35a256n1 row35a257n1

theorem row35a255n3 : Block 35 255 3 :=
  @merge 35 255 1 2 row35a255n1 row35a256n2

theorem row35a252n6 : Block 35 252 6 :=
  @merge 35 252 3 3 row35a252n3 row35a255n3

theorem s35a258u14 : After 35 258 14 20 :=
  after_end 258 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a258u14)

theorem s35a258u6 : After 35 258 6 28 :=
  after_step 258 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a258u6) s35a258u14

theorem s35a258u0 : After 35 258 0 34 :=
  after_step 258 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a258u0) s35a258u6

theorem row35a258n1 : Block 35 258 1 :=
  after_row 258 34 (by decide) s35a258u0

theorem s35a259u14 : After 35 259 14 20 :=
  after_end 259 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a259u14)

theorem s35a259u6 : After 35 259 6 28 :=
  after_step 259 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a259u6) s35a259u14

theorem s35a259u0 : After 35 259 0 34 :=
  after_step 259 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a259u0) s35a259u6

theorem row35a259n1 : Block 35 259 1 :=
  after_row 259 34 (by decide) s35a259u0

theorem s35a260u14 : After 35 260 14 20 :=
  after_end 260 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a260u14)

theorem s35a260u6 : After 35 260 6 28 :=
  after_step 260 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a260u6) s35a260u14

theorem s35a260u0 : After 35 260 0 34 :=
  after_step 260 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a260u0) s35a260u6

theorem row35a260n1 : Block 35 260 1 :=
  after_row 260 34 (by decide) s35a260u0

theorem row35a259n2 : Block 35 259 2 :=
  @merge 35 259 1 1 row35a259n1 row35a260n1

theorem row35a258n3 : Block 35 258 3 :=
  @merge 35 258 1 2 row35a258n1 row35a259n2

theorem s35a261u14 : After 35 261 14 20 :=
  after_end 261 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a261u14)

theorem s35a261u6 : After 35 261 6 28 :=
  after_step 261 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a261u6) s35a261u14

theorem s35a261u0 : After 35 261 0 34 :=
  after_step 261 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a261u0) s35a261u6

theorem row35a261n1 : Block 35 261 1 :=
  after_row 261 34 (by decide) s35a261u0

theorem s35a262u14 : After 35 262 14 20 :=
  after_end 262 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a262u14)

theorem s35a262u6 : After 35 262 6 28 :=
  after_step 262 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a262u6) s35a262u14

theorem s35a262u0 : After 35 262 0 34 :=
  after_step 262 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a262u0) s35a262u6

theorem row35a262n1 : Block 35 262 1 :=
  after_row 262 34 (by decide) s35a262u0

theorem s35a263u14 : After 35 263 14 20 :=
  after_end 263 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a263u14)

theorem s35a263u6 : After 35 263 6 28 :=
  after_step 263 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a263u6) s35a263u14

theorem s35a263u0 : After 35 263 0 34 :=
  after_step 263 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a263u0) s35a263u6

theorem row35a263n1 : Block 35 263 1 :=
  after_row 263 34 (by decide) s35a263u0

theorem row35a262n2 : Block 35 262 2 :=
  @merge 35 262 1 1 row35a262n1 row35a263n1

theorem row35a261n3 : Block 35 261 3 :=
  @merge 35 261 1 2 row35a261n1 row35a262n2

theorem row35a258n6 : Block 35 258 6 :=
  @merge 35 258 3 3 row35a258n3 row35a261n3

theorem row35a252n12 : Block 35 252 12 :=
  @merge 35 252 6 6 row35a252n6 row35a258n6

theorem row35a240n24 : Block 35 240 24 :=
  @merge 35 240 12 12 row35a240n12 row35a252n12

theorem s35a264u14 : After 35 264 14 20 :=
  after_end 264 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a264u14)

theorem s35a264u6 : After 35 264 6 28 :=
  after_step 264 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a264u6) s35a264u14

theorem s35a264u0 : After 35 264 0 34 :=
  after_step 264 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a264u0) s35a264u6

theorem row35a264n1 : Block 35 264 1 :=
  after_row 264 34 (by decide) s35a264u0

theorem s35a265u14 : After 35 265 14 20 :=
  after_end 265 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a265u14)

theorem s35a265u6 : After 35 265 6 28 :=
  after_step 265 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a265u6) s35a265u14

theorem s35a265u0 : After 35 265 0 34 :=
  after_step 265 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a265u0) s35a265u6

theorem row35a265n1 : Block 35 265 1 :=
  after_row 265 34 (by decide) s35a265u0

theorem s35a266u14 : After 35 266 14 20 :=
  after_end 266 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a266u14)

theorem s35a266u6 : After 35 266 6 28 :=
  after_step 266 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a266u6) s35a266u14

theorem s35a266u0 : After 35 266 0 34 :=
  after_step 266 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a266u0) s35a266u6

theorem row35a266n1 : Block 35 266 1 :=
  after_row 266 34 (by decide) s35a266u0

theorem row35a265n2 : Block 35 265 2 :=
  @merge 35 265 1 1 row35a265n1 row35a266n1

theorem row35a264n3 : Block 35 264 3 :=
  @merge 35 264 1 2 row35a264n1 row35a265n2

theorem s35a267u14 : After 35 267 14 20 :=
  after_end 267 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a267u14)

theorem s35a267u6 : After 35 267 6 28 :=
  after_step 267 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a267u6) s35a267u14

theorem s35a267u0 : After 35 267 0 34 :=
  after_step 267 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a267u0) s35a267u6

theorem row35a267n1 : Block 35 267 1 :=
  after_row 267 34 (by decide) s35a267u0

theorem s35a268u14 : After 35 268 14 20 :=
  after_end 268 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a268u14)

theorem s35a268u6 : After 35 268 6 28 :=
  after_step 268 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a268u6) s35a268u14

theorem s35a268u0 : After 35 268 0 34 :=
  after_step 268 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a268u0) s35a268u6

theorem row35a268n1 : Block 35 268 1 :=
  after_row 268 34 (by decide) s35a268u0

theorem s35a269u14 : After 35 269 14 20 :=
  after_end 269 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a269u14)

theorem s35a269u6 : After 35 269 6 28 :=
  after_step 269 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a269u6) s35a269u14

theorem s35a269u0 : After 35 269 0 34 :=
  after_step 269 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a269u0) s35a269u6

theorem row35a269n1 : Block 35 269 1 :=
  after_row 269 34 (by decide) s35a269u0

theorem row35a268n2 : Block 35 268 2 :=
  @merge 35 268 1 1 row35a268n1 row35a269n1

theorem row35a267n3 : Block 35 267 3 :=
  @merge 35 267 1 2 row35a267n1 row35a268n2

theorem row35a264n6 : Block 35 264 6 :=
  @merge 35 264 3 3 row35a264n3 row35a267n3

theorem s35a270u14 : After 35 270 14 20 :=
  after_end 270 14 20 (by decide) (by decide) (Light.liftFew Light.cs35a270u14)

theorem s35a270u6 : After 35 270 6 28 :=
  after_step 270 6 20 7 (by decide) (by decide) (Light.liftEarly Light.cs35a270u6) s35a270u14

theorem s35a270u0 : After 35 270 0 34 :=
  after_step 270 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a270u0) s35a270u6

theorem row35a270n1 : Block 35 270 1 :=
  after_row 270 34 (by decide) s35a270u0

theorem s35a271u13 : After 35 271 13 21 :=
  after_end 271 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a271u13)

theorem s35a271u6 : After 35 271 6 28 :=
  after_step 271 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a271u6) s35a271u13

theorem s35a271u0 : After 35 271 0 34 :=
  after_step 271 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a271u0) s35a271u6

theorem row35a271n1 : Block 35 271 1 :=
  after_row 271 34 (by decide) s35a271u0

theorem s35a272u13 : After 35 272 13 21 :=
  after_end 272 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a272u13)

theorem s35a272u6 : After 35 272 6 28 :=
  after_step 272 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a272u6) s35a272u13

theorem s35a272u0 : After 35 272 0 34 :=
  after_step 272 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a272u0) s35a272u6

theorem row35a272n1 : Block 35 272 1 :=
  after_row 272 34 (by decide) s35a272u0

theorem row35a271n2 : Block 35 271 2 :=
  @merge 35 271 1 1 row35a271n1 row35a272n1

theorem row35a270n3 : Block 35 270 3 :=
  @merge 35 270 1 2 row35a270n1 row35a271n2

theorem s35a273u13 : After 35 273 13 21 :=
  after_end 273 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a273u13)

theorem s35a273u6 : After 35 273 6 28 :=
  after_step 273 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a273u6) s35a273u13

theorem s35a273u0 : After 35 273 0 34 :=
  after_step 273 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a273u0) s35a273u6

theorem row35a273n1 : Block 35 273 1 :=
  after_row 273 34 (by decide) s35a273u0

theorem s35a274u13 : After 35 274 13 21 :=
  after_end 274 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a274u13)

theorem s35a274u6 : After 35 274 6 28 :=
  after_step 274 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a274u6) s35a274u13

theorem s35a274u0 : After 35 274 0 34 :=
  after_step 274 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a274u0) s35a274u6

theorem row35a274n1 : Block 35 274 1 :=
  after_row 274 34 (by decide) s35a274u0

theorem s35a275u13 : After 35 275 13 21 :=
  after_end 275 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a275u13)

theorem s35a275u6 : After 35 275 6 28 :=
  after_step 275 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a275u6) s35a275u13

theorem s35a275u0 : After 35 275 0 34 :=
  after_step 275 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a275u0) s35a275u6

theorem row35a275n1 : Block 35 275 1 :=
  after_row 275 34 (by decide) s35a275u0

theorem row35a274n2 : Block 35 274 2 :=
  @merge 35 274 1 1 row35a274n1 row35a275n1

theorem row35a273n3 : Block 35 273 3 :=
  @merge 35 273 1 2 row35a273n1 row35a274n2

theorem row35a270n6 : Block 35 270 6 :=
  @merge 35 270 3 3 row35a270n3 row35a273n3

theorem row35a264n12 : Block 35 264 12 :=
  @merge 35 264 6 6 row35a264n6 row35a270n6

theorem s35a276u13 : After 35 276 13 21 :=
  after_end 276 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a276u13)

theorem s35a276u6 : After 35 276 6 28 :=
  after_step 276 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a276u6) s35a276u13

theorem s35a276u0 : After 35 276 0 34 :=
  after_step 276 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a276u0) s35a276u6

theorem row35a276n1 : Block 35 276 1 :=
  after_row 276 34 (by decide) s35a276u0

theorem s35a277u13 : After 35 277 13 21 :=
  after_end 277 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a277u13)

theorem s35a277u6 : After 35 277 6 28 :=
  after_step 277 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a277u6) s35a277u13

theorem s35a277u0 : After 35 277 0 34 :=
  after_step 277 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a277u0) s35a277u6

theorem row35a277n1 : Block 35 277 1 :=
  after_row 277 34 (by decide) s35a277u0

theorem s35a278u13 : After 35 278 13 21 :=
  after_end 278 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a278u13)

theorem s35a278u6 : After 35 278 6 28 :=
  after_step 278 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a278u6) s35a278u13

theorem s35a278u0 : After 35 278 0 34 :=
  after_step 278 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a278u0) s35a278u6

theorem row35a278n1 : Block 35 278 1 :=
  after_row 278 34 (by decide) s35a278u0

theorem row35a277n2 : Block 35 277 2 :=
  @merge 35 277 1 1 row35a277n1 row35a278n1

theorem row35a276n3 : Block 35 276 3 :=
  @merge 35 276 1 2 row35a276n1 row35a277n2

theorem s35a279u13 : After 35 279 13 21 :=
  after_end 279 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a279u13)

theorem s35a279u6 : After 35 279 6 28 :=
  after_step 279 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a279u6) s35a279u13

theorem s35a279u0 : After 35 279 0 34 :=
  after_step 279 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a279u0) s35a279u6

theorem row35a279n1 : Block 35 279 1 :=
  after_row 279 34 (by decide) s35a279u0

theorem s35a280u13 : After 35 280 13 21 :=
  after_end 280 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a280u13)

theorem s35a280u6 : After 35 280 6 28 :=
  after_step 280 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a280u6) s35a280u13

theorem s35a280u0 : After 35 280 0 34 :=
  after_step 280 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a280u0) s35a280u6

theorem row35a280n1 : Block 35 280 1 :=
  after_row 280 34 (by decide) s35a280u0

theorem s35a281u13 : After 35 281 13 21 :=
  after_end 281 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a281u13)

theorem s35a281u6 : After 35 281 6 28 :=
  after_step 281 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a281u6) s35a281u13

theorem s35a281u0 : After 35 281 0 34 :=
  after_step 281 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a281u0) s35a281u6

theorem row35a281n1 : Block 35 281 1 :=
  after_row 281 34 (by decide) s35a281u0

theorem row35a280n2 : Block 35 280 2 :=
  @merge 35 280 1 1 row35a280n1 row35a281n1

theorem row35a279n3 : Block 35 279 3 :=
  @merge 35 279 1 2 row35a279n1 row35a280n2

theorem row35a276n6 : Block 35 276 6 :=
  @merge 35 276 3 3 row35a276n3 row35a279n3

theorem s35a282u13 : After 35 282 13 21 :=
  after_end 282 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a282u13)

theorem s35a282u6 : After 35 282 6 28 :=
  after_step 282 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a282u6) s35a282u13

theorem s35a282u0 : After 35 282 0 34 :=
  after_step 282 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a282u0) s35a282u6

theorem row35a282n1 : Block 35 282 1 :=
  after_row 282 34 (by decide) s35a282u0

theorem s35a283u13 : After 35 283 13 21 :=
  after_end 283 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a283u13)

theorem s35a283u6 : After 35 283 6 28 :=
  after_step 283 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a283u6) s35a283u13

theorem s35a283u0 : After 35 283 0 34 :=
  after_step 283 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a283u0) s35a283u6

theorem row35a283n1 : Block 35 283 1 :=
  after_row 283 34 (by decide) s35a283u0

theorem s35a284u13 : After 35 284 13 21 :=
  after_end 284 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a284u13)

theorem s35a284u6 : After 35 284 6 28 :=
  after_step 284 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a284u6) s35a284u13

theorem s35a284u0 : After 35 284 0 34 :=
  after_step 284 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a284u0) s35a284u6

theorem row35a284n1 : Block 35 284 1 :=
  after_row 284 34 (by decide) s35a284u0

theorem row35a283n2 : Block 35 283 2 :=
  @merge 35 283 1 1 row35a283n1 row35a284n1

theorem row35a282n3 : Block 35 282 3 :=
  @merge 35 282 1 2 row35a282n1 row35a283n2

theorem s35a285u13 : After 35 285 13 21 :=
  after_end 285 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a285u13)

theorem s35a285u6 : After 35 285 6 28 :=
  after_step 285 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a285u6) s35a285u13

theorem s35a285u0 : After 35 285 0 34 :=
  after_step 285 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a285u0) s35a285u6

theorem row35a285n1 : Block 35 285 1 :=
  after_row 285 34 (by decide) s35a285u0

theorem s35a286u13 : After 35 286 13 21 :=
  after_end 286 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a286u13)

theorem s35a286u6 : After 35 286 6 28 :=
  after_step 286 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a286u6) s35a286u13

theorem s35a286u0 : After 35 286 0 34 :=
  after_step 286 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a286u0) s35a286u6

theorem row35a286n1 : Block 35 286 1 :=
  after_row 286 34 (by decide) s35a286u0

theorem s35a287u13 : After 35 287 13 21 :=
  after_end 287 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a287u13)

theorem s35a287u6 : After 35 287 6 28 :=
  after_step 287 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a287u6) s35a287u13

theorem s35a287u0 : After 35 287 0 34 :=
  after_step 287 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a287u0) s35a287u6

theorem row35a287n1 : Block 35 287 1 :=
  after_row 287 34 (by decide) s35a287u0

theorem row35a286n2 : Block 35 286 2 :=
  @merge 35 286 1 1 row35a286n1 row35a287n1

theorem row35a285n3 : Block 35 285 3 :=
  @merge 35 285 1 2 row35a285n1 row35a286n2

theorem row35a282n6 : Block 35 282 6 :=
  @merge 35 282 3 3 row35a282n3 row35a285n3

theorem row35a276n12 : Block 35 276 12 :=
  @merge 35 276 6 6 row35a276n6 row35a282n6

theorem row35a264n24 : Block 35 264 24 :=
  @merge 35 264 12 12 row35a264n12 row35a276n12

theorem s35a288u13 : After 35 288 13 21 :=
  after_end 288 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a288u13)

theorem s35a288u6 : After 35 288 6 28 :=
  after_step 288 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a288u6) s35a288u13

theorem s35a288u0 : After 35 288 0 34 :=
  after_step 288 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a288u0) s35a288u6

theorem row35a288n1 : Block 35 288 1 :=
  after_row 288 34 (by decide) s35a288u0

theorem s35a289u13 : After 35 289 13 21 :=
  after_end 289 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a289u13)

theorem s35a289u6 : After 35 289 6 28 :=
  after_step 289 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a289u6) s35a289u13

theorem s35a289u0 : After 35 289 0 34 :=
  after_step 289 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a289u0) s35a289u6

theorem row35a289n1 : Block 35 289 1 :=
  after_row 289 34 (by decide) s35a289u0

theorem s35a290u13 : After 35 290 13 21 :=
  after_end 290 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a290u13)

theorem s35a290u6 : After 35 290 6 28 :=
  after_step 290 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a290u6) s35a290u13

theorem s35a290u0 : After 35 290 0 34 :=
  after_step 290 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a290u0) s35a290u6

theorem row35a290n1 : Block 35 290 1 :=
  after_row 290 34 (by decide) s35a290u0

theorem row35a289n2 : Block 35 289 2 :=
  @merge 35 289 1 1 row35a289n1 row35a290n1

theorem row35a288n3 : Block 35 288 3 :=
  @merge 35 288 1 2 row35a288n1 row35a289n2

theorem s35a291u13 : After 35 291 13 21 :=
  after_end 291 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a291u13)

theorem s35a291u6 : After 35 291 6 28 :=
  after_step 291 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a291u6) s35a291u13

theorem s35a291u0 : After 35 291 0 34 :=
  after_step 291 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a291u0) s35a291u6

theorem row35a291n1 : Block 35 291 1 :=
  after_row 291 34 (by decide) s35a291u0

theorem s35a292u13 : After 35 292 13 21 :=
  after_end 292 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a292u13)

theorem s35a292u6 : After 35 292 6 28 :=
  after_step 292 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a292u6) s35a292u13

theorem s35a292u0 : After 35 292 0 34 :=
  after_step 292 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a292u0) s35a292u6

theorem row35a292n1 : Block 35 292 1 :=
  after_row 292 34 (by decide) s35a292u0

theorem s35a293u13 : After 35 293 13 21 :=
  after_end 293 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a293u13)

theorem s35a293u6 : After 35 293 6 28 :=
  after_step 293 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a293u6) s35a293u13

theorem s35a293u0 : After 35 293 0 34 :=
  after_step 293 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a293u0) s35a293u6

theorem row35a293n1 : Block 35 293 1 :=
  after_row 293 34 (by decide) s35a293u0

theorem row35a292n2 : Block 35 292 2 :=
  @merge 35 292 1 1 row35a292n1 row35a293n1

theorem row35a291n3 : Block 35 291 3 :=
  @merge 35 291 1 2 row35a291n1 row35a292n2

theorem row35a288n6 : Block 35 288 6 :=
  @merge 35 288 3 3 row35a288n3 row35a291n3

theorem s35a294u13 : After 35 294 13 21 :=
  after_end 294 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a294u13)

theorem s35a294u6 : After 35 294 6 28 :=
  after_step 294 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a294u6) s35a294u13

theorem s35a294u0 : After 35 294 0 34 :=
  after_step 294 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a294u0) s35a294u6

theorem row35a294n1 : Block 35 294 1 :=
  after_row 294 34 (by decide) s35a294u0

theorem s35a295u13 : After 35 295 13 21 :=
  after_end 295 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a295u13)

theorem s35a295u6 : After 35 295 6 28 :=
  after_step 295 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a295u6) s35a295u13

theorem s35a295u0 : After 35 295 0 34 :=
  after_step 295 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a295u0) s35a295u6

theorem row35a295n1 : Block 35 295 1 :=
  after_row 295 34 (by decide) s35a295u0

theorem s35a296u13 : After 35 296 13 21 :=
  after_end 296 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a296u13)

theorem s35a296u6 : After 35 296 6 28 :=
  after_step 296 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a296u6) s35a296u13

theorem s35a296u0 : After 35 296 0 34 :=
  after_step 296 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a296u0) s35a296u6

theorem row35a296n1 : Block 35 296 1 :=
  after_row 296 34 (by decide) s35a296u0

theorem row35a295n2 : Block 35 295 2 :=
  @merge 35 295 1 1 row35a295n1 row35a296n1

theorem row35a294n3 : Block 35 294 3 :=
  @merge 35 294 1 2 row35a294n1 row35a295n2

theorem s35a297u13 : After 35 297 13 21 :=
  after_end 297 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a297u13)

theorem s35a297u6 : After 35 297 6 28 :=
  after_step 297 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a297u6) s35a297u13

theorem s35a297u0 : After 35 297 0 34 :=
  after_step 297 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a297u0) s35a297u6

theorem row35a297n1 : Block 35 297 1 :=
  after_row 297 34 (by decide) s35a297u0

theorem s35a298u13 : After 35 298 13 21 :=
  after_end 298 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a298u13)

theorem s35a298u6 : After 35 298 6 28 :=
  after_step 298 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a298u6) s35a298u13

theorem s35a298u0 : After 35 298 0 34 :=
  after_step 298 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a298u0) s35a298u6

theorem row35a298n1 : Block 35 298 1 :=
  after_row 298 34 (by decide) s35a298u0

theorem s35a299u13 : After 35 299 13 21 :=
  after_end 299 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a299u13)

theorem s35a299u6 : After 35 299 6 28 :=
  after_step 299 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a299u6) s35a299u13

theorem s35a299u0 : After 35 299 0 34 :=
  after_step 299 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a299u0) s35a299u6

theorem row35a299n1 : Block 35 299 1 :=
  after_row 299 34 (by decide) s35a299u0

theorem row35a298n2 : Block 35 298 2 :=
  @merge 35 298 1 1 row35a298n1 row35a299n1

theorem row35a297n3 : Block 35 297 3 :=
  @merge 35 297 1 2 row35a297n1 row35a298n2

theorem row35a294n6 : Block 35 294 6 :=
  @merge 35 294 3 3 row35a294n3 row35a297n3

theorem row35a288n12 : Block 35 288 12 :=
  @merge 35 288 6 6 row35a288n6 row35a294n6

theorem s35a300u13 : After 35 300 13 21 :=
  after_end 300 13 21 (by decide) (by decide) (Light.liftFew Light.cs35a300u13)

theorem s35a300u6 : After 35 300 6 28 :=
  after_step 300 6 21 6 (by decide) (by decide) (Light.liftEarly Light.cs35a300u6) s35a300u13

theorem s35a300u0 : After 35 300 0 34 :=
  after_step 300 0 28 5 (by decide) (by decide) (Light.liftEarly Light.cs35a300u0) s35a300u6

theorem row35a300n1 : Block 35 300 1 :=
  after_row 300 34 (by decide) s35a300u0

theorem s35a301u12 : After 35 301 12 22 :=
  after_end 301 12 22 (by decide) (by decide) (Light.liftFew Light.cs35a301u12)

theorem s35a301u5 : After 35 301 5 29 :=
  after_step 301 5 22 6 (by decide) (by decide) (Light.liftEarly Light.cs35a301u5) s35a301u12

theorem s35a301u0 : After 35 301 0 34 :=
  after_step 301 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a301u0) s35a301u5

theorem row35a301n1 : Block 35 301 1 :=
  after_row 301 34 (by decide) s35a301u0

theorem s35a302u11 : After 35 302 11 23 :=
  after_end 302 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a302u11)

theorem s35a302u5 : After 35 302 5 29 :=
  after_step 302 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a302u5) s35a302u11

theorem s35a302u0 : After 35 302 0 34 :=
  after_step 302 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a302u0) s35a302u5

theorem row35a302n1 : Block 35 302 1 :=
  after_row 302 34 (by decide) s35a302u0

theorem row35a301n2 : Block 35 301 2 :=
  @merge 35 301 1 1 row35a301n1 row35a302n1

theorem row35a300n3 : Block 35 300 3 :=
  @merge 35 300 1 2 row35a300n1 row35a301n2

theorem s35a303u11 : After 35 303 11 23 :=
  after_end 303 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a303u11)

theorem s35a303u5 : After 35 303 5 29 :=
  after_step 303 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a303u5) s35a303u11

theorem s35a303u0 : After 35 303 0 34 :=
  after_step 303 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a303u0) s35a303u5

theorem row35a303n1 : Block 35 303 1 :=
  after_row 303 34 (by decide) s35a303u0

theorem s35a304u11 : After 35 304 11 23 :=
  after_end 304 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a304u11)

theorem s35a304u5 : After 35 304 5 29 :=
  after_step 304 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a304u5) s35a304u11

theorem s35a304u0 : After 35 304 0 34 :=
  after_step 304 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a304u0) s35a304u5

theorem row35a304n1 : Block 35 304 1 :=
  after_row 304 34 (by decide) s35a304u0

theorem s35a305u11 : After 35 305 11 23 :=
  after_end 305 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a305u11)

theorem s35a305u5 : After 35 305 5 29 :=
  after_step 305 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a305u5) s35a305u11

theorem s35a305u0 : After 35 305 0 34 :=
  after_step 305 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a305u0) s35a305u5

theorem row35a305n1 : Block 35 305 1 :=
  after_row 305 34 (by decide) s35a305u0

theorem row35a304n2 : Block 35 304 2 :=
  @merge 35 304 1 1 row35a304n1 row35a305n1

theorem row35a303n3 : Block 35 303 3 :=
  @merge 35 303 1 2 row35a303n1 row35a304n2

theorem row35a300n6 : Block 35 300 6 :=
  @merge 35 300 3 3 row35a300n3 row35a303n3

theorem s35a306u11 : After 35 306 11 23 :=
  after_end 306 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a306u11)

theorem s35a306u5 : After 35 306 5 29 :=
  after_step 306 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a306u5) s35a306u11

theorem s35a306u0 : After 35 306 0 34 :=
  after_step 306 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a306u0) s35a306u5

theorem row35a306n1 : Block 35 306 1 :=
  after_row 306 34 (by decide) s35a306u0

theorem s35a307u11 : After 35 307 11 23 :=
  after_end 307 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a307u11)

theorem s35a307u5 : After 35 307 5 29 :=
  after_step 307 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a307u5) s35a307u11

theorem s35a307u0 : After 35 307 0 34 :=
  after_step 307 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a307u0) s35a307u5

theorem row35a307n1 : Block 35 307 1 :=
  after_row 307 34 (by decide) s35a307u0

theorem s35a308u11 : After 35 308 11 23 :=
  after_end 308 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a308u11)

theorem s35a308u5 : After 35 308 5 29 :=
  after_step 308 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a308u5) s35a308u11

theorem s35a308u0 : After 35 308 0 34 :=
  after_step 308 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a308u0) s35a308u5

theorem row35a308n1 : Block 35 308 1 :=
  after_row 308 34 (by decide) s35a308u0

theorem row35a307n2 : Block 35 307 2 :=
  @merge 35 307 1 1 row35a307n1 row35a308n1

theorem row35a306n3 : Block 35 306 3 :=
  @merge 35 306 1 2 row35a306n1 row35a307n2

theorem s35a309u11 : After 35 309 11 23 :=
  after_end 309 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a309u11)

theorem s35a309u5 : After 35 309 5 29 :=
  after_step 309 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a309u5) s35a309u11

theorem s35a309u0 : After 35 309 0 34 :=
  after_step 309 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a309u0) s35a309u5

theorem row35a309n1 : Block 35 309 1 :=
  after_row 309 34 (by decide) s35a309u0

theorem s35a310u11 : After 35 310 11 23 :=
  after_end 310 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a310u11)

theorem s35a310u5 : After 35 310 5 29 :=
  after_step 310 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a310u5) s35a310u11

theorem s35a310u0 : After 35 310 0 34 :=
  after_step 310 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a310u0) s35a310u5

theorem row35a310n1 : Block 35 310 1 :=
  after_row 310 34 (by decide) s35a310u0

theorem s35a311u11 : After 35 311 11 23 :=
  after_end 311 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a311u11)

theorem s35a311u5 : After 35 311 5 29 :=
  after_step 311 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a311u5) s35a311u11

theorem s35a311u0 : After 35 311 0 34 :=
  after_step 311 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a311u0) s35a311u5

theorem row35a311n1 : Block 35 311 1 :=
  after_row 311 34 (by decide) s35a311u0

theorem row35a310n2 : Block 35 310 2 :=
  @merge 35 310 1 1 row35a310n1 row35a311n1

theorem row35a309n3 : Block 35 309 3 :=
  @merge 35 309 1 2 row35a309n1 row35a310n2

theorem row35a306n6 : Block 35 306 6 :=
  @merge 35 306 3 3 row35a306n3 row35a309n3

theorem row35a300n12 : Block 35 300 12 :=
  @merge 35 300 6 6 row35a300n6 row35a306n6

theorem row35a288n24 : Block 35 288 24 :=
  @merge 35 288 12 12 row35a288n12 row35a300n12

theorem s35a312u11 : After 35 312 11 23 :=
  after_end 312 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a312u11)

theorem s35a312u5 : After 35 312 5 29 :=
  after_step 312 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a312u5) s35a312u11

theorem s35a312u0 : After 35 312 0 34 :=
  after_step 312 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a312u0) s35a312u5

theorem row35a312n1 : Block 35 312 1 :=
  after_row 312 34 (by decide) s35a312u0

theorem s35a313u11 : After 35 313 11 23 :=
  after_end 313 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a313u11)

theorem s35a313u5 : After 35 313 5 29 :=
  after_step 313 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a313u5) s35a313u11

theorem s35a313u0 : After 35 313 0 34 :=
  after_step 313 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a313u0) s35a313u5

theorem row35a313n1 : Block 35 313 1 :=
  after_row 313 34 (by decide) s35a313u0

theorem s35a314u11 : After 35 314 11 23 :=
  after_end 314 11 23 (by decide) (by decide) (Light.liftFew Light.cs35a314u11)

theorem s35a314u5 : After 35 314 5 29 :=
  after_step 314 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a314u5) s35a314u11

theorem s35a314u0 : After 35 314 0 34 :=
  after_step 314 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a314u0) s35a314u5

theorem row35a314n1 : Block 35 314 1 :=
  after_row 314 34 (by decide) s35a314u0

theorem row35a313n2 : Block 35 313 2 :=
  @merge 35 313 1 1 row35a313n1 row35a314n1

theorem row35a312n3 : Block 35 312 3 :=
  @merge 35 312 1 2 row35a312n1 row35a313n2

theorem s35a315u19 : After 35 315 19 15 :=
  after_end 315 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a315u19)

theorem s35a315u11 : After 35 315 11 23 :=
  after_step 315 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a315u11) s35a315u19

theorem s35a315u5 : After 35 315 5 29 :=
  after_step 315 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a315u5) s35a315u11

theorem s35a315u0 : After 35 315 0 34 :=
  after_step 315 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a315u0) s35a315u5

theorem row35a315n1 : Block 35 315 1 :=
  after_row 315 34 (by decide) s35a315u0

theorem s35a316u19 : After 35 316 19 15 :=
  after_end 316 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a316u19)

theorem s35a316u11 : After 35 316 11 23 :=
  after_step 316 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a316u11) s35a316u19

theorem s35a316u5 : After 35 316 5 29 :=
  after_step 316 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a316u5) s35a316u11

theorem s35a316u0 : After 35 316 0 34 :=
  after_step 316 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a316u0) s35a316u5

theorem row35a316n1 : Block 35 316 1 :=
  after_row 316 34 (by decide) s35a316u0

theorem s35a317u19 : After 35 317 19 15 :=
  after_end 317 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a317u19)

theorem s35a317u11 : After 35 317 11 23 :=
  after_step 317 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a317u11) s35a317u19

theorem s35a317u5 : After 35 317 5 29 :=
  after_step 317 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a317u5) s35a317u11

theorem s35a317u0 : After 35 317 0 34 :=
  after_step 317 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a317u0) s35a317u5

theorem row35a317n1 : Block 35 317 1 :=
  after_row 317 34 (by decide) s35a317u0

theorem row35a316n2 : Block 35 316 2 :=
  @merge 35 316 1 1 row35a316n1 row35a317n1

theorem row35a315n3 : Block 35 315 3 :=
  @merge 35 315 1 2 row35a315n1 row35a316n2

theorem row35a312n6 : Block 35 312 6 :=
  @merge 35 312 3 3 row35a312n3 row35a315n3

theorem s35a318u19 : After 35 318 19 15 :=
  after_end 318 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a318u19)

theorem s35a318u11 : After 35 318 11 23 :=
  after_step 318 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a318u11) s35a318u19

theorem s35a318u5 : After 35 318 5 29 :=
  after_step 318 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a318u5) s35a318u11

theorem s35a318u0 : After 35 318 0 34 :=
  after_step 318 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a318u0) s35a318u5

theorem row35a318n1 : Block 35 318 1 :=
  after_row 318 34 (by decide) s35a318u0

theorem s35a319u19 : After 35 319 19 15 :=
  after_end 319 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a319u19)

theorem s35a319u11 : After 35 319 11 23 :=
  after_step 319 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a319u11) s35a319u19

theorem s35a319u5 : After 35 319 5 29 :=
  after_step 319 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a319u5) s35a319u11

theorem s35a319u0 : After 35 319 0 34 :=
  after_step 319 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a319u0) s35a319u5

theorem row35a319n1 : Block 35 319 1 :=
  after_row 319 34 (by decide) s35a319u0

theorem s35a320u19 : After 35 320 19 15 :=
  after_end 320 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a320u19)

theorem s35a320u11 : After 35 320 11 23 :=
  after_step 320 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a320u11) s35a320u19

theorem s35a320u5 : After 35 320 5 29 :=
  after_step 320 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a320u5) s35a320u11

theorem s35a320u0 : After 35 320 0 34 :=
  after_step 320 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a320u0) s35a320u5

theorem row35a320n1 : Block 35 320 1 :=
  after_row 320 34 (by decide) s35a320u0

theorem row35a319n2 : Block 35 319 2 :=
  @merge 35 319 1 1 row35a319n1 row35a320n1

theorem row35a318n3 : Block 35 318 3 :=
  @merge 35 318 1 2 row35a318n1 row35a319n2

theorem s35a321u19 : After 35 321 19 15 :=
  after_end 321 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a321u19)

theorem s35a321u11 : After 35 321 11 23 :=
  after_step 321 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a321u11) s35a321u19

theorem s35a321u5 : After 35 321 5 29 :=
  after_step 321 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a321u5) s35a321u11

theorem s35a321u0 : After 35 321 0 34 :=
  after_step 321 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a321u0) s35a321u5

theorem row35a321n1 : Block 35 321 1 :=
  after_row 321 34 (by decide) s35a321u0

theorem s35a322u19 : After 35 322 19 15 :=
  after_end 322 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a322u19)

theorem s35a322u11 : After 35 322 11 23 :=
  after_step 322 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a322u11) s35a322u19

theorem s35a322u5 : After 35 322 5 29 :=
  after_step 322 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a322u5) s35a322u11

theorem s35a322u0 : After 35 322 0 34 :=
  after_step 322 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a322u0) s35a322u5

theorem row35a322n1 : Block 35 322 1 :=
  after_row 322 34 (by decide) s35a322u0

theorem s35a323u19 : After 35 323 19 15 :=
  after_end 323 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a323u19)

theorem s35a323u11 : After 35 323 11 23 :=
  after_step 323 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a323u11) s35a323u19

theorem s35a323u5 : After 35 323 5 29 :=
  after_step 323 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a323u5) s35a323u11

theorem s35a323u0 : After 35 323 0 34 :=
  after_step 323 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a323u0) s35a323u5

theorem row35a323n1 : Block 35 323 1 :=
  after_row 323 34 (by decide) s35a323u0

theorem row35a322n2 : Block 35 322 2 :=
  @merge 35 322 1 1 row35a322n1 row35a323n1

theorem row35a321n3 : Block 35 321 3 :=
  @merge 35 321 1 2 row35a321n1 row35a322n2

theorem row35a318n6 : Block 35 318 6 :=
  @merge 35 318 3 3 row35a318n3 row35a321n3

theorem row35a312n12 : Block 35 312 12 :=
  @merge 35 312 6 6 row35a312n6 row35a318n6

theorem s35a324u19 : After 35 324 19 15 :=
  after_end 324 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a324u19)

theorem s35a324u11 : After 35 324 11 23 :=
  after_step 324 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a324u11) s35a324u19

theorem s35a324u5 : After 35 324 5 29 :=
  after_step 324 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a324u5) s35a324u11

theorem s35a324u0 : After 35 324 0 34 :=
  after_step 324 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a324u0) s35a324u5

theorem row35a324n1 : Block 35 324 1 :=
  after_row 324 34 (by decide) s35a324u0

theorem s35a325u19 : After 35 325 19 15 :=
  after_end 325 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a325u19)

theorem s35a325u11 : After 35 325 11 23 :=
  after_step 325 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a325u11) s35a325u19

theorem s35a325u5 : After 35 325 5 29 :=
  after_step 325 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a325u5) s35a325u11

theorem s35a325u0 : After 35 325 0 34 :=
  after_step 325 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a325u0) s35a325u5

theorem row35a325n1 : Block 35 325 1 :=
  after_row 325 34 (by decide) s35a325u0

theorem s35a326u19 : After 35 326 19 15 :=
  after_end 326 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a326u19)

theorem s35a326u11 : After 35 326 11 23 :=
  after_step 326 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a326u11) s35a326u19

theorem s35a326u5 : After 35 326 5 29 :=
  after_step 326 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a326u5) s35a326u11

theorem s35a326u0 : After 35 326 0 34 :=
  after_step 326 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a326u0) s35a326u5

theorem row35a326n1 : Block 35 326 1 :=
  after_row 326 34 (by decide) s35a326u0

theorem row35a325n2 : Block 35 325 2 :=
  @merge 35 325 1 1 row35a325n1 row35a326n1

theorem row35a324n3 : Block 35 324 3 :=
  @merge 35 324 1 2 row35a324n1 row35a325n2

theorem s35a327u19 : After 35 327 19 15 :=
  after_end 327 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a327u19)

theorem s35a327u11 : After 35 327 11 23 :=
  after_step 327 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a327u11) s35a327u19

theorem s35a327u5 : After 35 327 5 29 :=
  after_step 327 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a327u5) s35a327u11

theorem s35a327u0 : After 35 327 0 34 :=
  after_step 327 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a327u0) s35a327u5

theorem row35a327n1 : Block 35 327 1 :=
  after_row 327 34 (by decide) s35a327u0

theorem s35a328u19 : After 35 328 19 15 :=
  after_end 328 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a328u19)

theorem s35a328u11 : After 35 328 11 23 :=
  after_step 328 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a328u11) s35a328u19

theorem s35a328u5 : After 35 328 5 29 :=
  after_step 328 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a328u5) s35a328u11

theorem s35a328u0 : After 35 328 0 34 :=
  after_step 328 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a328u0) s35a328u5

theorem row35a328n1 : Block 35 328 1 :=
  after_row 328 34 (by decide) s35a328u0

theorem s35a329u19 : After 35 329 19 15 :=
  after_end 329 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a329u19)

theorem s35a329u11 : After 35 329 11 23 :=
  after_step 329 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a329u11) s35a329u19

theorem s35a329u5 : After 35 329 5 29 :=
  after_step 329 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a329u5) s35a329u11

theorem s35a329u0 : After 35 329 0 34 :=
  after_step 329 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a329u0) s35a329u5

theorem row35a329n1 : Block 35 329 1 :=
  after_row 329 34 (by decide) s35a329u0

theorem row35a328n2 : Block 35 328 2 :=
  @merge 35 328 1 1 row35a328n1 row35a329n1

theorem row35a327n3 : Block 35 327 3 :=
  @merge 35 327 1 2 row35a327n1 row35a328n2

theorem row35a324n6 : Block 35 324 6 :=
  @merge 35 324 3 3 row35a324n3 row35a327n3

theorem s35a330u19 : After 35 330 19 15 :=
  after_end 330 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a330u19)

theorem s35a330u11 : After 35 330 11 23 :=
  after_step 330 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a330u11) s35a330u19

theorem s35a330u5 : After 35 330 5 29 :=
  after_step 330 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a330u5) s35a330u11

theorem s35a330u0 : After 35 330 0 34 :=
  after_step 330 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a330u0) s35a330u5

theorem row35a330n1 : Block 35 330 1 :=
  after_row 330 34 (by decide) s35a330u0

theorem s35a331u19 : After 35 331 19 15 :=
  after_end 331 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a331u19)

theorem s35a331u11 : After 35 331 11 23 :=
  after_step 331 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a331u11) s35a331u19

theorem s35a331u5 : After 35 331 5 29 :=
  after_step 331 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a331u5) s35a331u11

theorem s35a331u0 : After 35 331 0 34 :=
  after_step 331 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a331u0) s35a331u5

theorem row35a331n1 : Block 35 331 1 :=
  after_row 331 34 (by decide) s35a331u0

theorem s35a332u19 : After 35 332 19 15 :=
  after_end 332 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a332u19)

theorem s35a332u11 : After 35 332 11 23 :=
  after_step 332 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a332u11) s35a332u19

theorem s35a332u5 : After 35 332 5 29 :=
  after_step 332 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a332u5) s35a332u11

theorem s35a332u0 : After 35 332 0 34 :=
  after_step 332 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a332u0) s35a332u5

theorem row35a332n1 : Block 35 332 1 :=
  after_row 332 34 (by decide) s35a332u0

theorem row35a331n2 : Block 35 331 2 :=
  @merge 35 331 1 1 row35a331n1 row35a332n1

theorem row35a330n3 : Block 35 330 3 :=
  @merge 35 330 1 2 row35a330n1 row35a331n2

theorem s35a333u19 : After 35 333 19 15 :=
  after_end 333 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a333u19)

theorem s35a333u11 : After 35 333 11 23 :=
  after_step 333 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a333u11) s35a333u19

theorem s35a333u5 : After 35 333 5 29 :=
  after_step 333 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a333u5) s35a333u11

theorem s35a333u0 : After 35 333 0 34 :=
  after_step 333 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a333u0) s35a333u5

theorem row35a333n1 : Block 35 333 1 :=
  after_row 333 34 (by decide) s35a333u0

theorem s35a334u19 : After 35 334 19 15 :=
  after_end 334 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a334u19)

theorem s35a334u11 : After 35 334 11 23 :=
  after_step 334 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a334u11) s35a334u19

theorem s35a334u5 : After 35 334 5 29 :=
  after_step 334 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a334u5) s35a334u11

theorem s35a334u0 : After 35 334 0 34 :=
  after_step 334 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a334u0) s35a334u5

theorem row35a334n1 : Block 35 334 1 :=
  after_row 334 34 (by decide) s35a334u0

theorem s35a335u19 : After 35 335 19 15 :=
  after_end 335 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a335u19)

theorem s35a335u11 : After 35 335 11 23 :=
  after_step 335 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a335u11) s35a335u19

theorem s35a335u5 : After 35 335 5 29 :=
  after_step 335 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a335u5) s35a335u11

theorem s35a335u0 : After 35 335 0 34 :=
  after_step 335 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a335u0) s35a335u5

theorem row35a335n1 : Block 35 335 1 :=
  after_row 335 34 (by decide) s35a335u0

theorem row35a334n2 : Block 35 334 2 :=
  @merge 35 334 1 1 row35a334n1 row35a335n1

theorem row35a333n3 : Block 35 333 3 :=
  @merge 35 333 1 2 row35a333n1 row35a334n2

theorem row35a330n6 : Block 35 330 6 :=
  @merge 35 330 3 3 row35a330n3 row35a333n3

theorem row35a324n12 : Block 35 324 12 :=
  @merge 35 324 6 6 row35a324n6 row35a330n6

theorem row35a312n24 : Block 35 312 24 :=
  @merge 35 312 12 12 row35a312n12 row35a324n12

theorem s35a336u19 : After 35 336 19 15 :=
  after_end 336 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a336u19)

theorem s35a336u11 : After 35 336 11 23 :=
  after_step 336 11 15 7 (by decide) (by decide) (Light.liftEarly Light.cs35a336u11) s35a336u19

theorem s35a336u5 : After 35 336 5 29 :=
  after_step 336 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a336u5) s35a336u11

theorem s35a336u0 : After 35 336 0 34 :=
  after_step 336 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a336u0) s35a336u5

theorem row35a336n1 : Block 35 336 1 :=
  after_row 336 34 (by decide) s35a336u0

theorem s35a337u18 : After 35 337 18 16 :=
  after_end 337 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a337u18)

theorem s35a337u11 : After 35 337 11 23 :=
  after_step 337 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a337u11) s35a337u18

theorem s35a337u5 : After 35 337 5 29 :=
  after_step 337 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a337u5) s35a337u11

theorem s35a337u0 : After 35 337 0 34 :=
  after_step 337 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a337u0) s35a337u5

theorem row35a337n1 : Block 35 337 1 :=
  after_row 337 34 (by decide) s35a337u0

theorem s35a338u18 : After 35 338 18 16 :=
  after_end 338 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a338u18)

theorem s35a338u11 : After 35 338 11 23 :=
  after_step 338 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a338u11) s35a338u18

theorem s35a338u5 : After 35 338 5 29 :=
  after_step 338 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a338u5) s35a338u11

theorem s35a338u0 : After 35 338 0 34 :=
  after_step 338 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a338u0) s35a338u5

theorem row35a338n1 : Block 35 338 1 :=
  after_row 338 34 (by decide) s35a338u0

theorem row35a337n2 : Block 35 337 2 :=
  @merge 35 337 1 1 row35a337n1 row35a338n1

theorem row35a336n3 : Block 35 336 3 :=
  @merge 35 336 1 2 row35a336n1 row35a337n2

theorem s35a339u18 : After 35 339 18 16 :=
  after_end 339 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a339u18)

theorem s35a339u11 : After 35 339 11 23 :=
  after_step 339 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a339u11) s35a339u18

theorem s35a339u5 : After 35 339 5 29 :=
  after_step 339 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a339u5) s35a339u11

theorem s35a339u0 : After 35 339 0 34 :=
  after_step 339 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a339u0) s35a339u5

theorem row35a339n1 : Block 35 339 1 :=
  after_row 339 34 (by decide) s35a339u0

theorem s35a340u18 : After 35 340 18 16 :=
  after_end 340 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a340u18)

theorem s35a340u11 : After 35 340 11 23 :=
  after_step 340 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a340u11) s35a340u18

theorem s35a340u5 : After 35 340 5 29 :=
  after_step 340 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a340u5) s35a340u11

theorem s35a340u0 : After 35 340 0 34 :=
  after_step 340 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a340u0) s35a340u5

theorem row35a340n1 : Block 35 340 1 :=
  after_row 340 34 (by decide) s35a340u0

theorem s35a341u18 : After 35 341 18 16 :=
  after_end 341 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a341u18)

theorem s35a341u11 : After 35 341 11 23 :=
  after_step 341 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a341u11) s35a341u18

theorem s35a341u5 : After 35 341 5 29 :=
  after_step 341 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a341u5) s35a341u11

theorem s35a341u0 : After 35 341 0 34 :=
  after_step 341 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a341u0) s35a341u5

theorem row35a341n1 : Block 35 341 1 :=
  after_row 341 34 (by decide) s35a341u0

theorem row35a340n2 : Block 35 340 2 :=
  @merge 35 340 1 1 row35a340n1 row35a341n1

theorem row35a339n3 : Block 35 339 3 :=
  @merge 35 339 1 2 row35a339n1 row35a340n2

theorem row35a336n6 : Block 35 336 6 :=
  @merge 35 336 3 3 row35a336n3 row35a339n3

theorem s35a342u18 : After 35 342 18 16 :=
  after_end 342 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a342u18)

theorem s35a342u11 : After 35 342 11 23 :=
  after_step 342 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a342u11) s35a342u18

theorem s35a342u5 : After 35 342 5 29 :=
  after_step 342 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a342u5) s35a342u11

theorem s35a342u0 : After 35 342 0 34 :=
  after_step 342 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a342u0) s35a342u5

theorem row35a342n1 : Block 35 342 1 :=
  after_row 342 34 (by decide) s35a342u0

theorem s35a343u18 : After 35 343 18 16 :=
  after_end 343 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a343u18)

theorem s35a343u11 : After 35 343 11 23 :=
  after_step 343 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a343u11) s35a343u18

theorem s35a343u5 : After 35 343 5 29 :=
  after_step 343 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a343u5) s35a343u11

theorem s35a343u0 : After 35 343 0 34 :=
  after_step 343 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a343u0) s35a343u5

theorem row35a343n1 : Block 35 343 1 :=
  after_row 343 34 (by decide) s35a343u0

theorem s35a344u18 : After 35 344 18 16 :=
  after_end 344 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a344u18)

theorem s35a344u11 : After 35 344 11 23 :=
  after_step 344 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a344u11) s35a344u18

theorem s35a344u5 : After 35 344 5 29 :=
  after_step 344 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a344u5) s35a344u11

theorem s35a344u0 : After 35 344 0 34 :=
  after_step 344 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a344u0) s35a344u5

theorem row35a344n1 : Block 35 344 1 :=
  after_row 344 34 (by decide) s35a344u0

theorem row35a343n2 : Block 35 343 2 :=
  @merge 35 343 1 1 row35a343n1 row35a344n1

theorem row35a342n3 : Block 35 342 3 :=
  @merge 35 342 1 2 row35a342n1 row35a343n2

theorem s35a345u18 : After 35 345 18 16 :=
  after_end 345 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a345u18)

theorem s35a345u11 : After 35 345 11 23 :=
  after_step 345 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a345u11) s35a345u18

theorem s35a345u5 : After 35 345 5 29 :=
  after_step 345 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a345u5) s35a345u11

theorem s35a345u0 : After 35 345 0 34 :=
  after_step 345 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a345u0) s35a345u5

theorem row35a345n1 : Block 35 345 1 :=
  after_row 345 34 (by decide) s35a345u0

theorem s35a346u18 : After 35 346 18 16 :=
  after_end 346 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a346u18)

theorem s35a346u11 : After 35 346 11 23 :=
  after_step 346 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a346u11) s35a346u18

theorem s35a346u5 : After 35 346 5 29 :=
  after_step 346 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a346u5) s35a346u11

theorem s35a346u0 : After 35 346 0 34 :=
  after_step 346 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a346u0) s35a346u5

theorem row35a346n1 : Block 35 346 1 :=
  after_row 346 34 (by decide) s35a346u0

theorem s35a347u18 : After 35 347 18 16 :=
  after_end 347 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a347u18)

theorem s35a347u11 : After 35 347 11 23 :=
  after_step 347 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a347u11) s35a347u18

theorem s35a347u5 : After 35 347 5 29 :=
  after_step 347 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a347u5) s35a347u11

theorem s35a347u0 : After 35 347 0 34 :=
  after_step 347 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a347u0) s35a347u5

theorem row35a347n1 : Block 35 347 1 :=
  after_row 347 34 (by decide) s35a347u0

theorem row35a346n2 : Block 35 346 2 :=
  @merge 35 346 1 1 row35a346n1 row35a347n1

theorem row35a345n3 : Block 35 345 3 :=
  @merge 35 345 1 2 row35a345n1 row35a346n2

theorem row35a342n6 : Block 35 342 6 :=
  @merge 35 342 3 3 row35a342n3 row35a345n3

theorem row35a336n12 : Block 35 336 12 :=
  @merge 35 336 6 6 row35a336n6 row35a342n6

theorem s35a348u18 : After 35 348 18 16 :=
  after_end 348 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a348u18)

theorem s35a348u11 : After 35 348 11 23 :=
  after_step 348 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a348u11) s35a348u18

theorem s35a348u5 : After 35 348 5 29 :=
  after_step 348 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a348u5) s35a348u11

theorem s35a348u0 : After 35 348 0 34 :=
  after_step 348 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a348u0) s35a348u5

theorem row35a348n1 : Block 35 348 1 :=
  after_row 348 34 (by decide) s35a348u0

theorem s35a349u18 : After 35 349 18 16 :=
  after_end 349 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a349u18)

theorem s35a349u11 : After 35 349 11 23 :=
  after_step 349 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a349u11) s35a349u18

theorem s35a349u5 : After 35 349 5 29 :=
  after_step 349 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a349u5) s35a349u11

theorem s35a349u0 : After 35 349 0 34 :=
  after_step 349 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a349u0) s35a349u5

theorem row35a349n1 : Block 35 349 1 :=
  after_row 349 34 (by decide) s35a349u0

theorem s35a350u18 : After 35 350 18 16 :=
  after_end 350 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a350u18)

theorem s35a350u11 : After 35 350 11 23 :=
  after_step 350 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a350u11) s35a350u18

theorem s35a350u5 : After 35 350 5 29 :=
  after_step 350 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a350u5) s35a350u11

theorem s35a350u0 : After 35 350 0 34 :=
  after_step 350 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a350u0) s35a350u5

theorem row35a350n1 : Block 35 350 1 :=
  after_row 350 34 (by decide) s35a350u0

theorem row35a349n2 : Block 35 349 2 :=
  @merge 35 349 1 1 row35a349n1 row35a350n1

theorem row35a348n3 : Block 35 348 3 :=
  @merge 35 348 1 2 row35a348n1 row35a349n2

theorem s35a351u18 : After 35 351 18 16 :=
  after_end 351 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a351u18)

theorem s35a351u11 : After 35 351 11 23 :=
  after_step 351 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a351u11) s35a351u18

theorem s35a351u5 : After 35 351 5 29 :=
  after_step 351 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a351u5) s35a351u11

theorem s35a351u0 : After 35 351 0 34 :=
  after_step 351 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a351u0) s35a351u5

theorem row35a351n1 : Block 35 351 1 :=
  after_row 351 34 (by decide) s35a351u0

theorem s35a352u18 : After 35 352 18 16 :=
  after_end 352 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a352u18)

theorem s35a352u11 : After 35 352 11 23 :=
  after_step 352 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a352u11) s35a352u18

theorem s35a352u5 : After 35 352 5 29 :=
  after_step 352 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a352u5) s35a352u11

theorem s35a352u0 : After 35 352 0 34 :=
  after_step 352 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a352u0) s35a352u5

theorem row35a352n1 : Block 35 352 1 :=
  after_row 352 34 (by decide) s35a352u0

theorem s35a353u18 : After 35 353 18 16 :=
  after_end 353 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a353u18)

theorem s35a353u11 : After 35 353 11 23 :=
  after_step 353 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a353u11) s35a353u18

theorem s35a353u5 : After 35 353 5 29 :=
  after_step 353 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a353u5) s35a353u11

theorem s35a353u0 : After 35 353 0 34 :=
  after_step 353 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a353u0) s35a353u5

theorem row35a353n1 : Block 35 353 1 :=
  after_row 353 34 (by decide) s35a353u0

theorem row35a352n2 : Block 35 352 2 :=
  @merge 35 352 1 1 row35a352n1 row35a353n1

theorem row35a351n3 : Block 35 351 3 :=
  @merge 35 351 1 2 row35a351n1 row35a352n2

theorem row35a348n6 : Block 35 348 6 :=
  @merge 35 348 3 3 row35a348n3 row35a351n3

theorem s35a354u18 : After 35 354 18 16 :=
  after_end 354 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a354u18)

theorem s35a354u11 : After 35 354 11 23 :=
  after_step 354 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a354u11) s35a354u18

theorem s35a354u5 : After 35 354 5 29 :=
  after_step 354 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a354u5) s35a354u11

theorem s35a354u0 : After 35 354 0 34 :=
  after_step 354 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a354u0) s35a354u5

theorem row35a354n1 : Block 35 354 1 :=
  after_row 354 34 (by decide) s35a354u0

theorem s35a355u18 : After 35 355 18 16 :=
  after_end 355 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a355u18)

theorem s35a355u11 : After 35 355 11 23 :=
  after_step 355 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a355u11) s35a355u18

theorem s35a355u5 : After 35 355 5 29 :=
  after_step 355 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a355u5) s35a355u11

theorem s35a355u0 : After 35 355 0 34 :=
  after_step 355 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a355u0) s35a355u5

theorem row35a355n1 : Block 35 355 1 :=
  after_row 355 34 (by decide) s35a355u0

theorem s35a356u18 : After 35 356 18 16 :=
  after_end 356 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a356u18)

theorem s35a356u11 : After 35 356 11 23 :=
  after_step 356 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a356u11) s35a356u18

theorem s35a356u5 : After 35 356 5 29 :=
  after_step 356 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a356u5) s35a356u11

theorem s35a356u0 : After 35 356 0 34 :=
  after_step 356 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a356u0) s35a356u5

theorem row35a356n1 : Block 35 356 1 :=
  after_row 356 34 (by decide) s35a356u0

theorem row35a355n2 : Block 35 355 2 :=
  @merge 35 355 1 1 row35a355n1 row35a356n1

theorem row35a354n3 : Block 35 354 3 :=
  @merge 35 354 1 2 row35a354n1 row35a355n2

theorem s35a357u18 : After 35 357 18 16 :=
  after_end 357 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a357u18)

theorem s35a357u11 : After 35 357 11 23 :=
  after_step 357 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a357u11) s35a357u18

theorem s35a357u5 : After 35 357 5 29 :=
  after_step 357 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a357u5) s35a357u11

theorem s35a357u0 : After 35 357 0 34 :=
  after_step 357 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a357u0) s35a357u5

theorem row35a357n1 : Block 35 357 1 :=
  after_row 357 34 (by decide) s35a357u0

theorem s35a358u18 : After 35 358 18 16 :=
  after_end 358 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a358u18)

theorem s35a358u11 : After 35 358 11 23 :=
  after_step 358 11 16 6 (by decide) (by decide) (Light.liftEarly Light.cs35a358u11) s35a358u18

theorem s35a358u5 : After 35 358 5 29 :=
  after_step 358 5 23 5 (by decide) (by decide) (Light.liftEarly Light.cs35a358u5) s35a358u11

theorem s35a358u0 : After 35 358 0 34 :=
  after_step 358 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a358u0) s35a358u5

theorem row35a358n1 : Block 35 358 1 :=
  after_row 358 34 (by decide) s35a358u0

theorem s35a359u17 : After 35 359 17 17 :=
  after_end 359 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a359u17)

theorem s35a359u10 : After 35 359 10 24 :=
  after_step 359 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a359u10) s35a359u17

theorem s35a359u5 : After 35 359 5 29 :=
  after_step 359 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a359u5) s35a359u10

theorem s35a359u0 : After 35 359 0 34 :=
  after_step 359 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a359u0) s35a359u5

theorem row35a359n1 : Block 35 359 1 :=
  after_row 359 34 (by decide) s35a359u0

theorem row35a358n2 : Block 35 358 2 :=
  @merge 35 358 1 1 row35a358n1 row35a359n1

theorem row35a357n3 : Block 35 357 3 :=
  @merge 35 357 1 2 row35a357n1 row35a358n2

theorem row35a354n6 : Block 35 354 6 :=
  @merge 35 354 3 3 row35a354n3 row35a357n3

theorem row35a348n12 : Block 35 348 12 :=
  @merge 35 348 6 6 row35a348n6 row35a354n6

theorem row35a336n24 : Block 35 336 24 :=
  @merge 35 336 12 12 row35a336n12 row35a348n12

theorem s35a360u17 : After 35 360 17 17 :=
  after_end 360 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a360u17)

theorem s35a360u10 : After 35 360 10 24 :=
  after_step 360 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a360u10) s35a360u17

theorem s35a360u5 : After 35 360 5 29 :=
  after_step 360 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a360u5) s35a360u10

theorem s35a360u0 : After 35 360 0 34 :=
  after_step 360 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a360u0) s35a360u5

theorem row35a360n1 : Block 35 360 1 :=
  after_row 360 34 (by decide) s35a360u0

theorem s35a361u17 : After 35 361 17 17 :=
  after_end 361 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a361u17)

theorem s35a361u10 : After 35 361 10 24 :=
  after_step 361 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a361u10) s35a361u17

theorem s35a361u5 : After 35 361 5 29 :=
  after_step 361 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a361u5) s35a361u10

theorem s35a361u0 : After 35 361 0 34 :=
  after_step 361 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a361u0) s35a361u5

theorem row35a361n1 : Block 35 361 1 :=
  after_row 361 34 (by decide) s35a361u0

theorem s35a362u17 : After 35 362 17 17 :=
  after_end 362 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a362u17)

theorem s35a362u10 : After 35 362 10 24 :=
  after_step 362 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a362u10) s35a362u17

theorem s35a362u5 : After 35 362 5 29 :=
  after_step 362 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a362u5) s35a362u10

theorem s35a362u0 : After 35 362 0 34 :=
  after_step 362 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a362u0) s35a362u5

theorem row35a362n1 : Block 35 362 1 :=
  after_row 362 34 (by decide) s35a362u0

theorem row35a361n2 : Block 35 361 2 :=
  @merge 35 361 1 1 row35a361n1 row35a362n1

theorem row35a360n3 : Block 35 360 3 :=
  @merge 35 360 1 2 row35a360n1 row35a361n2

theorem s35a363u17 : After 35 363 17 17 :=
  after_end 363 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a363u17)

theorem s35a363u10 : After 35 363 10 24 :=
  after_step 363 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a363u10) s35a363u17

theorem s35a363u5 : After 35 363 5 29 :=
  after_step 363 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a363u5) s35a363u10

theorem s35a363u0 : After 35 363 0 34 :=
  after_step 363 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a363u0) s35a363u5

theorem row35a363n1 : Block 35 363 1 :=
  after_row 363 34 (by decide) s35a363u0

theorem s35a364u17 : After 35 364 17 17 :=
  after_end 364 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a364u17)

theorem s35a364u10 : After 35 364 10 24 :=
  after_step 364 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a364u10) s35a364u17

theorem s35a364u5 : After 35 364 5 29 :=
  after_step 364 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a364u5) s35a364u10

theorem s35a364u0 : After 35 364 0 34 :=
  after_step 364 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a364u0) s35a364u5

theorem row35a364n1 : Block 35 364 1 :=
  after_row 364 34 (by decide) s35a364u0

theorem s35a365u17 : After 35 365 17 17 :=
  after_end 365 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a365u17)

theorem s35a365u10 : After 35 365 10 24 :=
  after_step 365 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a365u10) s35a365u17

theorem s35a365u5 : After 35 365 5 29 :=
  after_step 365 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a365u5) s35a365u10

theorem s35a365u0 : After 35 365 0 34 :=
  after_step 365 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a365u0) s35a365u5

theorem row35a365n1 : Block 35 365 1 :=
  after_row 365 34 (by decide) s35a365u0

theorem row35a364n2 : Block 35 364 2 :=
  @merge 35 364 1 1 row35a364n1 row35a365n1

theorem row35a363n3 : Block 35 363 3 :=
  @merge 35 363 1 2 row35a363n1 row35a364n2

theorem row35a360n6 : Block 35 360 6 :=
  @merge 35 360 3 3 row35a360n3 row35a363n3

theorem s35a366u17 : After 35 366 17 17 :=
  after_end 366 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a366u17)

theorem s35a366u10 : After 35 366 10 24 :=
  after_step 366 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a366u10) s35a366u17

theorem s35a366u5 : After 35 366 5 29 :=
  after_step 366 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a366u5) s35a366u10

theorem s35a366u0 : After 35 366 0 34 :=
  after_step 366 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a366u0) s35a366u5

theorem row35a366n1 : Block 35 366 1 :=
  after_row 366 34 (by decide) s35a366u0

theorem s35a367u17 : After 35 367 17 17 :=
  after_end 367 17 17 (by decide) (by decide) (Light.liftFew Light.cs35a367u17)

theorem s35a367u10 : After 35 367 10 24 :=
  after_step 367 10 17 6 (by decide) (by decide) (Light.liftEarly Light.cs35a367u10) s35a367u17

theorem s35a367u5 : After 35 367 5 29 :=
  after_step 367 5 24 4 (by decide) (by decide) (Light.liftEarly Light.cs35a367u5) s35a367u10

theorem s35a367u0 : After 35 367 0 34 :=
  after_step 367 0 29 4 (by decide) (by decide) (Light.liftEarly Light.cs35a367u0) s35a367u5

theorem row35a367n1 : Block 35 367 1 :=
  after_row 367 34 (by decide) s35a367u0

theorem s35a368u15 : After 35 368 15 19 :=
  after_end 368 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a368u15)

theorem s35a368u9 : After 35 368 9 25 :=
  after_step 368 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a368u9) s35a368u15

theorem s35a368u4 : After 35 368 4 30 :=
  after_step 368 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a368u4) s35a368u9

theorem s35a368u0 : After 35 368 0 34 :=
  after_step 368 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a368u0) s35a368u4

theorem row35a368n1 : Block 35 368 1 :=
  after_row 368 34 (by decide) s35a368u0

theorem row35a367n2 : Block 35 367 2 :=
  @merge 35 367 1 1 row35a367n1 row35a368n1

theorem row35a366n3 : Block 35 366 3 :=
  @merge 35 366 1 2 row35a366n1 row35a367n2

theorem s35a369u15 : After 35 369 15 19 :=
  after_end 369 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a369u15)

theorem s35a369u9 : After 35 369 9 25 :=
  after_step 369 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a369u9) s35a369u15

theorem s35a369u4 : After 35 369 4 30 :=
  after_step 369 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a369u4) s35a369u9

theorem s35a369u0 : After 35 369 0 34 :=
  after_step 369 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a369u0) s35a369u4

theorem row35a369n1 : Block 35 369 1 :=
  after_row 369 34 (by decide) s35a369u0

theorem s35a370u15 : After 35 370 15 19 :=
  after_end 370 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a370u15)

theorem s35a370u9 : After 35 370 9 25 :=
  after_step 370 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a370u9) s35a370u15

theorem s35a370u4 : After 35 370 4 30 :=
  after_step 370 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a370u4) s35a370u9

theorem s35a370u0 : After 35 370 0 34 :=
  after_step 370 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a370u0) s35a370u4

theorem row35a370n1 : Block 35 370 1 :=
  after_row 370 34 (by decide) s35a370u0

theorem s35a371u15 : After 35 371 15 19 :=
  after_end 371 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a371u15)

theorem s35a371u9 : After 35 371 9 25 :=
  after_step 371 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a371u9) s35a371u15

theorem s35a371u4 : After 35 371 4 30 :=
  after_step 371 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a371u4) s35a371u9

theorem s35a371u0 : After 35 371 0 34 :=
  after_step 371 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a371u0) s35a371u4

theorem row35a371n1 : Block 35 371 1 :=
  after_row 371 34 (by decide) s35a371u0

theorem row35a370n2 : Block 35 370 2 :=
  @merge 35 370 1 1 row35a370n1 row35a371n1

theorem row35a369n3 : Block 35 369 3 :=
  @merge 35 369 1 2 row35a369n1 row35a370n2

theorem row35a366n6 : Block 35 366 6 :=
  @merge 35 366 3 3 row35a366n3 row35a369n3

theorem row35a360n12 : Block 35 360 12 :=
  @merge 35 360 6 6 row35a360n6 row35a366n6

theorem s35a372u15 : After 35 372 15 19 :=
  after_end 372 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a372u15)

theorem s35a372u9 : After 35 372 9 25 :=
  after_step 372 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a372u9) s35a372u15

theorem s35a372u4 : After 35 372 4 30 :=
  after_step 372 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a372u4) s35a372u9

theorem s35a372u0 : After 35 372 0 34 :=
  after_step 372 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a372u0) s35a372u4

theorem row35a372n1 : Block 35 372 1 :=
  after_row 372 34 (by decide) s35a372u0

theorem s35a373u15 : After 35 373 15 19 :=
  after_end 373 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a373u15)

theorem s35a373u9 : After 35 373 9 25 :=
  after_step 373 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a373u9) s35a373u15

theorem s35a373u4 : After 35 373 4 30 :=
  after_step 373 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a373u4) s35a373u9

theorem s35a373u0 : After 35 373 0 34 :=
  after_step 373 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a373u0) s35a373u4

theorem row35a373n1 : Block 35 373 1 :=
  after_row 373 34 (by decide) s35a373u0

theorem s35a374u15 : After 35 374 15 19 :=
  after_end 374 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a374u15)

theorem s35a374u9 : After 35 374 9 25 :=
  after_step 374 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a374u9) s35a374u15

theorem s35a374u4 : After 35 374 4 30 :=
  after_step 374 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a374u4) s35a374u9

theorem s35a374u0 : After 35 374 0 34 :=
  after_step 374 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a374u0) s35a374u4

theorem row35a374n1 : Block 35 374 1 :=
  after_row 374 34 (by decide) s35a374u0

theorem row35a373n2 : Block 35 373 2 :=
  @merge 35 373 1 1 row35a373n1 row35a374n1

theorem row35a372n3 : Block 35 372 3 :=
  @merge 35 372 1 2 row35a372n1 row35a373n2

theorem s35a375u15 : After 35 375 15 19 :=
  after_end 375 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a375u15)

theorem s35a375u9 : After 35 375 9 25 :=
  after_step 375 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a375u9) s35a375u15

theorem s35a375u4 : After 35 375 4 30 :=
  after_step 375 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a375u4) s35a375u9

theorem s35a375u0 : After 35 375 0 34 :=
  after_step 375 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a375u0) s35a375u4

theorem row35a375n1 : Block 35 375 1 :=
  after_row 375 34 (by decide) s35a375u0

theorem s35a376u15 : After 35 376 15 19 :=
  after_end 376 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a376u15)

theorem s35a376u9 : After 35 376 9 25 :=
  after_step 376 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a376u9) s35a376u15

theorem s35a376u4 : After 35 376 4 30 :=
  after_step 376 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a376u4) s35a376u9

theorem s35a376u0 : After 35 376 0 34 :=
  after_step 376 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a376u0) s35a376u4

theorem row35a376n1 : Block 35 376 1 :=
  after_row 376 34 (by decide) s35a376u0

theorem s35a377u15 : After 35 377 15 19 :=
  after_end 377 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a377u15)

theorem s35a377u9 : After 35 377 9 25 :=
  after_step 377 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a377u9) s35a377u15

theorem s35a377u4 : After 35 377 4 30 :=
  after_step 377 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a377u4) s35a377u9

theorem s35a377u0 : After 35 377 0 34 :=
  after_step 377 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a377u0) s35a377u4

theorem row35a377n1 : Block 35 377 1 :=
  after_row 377 34 (by decide) s35a377u0

theorem row35a376n2 : Block 35 376 2 :=
  @merge 35 376 1 1 row35a376n1 row35a377n1

theorem row35a375n3 : Block 35 375 3 :=
  @merge 35 375 1 2 row35a375n1 row35a376n2

theorem row35a372n6 : Block 35 372 6 :=
  @merge 35 372 3 3 row35a372n3 row35a375n3

theorem s35a378u15 : After 35 378 15 19 :=
  after_end 378 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a378u15)

theorem s35a378u9 : After 35 378 9 25 :=
  after_step 378 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a378u9) s35a378u15

theorem s35a378u4 : After 35 378 4 30 :=
  after_step 378 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a378u4) s35a378u9

theorem s35a378u0 : After 35 378 0 34 :=
  after_step 378 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a378u0) s35a378u4

theorem row35a378n1 : Block 35 378 1 :=
  after_row 378 34 (by decide) s35a378u0

theorem s35a379u15 : After 35 379 15 19 :=
  after_end 379 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a379u15)

theorem s35a379u9 : After 35 379 9 25 :=
  after_step 379 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a379u9) s35a379u15

theorem s35a379u4 : After 35 379 4 30 :=
  after_step 379 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a379u4) s35a379u9

theorem s35a379u0 : After 35 379 0 34 :=
  after_step 379 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a379u0) s35a379u4

theorem row35a379n1 : Block 35 379 1 :=
  after_row 379 34 (by decide) s35a379u0

theorem s35a380u15 : After 35 380 15 19 :=
  after_end 380 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a380u15)

theorem s35a380u9 : After 35 380 9 25 :=
  after_step 380 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a380u9) s35a380u15

theorem s35a380u4 : After 35 380 4 30 :=
  after_step 380 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a380u4) s35a380u9

theorem s35a380u0 : After 35 380 0 34 :=
  after_step 380 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a380u0) s35a380u4

theorem row35a380n1 : Block 35 380 1 :=
  after_row 380 34 (by decide) s35a380u0

theorem row35a379n2 : Block 35 379 2 :=
  @merge 35 379 1 1 row35a379n1 row35a380n1

theorem row35a378n3 : Block 35 378 3 :=
  @merge 35 378 1 2 row35a378n1 row35a379n2

theorem s35a381u15 : After 35 381 15 19 :=
  after_end 381 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a381u15)

theorem s35a381u9 : After 35 381 9 25 :=
  after_step 381 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a381u9) s35a381u15

theorem s35a381u4 : After 35 381 4 30 :=
  after_step 381 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a381u4) s35a381u9

theorem s35a381u0 : After 35 381 0 34 :=
  after_step 381 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a381u0) s35a381u4

theorem row35a381n1 : Block 35 381 1 :=
  after_row 381 34 (by decide) s35a381u0

theorem s35a382u15 : After 35 382 15 19 :=
  after_end 382 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a382u15)

theorem s35a382u9 : After 35 382 9 25 :=
  after_step 382 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a382u9) s35a382u15

theorem s35a382u4 : After 35 382 4 30 :=
  after_step 382 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a382u4) s35a382u9

theorem s35a382u0 : After 35 382 0 34 :=
  after_step 382 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a382u0) s35a382u4

theorem row35a382n1 : Block 35 382 1 :=
  after_row 382 34 (by decide) s35a382u0

theorem s35a383u15 : After 35 383 15 19 :=
  after_end 383 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a383u15)

theorem s35a383u9 : After 35 383 9 25 :=
  after_step 383 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a383u9) s35a383u15

theorem s35a383u4 : After 35 383 4 30 :=
  after_step 383 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a383u4) s35a383u9

theorem s35a383u0 : After 35 383 0 34 :=
  after_step 383 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a383u0) s35a383u4

theorem row35a383n1 : Block 35 383 1 :=
  after_row 383 34 (by decide) s35a383u0

theorem row35a382n2 : Block 35 382 2 :=
  @merge 35 382 1 1 row35a382n1 row35a383n1

theorem row35a381n3 : Block 35 381 3 :=
  @merge 35 381 1 2 row35a381n1 row35a382n2

theorem row35a378n6 : Block 35 378 6 :=
  @merge 35 378 3 3 row35a378n3 row35a381n3

theorem row35a372n12 : Block 35 372 12 :=
  @merge 35 372 6 6 row35a372n6 row35a378n6

theorem row35a360n24 : Block 35 360 24 :=
  @merge 35 360 12 12 row35a360n12 row35a372n12

theorem s35a384u15 : After 35 384 15 19 :=
  after_end 384 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a384u15)

theorem s35a384u9 : After 35 384 9 25 :=
  after_step 384 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a384u9) s35a384u15

theorem s35a384u4 : After 35 384 4 30 :=
  after_step 384 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a384u4) s35a384u9

theorem s35a384u0 : After 35 384 0 34 :=
  after_step 384 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a384u0) s35a384u4

theorem row35a384n1 : Block 35 384 1 :=
  after_row 384 34 (by decide) s35a384u0

theorem s35a385u15 : After 35 385 15 19 :=
  after_end 385 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a385u15)

theorem s35a385u9 : After 35 385 9 25 :=
  after_step 385 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a385u9) s35a385u15

theorem s35a385u4 : After 35 385 4 30 :=
  after_step 385 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a385u4) s35a385u9

theorem s35a385u0 : After 35 385 0 34 :=
  after_step 385 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a385u0) s35a385u4

theorem row35a385n1 : Block 35 385 1 :=
  after_row 385 34 (by decide) s35a385u0

theorem s35a386u15 : After 35 386 15 19 :=
  after_end 386 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a386u15)

theorem s35a386u9 : After 35 386 9 25 :=
  after_step 386 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a386u9) s35a386u15

theorem s35a386u4 : After 35 386 4 30 :=
  after_step 386 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a386u4) s35a386u9

theorem s35a386u0 : After 35 386 0 34 :=
  after_step 386 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a386u0) s35a386u4

theorem row35a386n1 : Block 35 386 1 :=
  after_row 386 34 (by decide) s35a386u0

theorem row35a385n2 : Block 35 385 2 :=
  @merge 35 385 1 1 row35a385n1 row35a386n1

theorem row35a384n3 : Block 35 384 3 :=
  @merge 35 384 1 2 row35a384n1 row35a385n2

theorem s35a387u15 : After 35 387 15 19 :=
  after_end 387 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a387u15)

theorem s35a387u9 : After 35 387 9 25 :=
  after_step 387 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a387u9) s35a387u15

theorem s35a387u4 : After 35 387 4 30 :=
  after_step 387 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a387u4) s35a387u9

theorem s35a387u0 : After 35 387 0 34 :=
  after_step 387 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a387u0) s35a387u4

theorem row35a387n1 : Block 35 387 1 :=
  after_row 387 34 (by decide) s35a387u0

theorem s35a388u15 : After 35 388 15 19 :=
  after_end 388 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a388u15)

theorem s35a388u9 : After 35 388 9 25 :=
  after_step 388 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a388u9) s35a388u15

theorem s35a388u4 : After 35 388 4 30 :=
  after_step 388 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a388u4) s35a388u9

theorem s35a388u0 : After 35 388 0 34 :=
  after_step 388 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a388u0) s35a388u4

theorem row35a388n1 : Block 35 388 1 :=
  after_row 388 34 (by decide) s35a388u0

theorem s35a389u15 : After 35 389 15 19 :=
  after_end 389 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a389u15)

theorem s35a389u9 : After 35 389 9 25 :=
  after_step 389 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a389u9) s35a389u15

theorem s35a389u4 : After 35 389 4 30 :=
  after_step 389 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a389u4) s35a389u9

theorem s35a389u0 : After 35 389 0 34 :=
  after_step 389 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a389u0) s35a389u4

theorem row35a389n1 : Block 35 389 1 :=
  after_row 389 34 (by decide) s35a389u0

theorem row35a388n2 : Block 35 388 2 :=
  @merge 35 388 1 1 row35a388n1 row35a389n1

theorem row35a387n3 : Block 35 387 3 :=
  @merge 35 387 1 2 row35a387n1 row35a388n2

theorem row35a384n6 : Block 35 384 6 :=
  @merge 35 384 3 3 row35a384n3 row35a387n3

theorem s35a390u15 : After 35 390 15 19 :=
  after_end 390 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a390u15)

theorem s35a390u9 : After 35 390 9 25 :=
  after_step 390 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a390u9) s35a390u15

theorem s35a390u4 : After 35 390 4 30 :=
  after_step 390 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a390u4) s35a390u9

theorem s35a390u0 : After 35 390 0 34 :=
  after_step 390 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a390u0) s35a390u4

theorem row35a390n1 : Block 35 390 1 :=
  after_row 390 34 (by decide) s35a390u0

theorem s35a391u15 : After 35 391 15 19 :=
  after_end 391 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a391u15)

theorem s35a391u9 : After 35 391 9 25 :=
  after_step 391 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a391u9) s35a391u15

theorem s35a391u4 : After 35 391 4 30 :=
  after_step 391 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a391u4) s35a391u9

theorem s35a391u0 : After 35 391 0 34 :=
  after_step 391 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a391u0) s35a391u4

theorem row35a391n1 : Block 35 391 1 :=
  after_row 391 34 (by decide) s35a391u0

theorem s35a392u15 : After 35 392 15 19 :=
  after_end 392 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a392u15)

theorem s35a392u9 : After 35 392 9 25 :=
  after_step 392 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a392u9) s35a392u15

theorem s35a392u4 : After 35 392 4 30 :=
  after_step 392 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a392u4) s35a392u9

theorem s35a392u0 : After 35 392 0 34 :=
  after_step 392 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a392u0) s35a392u4

theorem row35a392n1 : Block 35 392 1 :=
  after_row 392 34 (by decide) s35a392u0

theorem row35a391n2 : Block 35 391 2 :=
  @merge 35 391 1 1 row35a391n1 row35a392n1

theorem row35a390n3 : Block 35 390 3 :=
  @merge 35 390 1 2 row35a390n1 row35a391n2

theorem s35a393u15 : After 35 393 15 19 :=
  after_end 393 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a393u15)

theorem s35a393u9 : After 35 393 9 25 :=
  after_step 393 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a393u9) s35a393u15

theorem s35a393u4 : After 35 393 4 30 :=
  after_step 393 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a393u4) s35a393u9

theorem s35a393u0 : After 35 393 0 34 :=
  after_step 393 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a393u0) s35a393u4

theorem row35a393n1 : Block 35 393 1 :=
  after_row 393 34 (by decide) s35a393u0

theorem s35a394u15 : After 35 394 15 19 :=
  after_end 394 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a394u15)

theorem s35a394u9 : After 35 394 9 25 :=
  after_step 394 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a394u9) s35a394u15

theorem s35a394u4 : After 35 394 4 30 :=
  after_step 394 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a394u4) s35a394u9

theorem s35a394u0 : After 35 394 0 34 :=
  after_step 394 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a394u0) s35a394u4

theorem row35a394n1 : Block 35 394 1 :=
  after_row 394 34 (by decide) s35a394u0

theorem s35a395u15 : After 35 395 15 19 :=
  after_end 395 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a395u15)

theorem s35a395u9 : After 35 395 9 25 :=
  after_step 395 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a395u9) s35a395u15

theorem s35a395u4 : After 35 395 4 30 :=
  after_step 395 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a395u4) s35a395u9

theorem s35a395u0 : After 35 395 0 34 :=
  after_step 395 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a395u0) s35a395u4

theorem row35a395n1 : Block 35 395 1 :=
  after_row 395 34 (by decide) s35a395u0

theorem row35a394n2 : Block 35 394 2 :=
  @merge 35 394 1 1 row35a394n1 row35a395n1

theorem row35a393n3 : Block 35 393 3 :=
  @merge 35 393 1 2 row35a393n1 row35a394n2

theorem row35a390n6 : Block 35 390 6 :=
  @merge 35 390 3 3 row35a390n3 row35a393n3

theorem row35a384n12 : Block 35 384 12 :=
  @merge 35 384 6 6 row35a384n6 row35a390n6

theorem s35a396u15 : After 35 396 15 19 :=
  after_end 396 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a396u15)

theorem s35a396u9 : After 35 396 9 25 :=
  after_step 396 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a396u9) s35a396u15

theorem s35a396u4 : After 35 396 4 30 :=
  after_step 396 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a396u4) s35a396u9

theorem s35a396u0 : After 35 396 0 34 :=
  after_step 396 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a396u0) s35a396u4

theorem row35a396n1 : Block 35 396 1 :=
  after_row 396 34 (by decide) s35a396u0

theorem s35a397u15 : After 35 397 15 19 :=
  after_end 397 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a397u15)

theorem s35a397u9 : After 35 397 9 25 :=
  after_step 397 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a397u9) s35a397u15

theorem s35a397u4 : After 35 397 4 30 :=
  after_step 397 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a397u4) s35a397u9

theorem s35a397u0 : After 35 397 0 34 :=
  after_step 397 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a397u0) s35a397u4

theorem row35a397n1 : Block 35 397 1 :=
  after_row 397 34 (by decide) s35a397u0

theorem s35a398u15 : After 35 398 15 19 :=
  after_end 398 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a398u15)

theorem s35a398u9 : After 35 398 9 25 :=
  after_step 398 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a398u9) s35a398u15

theorem s35a398u4 : After 35 398 4 30 :=
  after_step 398 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a398u4) s35a398u9

theorem s35a398u0 : After 35 398 0 34 :=
  after_step 398 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a398u0) s35a398u4

theorem row35a398n1 : Block 35 398 1 :=
  after_row 398 34 (by decide) s35a398u0

theorem row35a397n2 : Block 35 397 2 :=
  @merge 35 397 1 1 row35a397n1 row35a398n1

theorem row35a396n3 : Block 35 396 3 :=
  @merge 35 396 1 2 row35a396n1 row35a397n2

theorem s35a399u15 : After 35 399 15 19 :=
  after_end 399 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a399u15)

theorem s35a399u9 : After 35 399 9 25 :=
  after_step 399 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a399u9) s35a399u15

theorem s35a399u4 : After 35 399 4 30 :=
  after_step 399 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a399u4) s35a399u9

theorem s35a399u0 : After 35 399 0 34 :=
  after_step 399 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a399u0) s35a399u4

theorem row35a399n1 : Block 35 399 1 :=
  after_row 399 34 (by decide) s35a399u0

theorem s35a400u15 : After 35 400 15 19 :=
  after_end 400 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a400u15)

theorem s35a400u9 : After 35 400 9 25 :=
  after_step 400 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a400u9) s35a400u15

theorem s35a400u4 : After 35 400 4 30 :=
  after_step 400 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a400u4) s35a400u9

theorem s35a400u0 : After 35 400 0 34 :=
  after_step 400 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a400u0) s35a400u4

theorem row35a400n1 : Block 35 400 1 :=
  after_row 400 34 (by decide) s35a400u0

theorem s35a401u15 : After 35 401 15 19 :=
  after_end 401 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a401u15)

theorem s35a401u9 : After 35 401 9 25 :=
  after_step 401 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a401u9) s35a401u15

theorem s35a401u4 : After 35 401 4 30 :=
  after_step 401 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a401u4) s35a401u9

theorem s35a401u0 : After 35 401 0 34 :=
  after_step 401 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a401u0) s35a401u4

theorem row35a401n1 : Block 35 401 1 :=
  after_row 401 34 (by decide) s35a401u0

theorem row35a400n2 : Block 35 400 2 :=
  @merge 35 400 1 1 row35a400n1 row35a401n1

theorem row35a399n3 : Block 35 399 3 :=
  @merge 35 399 1 2 row35a399n1 row35a400n2

theorem row35a396n6 : Block 35 396 6 :=
  @merge 35 396 3 3 row35a396n3 row35a399n3

theorem s35a402u15 : After 35 402 15 19 :=
  after_end 402 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a402u15)

theorem s35a402u9 : After 35 402 9 25 :=
  after_step 402 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a402u9) s35a402u15

theorem s35a402u4 : After 35 402 4 30 :=
  after_step 402 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a402u4) s35a402u9

theorem s35a402u0 : After 35 402 0 34 :=
  after_step 402 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a402u0) s35a402u4

theorem row35a402n1 : Block 35 402 1 :=
  after_row 402 34 (by decide) s35a402u0

theorem s35a403u15 : After 35 403 15 19 :=
  after_end 403 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a403u15)

theorem s35a403u9 : After 35 403 9 25 :=
  after_step 403 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a403u9) s35a403u15

theorem s35a403u4 : After 35 403 4 30 :=
  after_step 403 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a403u4) s35a403u9

theorem s35a403u0 : After 35 403 0 34 :=
  after_step 403 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a403u0) s35a403u4

theorem row35a403n1 : Block 35 403 1 :=
  after_row 403 34 (by decide) s35a403u0

theorem s35a404u15 : After 35 404 15 19 :=
  after_end 404 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a404u15)

theorem s35a404u9 : After 35 404 9 25 :=
  after_step 404 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a404u9) s35a404u15

theorem s35a404u4 : After 35 404 4 30 :=
  after_step 404 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a404u4) s35a404u9

theorem s35a404u0 : After 35 404 0 34 :=
  after_step 404 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a404u0) s35a404u4

theorem row35a404n1 : Block 35 404 1 :=
  after_row 404 34 (by decide) s35a404u0

theorem row35a403n2 : Block 35 403 2 :=
  @merge 35 403 1 1 row35a403n1 row35a404n1

theorem row35a402n3 : Block 35 402 3 :=
  @merge 35 402 1 2 row35a402n1 row35a403n2

theorem s35a405u15 : After 35 405 15 19 :=
  after_end 405 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a405u15)

theorem s35a405u9 : After 35 405 9 25 :=
  after_step 405 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a405u9) s35a405u15

theorem s35a405u4 : After 35 405 4 30 :=
  after_step 405 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a405u4) s35a405u9

theorem s35a405u0 : After 35 405 0 34 :=
  after_step 405 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a405u0) s35a405u4

theorem row35a405n1 : Block 35 405 1 :=
  after_row 405 34 (by decide) s35a405u0

theorem s35a406u15 : After 35 406 15 19 :=
  after_end 406 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a406u15)

theorem s35a406u9 : After 35 406 9 25 :=
  after_step 406 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a406u9) s35a406u15

theorem s35a406u4 : After 35 406 4 30 :=
  after_step 406 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a406u4) s35a406u9

theorem s35a406u0 : After 35 406 0 34 :=
  after_step 406 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a406u0) s35a406u4

theorem row35a406n1 : Block 35 406 1 :=
  after_row 406 34 (by decide) s35a406u0

theorem s35a407u15 : After 35 407 15 19 :=
  after_end 407 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a407u15)

theorem s35a407u9 : After 35 407 9 25 :=
  after_step 407 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a407u9) s35a407u15

theorem s35a407u4 : After 35 407 4 30 :=
  after_step 407 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a407u4) s35a407u9

theorem s35a407u0 : After 35 407 0 34 :=
  after_step 407 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a407u0) s35a407u4

theorem row35a407n1 : Block 35 407 1 :=
  after_row 407 34 (by decide) s35a407u0

theorem row35a406n2 : Block 35 406 2 :=
  @merge 35 406 1 1 row35a406n1 row35a407n1

theorem row35a405n3 : Block 35 405 3 :=
  @merge 35 405 1 2 row35a405n1 row35a406n2

theorem row35a402n6 : Block 35 402 6 :=
  @merge 35 402 3 3 row35a402n3 row35a405n3

theorem row35a396n12 : Block 35 396 12 :=
  @merge 35 396 6 6 row35a396n6 row35a402n6

theorem row35a384n24 : Block 35 384 24 :=
  @merge 35 384 12 12 row35a384n12 row35a396n12

theorem s35a408u15 : After 35 408 15 19 :=
  after_end 408 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a408u15)

theorem s35a408u9 : After 35 408 9 25 :=
  after_step 408 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a408u9) s35a408u15

theorem s35a408u4 : After 35 408 4 30 :=
  after_step 408 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a408u4) s35a408u9

theorem s35a408u0 : After 35 408 0 34 :=
  after_step 408 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a408u0) s35a408u4

theorem row35a408n1 : Block 35 408 1 :=
  after_row 408 34 (by decide) s35a408u0

theorem s35a409u15 : After 35 409 15 19 :=
  after_end 409 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a409u15)

theorem s35a409u9 : After 35 409 9 25 :=
  after_step 409 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a409u9) s35a409u15

theorem s35a409u4 : After 35 409 4 30 :=
  after_step 409 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a409u4) s35a409u9

theorem s35a409u0 : After 35 409 0 34 :=
  after_step 409 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a409u0) s35a409u4

theorem row35a409n1 : Block 35 409 1 :=
  after_row 409 34 (by decide) s35a409u0

theorem s35a410u15 : After 35 410 15 19 :=
  after_end 410 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a410u15)

theorem s35a410u9 : After 35 410 9 25 :=
  after_step 410 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a410u9) s35a410u15

theorem s35a410u4 : After 35 410 4 30 :=
  after_step 410 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a410u4) s35a410u9

theorem s35a410u0 : After 35 410 0 34 :=
  after_step 410 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a410u0) s35a410u4

theorem row35a410n1 : Block 35 410 1 :=
  after_row 410 34 (by decide) s35a410u0

theorem row35a409n2 : Block 35 409 2 :=
  @merge 35 409 1 1 row35a409n1 row35a410n1

theorem row35a408n3 : Block 35 408 3 :=
  @merge 35 408 1 2 row35a408n1 row35a409n2

theorem s35a411u15 : After 35 411 15 19 :=
  after_end 411 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a411u15)

theorem s35a411u9 : After 35 411 9 25 :=
  after_step 411 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a411u9) s35a411u15

theorem s35a411u4 : After 35 411 4 30 :=
  after_step 411 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a411u4) s35a411u9

theorem s35a411u0 : After 35 411 0 34 :=
  after_step 411 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a411u0) s35a411u4

theorem row35a411n1 : Block 35 411 1 :=
  after_row 411 34 (by decide) s35a411u0

theorem s35a412u15 : After 35 412 15 19 :=
  after_end 412 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a412u15)

theorem s35a412u9 : After 35 412 9 25 :=
  after_step 412 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a412u9) s35a412u15

theorem s35a412u4 : After 35 412 4 30 :=
  after_step 412 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a412u4) s35a412u9

theorem s35a412u0 : After 35 412 0 34 :=
  after_step 412 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a412u0) s35a412u4

theorem row35a412n1 : Block 35 412 1 :=
  after_row 412 34 (by decide) s35a412u0

theorem s35a413u15 : After 35 413 15 19 :=
  after_end 413 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a413u15)

theorem s35a413u9 : After 35 413 9 25 :=
  after_step 413 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a413u9) s35a413u15

theorem s35a413u4 : After 35 413 4 30 :=
  after_step 413 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a413u4) s35a413u9

theorem s35a413u0 : After 35 413 0 34 :=
  after_step 413 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a413u0) s35a413u4

theorem row35a413n1 : Block 35 413 1 :=
  after_row 413 34 (by decide) s35a413u0

theorem row35a412n2 : Block 35 412 2 :=
  @merge 35 412 1 1 row35a412n1 row35a413n1

theorem row35a411n3 : Block 35 411 3 :=
  @merge 35 411 1 2 row35a411n1 row35a412n2

theorem row35a408n6 : Block 35 408 6 :=
  @merge 35 408 3 3 row35a408n3 row35a411n3

theorem s35a414u15 : After 35 414 15 19 :=
  after_end 414 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a414u15)

theorem s35a414u9 : After 35 414 9 25 :=
  after_step 414 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a414u9) s35a414u15

theorem s35a414u4 : After 35 414 4 30 :=
  after_step 414 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a414u4) s35a414u9

theorem s35a414u0 : After 35 414 0 34 :=
  after_step 414 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a414u0) s35a414u4

theorem row35a414n1 : Block 35 414 1 :=
  after_row 414 34 (by decide) s35a414u0

theorem s35a415u15 : After 35 415 15 19 :=
  after_end 415 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a415u15)

theorem s35a415u9 : After 35 415 9 25 :=
  after_step 415 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a415u9) s35a415u15

theorem s35a415u4 : After 35 415 4 30 :=
  after_step 415 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a415u4) s35a415u9

theorem s35a415u0 : After 35 415 0 34 :=
  after_step 415 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a415u0) s35a415u4

theorem row35a415n1 : Block 35 415 1 :=
  after_row 415 34 (by decide) s35a415u0

theorem s35a416u15 : After 35 416 15 19 :=
  after_end 416 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a416u15)

theorem s35a416u9 : After 35 416 9 25 :=
  after_step 416 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a416u9) s35a416u15

theorem s35a416u4 : After 35 416 4 30 :=
  after_step 416 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a416u4) s35a416u9

theorem s35a416u0 : After 35 416 0 34 :=
  after_step 416 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a416u0) s35a416u4

theorem row35a416n1 : Block 35 416 1 :=
  after_row 416 34 (by decide) s35a416u0

theorem row35a415n2 : Block 35 415 2 :=
  @merge 35 415 1 1 row35a415n1 row35a416n1

theorem row35a414n3 : Block 35 414 3 :=
  @merge 35 414 1 2 row35a414n1 row35a415n2

theorem s35a417u15 : After 35 417 15 19 :=
  after_end 417 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a417u15)

theorem s35a417u9 : After 35 417 9 25 :=
  after_step 417 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a417u9) s35a417u15

theorem s35a417u4 : After 35 417 4 30 :=
  after_step 417 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a417u4) s35a417u9

theorem s35a417u0 : After 35 417 0 34 :=
  after_step 417 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a417u0) s35a417u4

theorem row35a417n1 : Block 35 417 1 :=
  after_row 417 34 (by decide) s35a417u0

theorem s35a418u15 : After 35 418 15 19 :=
  after_end 418 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a418u15)

theorem s35a418u9 : After 35 418 9 25 :=
  after_step 418 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a418u9) s35a418u15

theorem s35a418u4 : After 35 418 4 30 :=
  after_step 418 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a418u4) s35a418u9

theorem s35a418u0 : After 35 418 0 34 :=
  after_step 418 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a418u0) s35a418u4

theorem row35a418n1 : Block 35 418 1 :=
  after_row 418 34 (by decide) s35a418u0

theorem s35a419u15 : After 35 419 15 19 :=
  after_end 419 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a419u15)

theorem s35a419u9 : After 35 419 9 25 :=
  after_step 419 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a419u9) s35a419u15

theorem s35a419u4 : After 35 419 4 30 :=
  after_step 419 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a419u4) s35a419u9

theorem s35a419u0 : After 35 419 0 34 :=
  after_step 419 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a419u0) s35a419u4

theorem row35a419n1 : Block 35 419 1 :=
  after_row 419 34 (by decide) s35a419u0

theorem row35a418n2 : Block 35 418 2 :=
  @merge 35 418 1 1 row35a418n1 row35a419n1

theorem row35a417n3 : Block 35 417 3 :=
  @merge 35 417 1 2 row35a417n1 row35a418n2

theorem row35a414n6 : Block 35 414 6 :=
  @merge 35 414 3 3 row35a414n3 row35a417n3

theorem row35a408n12 : Block 35 408 12 :=
  @merge 35 408 6 6 row35a408n6 row35a414n6

theorem s35a420u15 : After 35 420 15 19 :=
  after_end 420 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a420u15)

theorem s35a420u9 : After 35 420 9 25 :=
  after_step 420 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a420u9) s35a420u15

theorem s35a420u4 : After 35 420 4 30 :=
  after_step 420 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a420u4) s35a420u9

theorem s35a420u0 : After 35 420 0 34 :=
  after_step 420 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a420u0) s35a420u4

theorem row35a420n1 : Block 35 420 1 :=
  after_row 420 34 (by decide) s35a420u0

theorem s35a421u15 : After 35 421 15 19 :=
  after_end 421 15 19 (by decide) (by decide) (Light.liftFew Light.cs35a421u15)

theorem s35a421u9 : After 35 421 9 25 :=
  after_step 421 9 19 5 (by decide) (by decide) (Light.liftEarly Light.cs35a421u9) s35a421u15

theorem s35a421u4 : After 35 421 4 30 :=
  after_step 421 4 25 4 (by decide) (by decide) (Light.liftEarly Light.cs35a421u4) s35a421u9

theorem s35a421u0 : After 35 421 0 34 :=
  after_step 421 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a421u0) s35a421u4

theorem row35a421n1 : Block 35 421 1 :=
  after_row 421 34 (by decide) s35a421u0

theorem s35a422u20 : After 35 422 20 14 :=
  after_end 422 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a422u20)

theorem s35a422u13 : After 35 422 13 21 :=
  after_step 422 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a422u13) s35a422u20

theorem s35a422u8 : After 35 422 8 26 :=
  after_step 422 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a422u8) s35a422u13

theorem s35a422u4 : After 35 422 4 30 :=
  after_step 422 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a422u4) s35a422u8

theorem s35a422u0 : After 35 422 0 34 :=
  after_step 422 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a422u0) s35a422u4

theorem row35a422n1 : Block 35 422 1 :=
  after_row 422 34 (by decide) s35a422u0

theorem row35a421n2 : Block 35 421 2 :=
  @merge 35 421 1 1 row35a421n1 row35a422n1

theorem row35a420n3 : Block 35 420 3 :=
  @merge 35 420 1 2 row35a420n1 row35a421n2

theorem s35a423u20 : After 35 423 20 14 :=
  after_end 423 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a423u20)

theorem s35a423u13 : After 35 423 13 21 :=
  after_step 423 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a423u13) s35a423u20

theorem s35a423u8 : After 35 423 8 26 :=
  after_step 423 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a423u8) s35a423u13

theorem s35a423u4 : After 35 423 4 30 :=
  after_step 423 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a423u4) s35a423u8

theorem s35a423u0 : After 35 423 0 34 :=
  after_step 423 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a423u0) s35a423u4

theorem row35a423n1 : Block 35 423 1 :=
  after_row 423 34 (by decide) s35a423u0

theorem s35a424u20 : After 35 424 20 14 :=
  after_end 424 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a424u20)

theorem s35a424u13 : After 35 424 13 21 :=
  after_step 424 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a424u13) s35a424u20

theorem s35a424u8 : After 35 424 8 26 :=
  after_step 424 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a424u8) s35a424u13

theorem s35a424u4 : After 35 424 4 30 :=
  after_step 424 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a424u4) s35a424u8

theorem s35a424u0 : After 35 424 0 34 :=
  after_step 424 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a424u0) s35a424u4

theorem row35a424n1 : Block 35 424 1 :=
  after_row 424 34 (by decide) s35a424u0

theorem s35a425u20 : After 35 425 20 14 :=
  after_end 425 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a425u20)

theorem s35a425u13 : After 35 425 13 21 :=
  after_step 425 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a425u13) s35a425u20

theorem s35a425u8 : After 35 425 8 26 :=
  after_step 425 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a425u8) s35a425u13

theorem s35a425u4 : After 35 425 4 30 :=
  after_step 425 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a425u4) s35a425u8

theorem s35a425u0 : After 35 425 0 34 :=
  after_step 425 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a425u0) s35a425u4

theorem row35a425n1 : Block 35 425 1 :=
  after_row 425 34 (by decide) s35a425u0

theorem row35a424n2 : Block 35 424 2 :=
  @merge 35 424 1 1 row35a424n1 row35a425n1

theorem row35a423n3 : Block 35 423 3 :=
  @merge 35 423 1 2 row35a423n1 row35a424n2

theorem row35a420n6 : Block 35 420 6 :=
  @merge 35 420 3 3 row35a420n3 row35a423n3

theorem s35a426u20 : After 35 426 20 14 :=
  after_end 426 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a426u20)

theorem s35a426u13 : After 35 426 13 21 :=
  after_step 426 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a426u13) s35a426u20

theorem s35a426u8 : After 35 426 8 26 :=
  after_step 426 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a426u8) s35a426u13

theorem s35a426u4 : After 35 426 4 30 :=
  after_step 426 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a426u4) s35a426u8

theorem s35a426u0 : After 35 426 0 34 :=
  after_step 426 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a426u0) s35a426u4

theorem row35a426n1 : Block 35 426 1 :=
  after_row 426 34 (by decide) s35a426u0

theorem s35a427u20 : After 35 427 20 14 :=
  after_end 427 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a427u20)

theorem s35a427u13 : After 35 427 13 21 :=
  after_step 427 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a427u13) s35a427u20

theorem s35a427u8 : After 35 427 8 26 :=
  after_step 427 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a427u8) s35a427u13

theorem s35a427u4 : After 35 427 4 30 :=
  after_step 427 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a427u4) s35a427u8

theorem s35a427u0 : After 35 427 0 34 :=
  after_step 427 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a427u0) s35a427u4

theorem row35a427n1 : Block 35 427 1 :=
  after_row 427 34 (by decide) s35a427u0

theorem s35a428u20 : After 35 428 20 14 :=
  after_end 428 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a428u20)

theorem s35a428u13 : After 35 428 13 21 :=
  after_step 428 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a428u13) s35a428u20

theorem s35a428u8 : After 35 428 8 26 :=
  after_step 428 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a428u8) s35a428u13

theorem s35a428u4 : After 35 428 4 30 :=
  after_step 428 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a428u4) s35a428u8

theorem s35a428u0 : After 35 428 0 34 :=
  after_step 428 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a428u0) s35a428u4

theorem row35a428n1 : Block 35 428 1 :=
  after_row 428 34 (by decide) s35a428u0

theorem row35a427n2 : Block 35 427 2 :=
  @merge 35 427 1 1 row35a427n1 row35a428n1

theorem row35a426n3 : Block 35 426 3 :=
  @merge 35 426 1 2 row35a426n1 row35a427n2

theorem s35a429u20 : After 35 429 20 14 :=
  after_end 429 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a429u20)

theorem s35a429u13 : After 35 429 13 21 :=
  after_step 429 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a429u13) s35a429u20

theorem s35a429u8 : After 35 429 8 26 :=
  after_step 429 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a429u8) s35a429u13

theorem s35a429u4 : After 35 429 4 30 :=
  after_step 429 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a429u4) s35a429u8

theorem s35a429u0 : After 35 429 0 34 :=
  after_step 429 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a429u0) s35a429u4

theorem row35a429n1 : Block 35 429 1 :=
  after_row 429 34 (by decide) s35a429u0

theorem s35a430u20 : After 35 430 20 14 :=
  after_end 430 20 14 (by decide) (by decide) (Light.liftFew Light.cs35a430u20)

theorem s35a430u13 : After 35 430 13 21 :=
  after_step 430 13 14 6 (by decide) (by decide) (Light.liftEarly Light.cs35a430u13) s35a430u20

theorem s35a430u8 : After 35 430 8 26 :=
  after_step 430 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a430u8) s35a430u13

theorem s35a430u4 : After 35 430 4 30 :=
  after_step 430 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a430u4) s35a430u8

theorem s35a430u0 : After 35 430 0 34 :=
  after_step 430 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a430u0) s35a430u4

theorem row35a430n1 : Block 35 430 1 :=
  after_row 430 34 (by decide) s35a430u0

theorem s35a431u19 : After 35 431 19 15 :=
  after_end 431 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a431u19)

theorem s35a431u13 : After 35 431 13 21 :=
  after_step 431 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a431u13) s35a431u19

theorem s35a431u8 : After 35 431 8 26 :=
  after_step 431 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a431u8) s35a431u13

theorem s35a431u4 : After 35 431 4 30 :=
  after_step 431 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a431u4) s35a431u8

theorem s35a431u0 : After 35 431 0 34 :=
  after_step 431 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a431u0) s35a431u4

theorem row35a431n1 : Block 35 431 1 :=
  after_row 431 34 (by decide) s35a431u0

theorem row35a430n2 : Block 35 430 2 :=
  @merge 35 430 1 1 row35a430n1 row35a431n1

theorem row35a429n3 : Block 35 429 3 :=
  @merge 35 429 1 2 row35a429n1 row35a430n2

theorem row35a426n6 : Block 35 426 6 :=
  @merge 35 426 3 3 row35a426n3 row35a429n3

theorem row35a420n12 : Block 35 420 12 :=
  @merge 35 420 6 6 row35a420n6 row35a426n6

theorem row35a408n24 : Block 35 408 24 :=
  @merge 35 408 12 12 row35a408n12 row35a420n12

theorem s35a432u19 : After 35 432 19 15 :=
  after_end 432 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a432u19)

theorem s35a432u13 : After 35 432 13 21 :=
  after_step 432 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a432u13) s35a432u19

theorem s35a432u8 : After 35 432 8 26 :=
  after_step 432 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a432u8) s35a432u13

theorem s35a432u4 : After 35 432 4 30 :=
  after_step 432 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a432u4) s35a432u8

theorem s35a432u0 : After 35 432 0 34 :=
  after_step 432 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a432u0) s35a432u4

theorem row35a432n1 : Block 35 432 1 :=
  after_row 432 34 (by decide) s35a432u0

theorem s35a433u19 : After 35 433 19 15 :=
  after_end 433 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a433u19)

theorem s35a433u13 : After 35 433 13 21 :=
  after_step 433 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a433u13) s35a433u19

theorem s35a433u8 : After 35 433 8 26 :=
  after_step 433 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a433u8) s35a433u13

theorem s35a433u4 : After 35 433 4 30 :=
  after_step 433 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a433u4) s35a433u8

theorem s35a433u0 : After 35 433 0 34 :=
  after_step 433 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a433u0) s35a433u4

theorem row35a433n1 : Block 35 433 1 :=
  after_row 433 34 (by decide) s35a433u0

theorem s35a434u19 : After 35 434 19 15 :=
  after_end 434 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a434u19)

theorem s35a434u13 : After 35 434 13 21 :=
  after_step 434 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a434u13) s35a434u19

theorem s35a434u8 : After 35 434 8 26 :=
  after_step 434 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a434u8) s35a434u13

theorem s35a434u4 : After 35 434 4 30 :=
  after_step 434 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a434u4) s35a434u8

theorem s35a434u0 : After 35 434 0 34 :=
  after_step 434 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a434u0) s35a434u4

theorem row35a434n1 : Block 35 434 1 :=
  after_row 434 34 (by decide) s35a434u0

theorem row35a433n2 : Block 35 433 2 :=
  @merge 35 433 1 1 row35a433n1 row35a434n1

theorem row35a432n3 : Block 35 432 3 :=
  @merge 35 432 1 2 row35a432n1 row35a433n2

theorem s35a435u19 : After 35 435 19 15 :=
  after_end 435 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a435u19)

theorem s35a435u13 : After 35 435 13 21 :=
  after_step 435 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a435u13) s35a435u19

theorem s35a435u8 : After 35 435 8 26 :=
  after_step 435 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a435u8) s35a435u13

theorem s35a435u4 : After 35 435 4 30 :=
  after_step 435 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a435u4) s35a435u8

theorem s35a435u0 : After 35 435 0 34 :=
  after_step 435 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a435u0) s35a435u4

theorem row35a435n1 : Block 35 435 1 :=
  after_row 435 34 (by decide) s35a435u0

theorem s35a436u19 : After 35 436 19 15 :=
  after_end 436 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a436u19)

theorem s35a436u13 : After 35 436 13 21 :=
  after_step 436 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a436u13) s35a436u19

theorem s35a436u8 : After 35 436 8 26 :=
  after_step 436 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a436u8) s35a436u13

theorem s35a436u4 : After 35 436 4 30 :=
  after_step 436 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a436u4) s35a436u8

theorem s35a436u0 : After 35 436 0 34 :=
  after_step 436 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a436u0) s35a436u4

theorem row35a436n1 : Block 35 436 1 :=
  after_row 436 34 (by decide) s35a436u0

theorem s35a437u19 : After 35 437 19 15 :=
  after_end 437 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a437u19)

theorem s35a437u13 : After 35 437 13 21 :=
  after_step 437 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a437u13) s35a437u19

theorem s35a437u8 : After 35 437 8 26 :=
  after_step 437 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a437u8) s35a437u13

theorem s35a437u4 : After 35 437 4 30 :=
  after_step 437 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a437u4) s35a437u8

theorem s35a437u0 : After 35 437 0 34 :=
  after_step 437 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a437u0) s35a437u4

theorem row35a437n1 : Block 35 437 1 :=
  after_row 437 34 (by decide) s35a437u0

theorem row35a436n2 : Block 35 436 2 :=
  @merge 35 436 1 1 row35a436n1 row35a437n1

theorem row35a435n3 : Block 35 435 3 :=
  @merge 35 435 1 2 row35a435n1 row35a436n2

theorem row35a432n6 : Block 35 432 6 :=
  @merge 35 432 3 3 row35a432n3 row35a435n3

theorem s35a438u19 : After 35 438 19 15 :=
  after_end 438 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a438u19)

theorem s35a438u13 : After 35 438 13 21 :=
  after_step 438 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a438u13) s35a438u19

theorem s35a438u8 : After 35 438 8 26 :=
  after_step 438 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a438u8) s35a438u13

theorem s35a438u4 : After 35 438 4 30 :=
  after_step 438 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a438u4) s35a438u8

theorem s35a438u0 : After 35 438 0 34 :=
  after_step 438 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a438u0) s35a438u4

theorem row35a438n1 : Block 35 438 1 :=
  after_row 438 34 (by decide) s35a438u0

theorem s35a439u19 : After 35 439 19 15 :=
  after_end 439 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a439u19)

theorem s35a439u13 : After 35 439 13 21 :=
  after_step 439 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a439u13) s35a439u19

theorem s35a439u8 : After 35 439 8 26 :=
  after_step 439 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a439u8) s35a439u13

theorem s35a439u4 : After 35 439 4 30 :=
  after_step 439 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a439u4) s35a439u8

theorem s35a439u0 : After 35 439 0 34 :=
  after_step 439 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a439u0) s35a439u4

theorem row35a439n1 : Block 35 439 1 :=
  after_row 439 34 (by decide) s35a439u0

theorem s35a440u19 : After 35 440 19 15 :=
  after_end 440 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a440u19)

theorem s35a440u13 : After 35 440 13 21 :=
  after_step 440 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a440u13) s35a440u19

theorem s35a440u8 : After 35 440 8 26 :=
  after_step 440 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a440u8) s35a440u13

theorem s35a440u4 : After 35 440 4 30 :=
  after_step 440 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a440u4) s35a440u8

theorem s35a440u0 : After 35 440 0 34 :=
  after_step 440 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a440u0) s35a440u4

theorem row35a440n1 : Block 35 440 1 :=
  after_row 440 34 (by decide) s35a440u0

theorem row35a439n2 : Block 35 439 2 :=
  @merge 35 439 1 1 row35a439n1 row35a440n1

theorem row35a438n3 : Block 35 438 3 :=
  @merge 35 438 1 2 row35a438n1 row35a439n2

theorem s35a441u19 : After 35 441 19 15 :=
  after_end 441 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a441u19)

theorem s35a441u13 : After 35 441 13 21 :=
  after_step 441 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a441u13) s35a441u19

theorem s35a441u8 : After 35 441 8 26 :=
  after_step 441 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a441u8) s35a441u13

theorem s35a441u4 : After 35 441 4 30 :=
  after_step 441 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a441u4) s35a441u8

theorem s35a441u0 : After 35 441 0 34 :=
  after_step 441 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a441u0) s35a441u4

theorem row35a441n1 : Block 35 441 1 :=
  after_row 441 34 (by decide) s35a441u0

theorem s35a442u19 : After 35 442 19 15 :=
  after_end 442 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a442u19)

theorem s35a442u13 : After 35 442 13 21 :=
  after_step 442 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a442u13) s35a442u19

theorem s35a442u8 : After 35 442 8 26 :=
  after_step 442 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a442u8) s35a442u13

theorem s35a442u4 : After 35 442 4 30 :=
  after_step 442 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a442u4) s35a442u8

theorem s35a442u0 : After 35 442 0 34 :=
  after_step 442 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a442u0) s35a442u4

theorem row35a442n1 : Block 35 442 1 :=
  after_row 442 34 (by decide) s35a442u0

theorem s35a443u19 : After 35 443 19 15 :=
  after_end 443 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a443u19)

theorem s35a443u13 : After 35 443 13 21 :=
  after_step 443 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a443u13) s35a443u19

theorem s35a443u8 : After 35 443 8 26 :=
  after_step 443 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a443u8) s35a443u13

theorem s35a443u4 : After 35 443 4 30 :=
  after_step 443 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a443u4) s35a443u8

theorem s35a443u0 : After 35 443 0 34 :=
  after_step 443 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a443u0) s35a443u4

theorem row35a443n1 : Block 35 443 1 :=
  after_row 443 34 (by decide) s35a443u0

theorem row35a442n2 : Block 35 442 2 :=
  @merge 35 442 1 1 row35a442n1 row35a443n1

theorem row35a441n3 : Block 35 441 3 :=
  @merge 35 441 1 2 row35a441n1 row35a442n2

theorem row35a438n6 : Block 35 438 6 :=
  @merge 35 438 3 3 row35a438n3 row35a441n3

theorem row35a432n12 : Block 35 432 12 :=
  @merge 35 432 6 6 row35a432n6 row35a438n6

theorem s35a444u19 : After 35 444 19 15 :=
  after_end 444 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a444u19)

theorem s35a444u13 : After 35 444 13 21 :=
  after_step 444 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a444u13) s35a444u19

theorem s35a444u8 : After 35 444 8 26 :=
  after_step 444 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a444u8) s35a444u13

theorem s35a444u4 : After 35 444 4 30 :=
  after_step 444 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a444u4) s35a444u8

theorem s35a444u0 : After 35 444 0 34 :=
  after_step 444 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a444u0) s35a444u4

theorem row35a444n1 : Block 35 444 1 :=
  after_row 444 34 (by decide) s35a444u0

theorem s35a445u19 : After 35 445 19 15 :=
  after_end 445 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a445u19)

theorem s35a445u13 : After 35 445 13 21 :=
  after_step 445 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a445u13) s35a445u19

theorem s35a445u8 : After 35 445 8 26 :=
  after_step 445 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a445u8) s35a445u13

theorem s35a445u4 : After 35 445 4 30 :=
  after_step 445 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a445u4) s35a445u8

theorem s35a445u0 : After 35 445 0 34 :=
  after_step 445 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a445u0) s35a445u4

theorem row35a445n1 : Block 35 445 1 :=
  after_row 445 34 (by decide) s35a445u0

theorem s35a446u19 : After 35 446 19 15 :=
  after_end 446 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a446u19)

theorem s35a446u13 : After 35 446 13 21 :=
  after_step 446 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a446u13) s35a446u19

theorem s35a446u8 : After 35 446 8 26 :=
  after_step 446 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a446u8) s35a446u13

theorem s35a446u4 : After 35 446 4 30 :=
  after_step 446 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a446u4) s35a446u8

theorem s35a446u0 : After 35 446 0 34 :=
  after_step 446 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a446u0) s35a446u4

theorem row35a446n1 : Block 35 446 1 :=
  after_row 446 34 (by decide) s35a446u0

theorem row35a445n2 : Block 35 445 2 :=
  @merge 35 445 1 1 row35a445n1 row35a446n1

theorem row35a444n3 : Block 35 444 3 :=
  @merge 35 444 1 2 row35a444n1 row35a445n2

theorem s35a447u19 : After 35 447 19 15 :=
  after_end 447 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a447u19)

theorem s35a447u13 : After 35 447 13 21 :=
  after_step 447 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a447u13) s35a447u19

theorem s35a447u8 : After 35 447 8 26 :=
  after_step 447 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a447u8) s35a447u13

theorem s35a447u4 : After 35 447 4 30 :=
  after_step 447 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a447u4) s35a447u8

theorem s35a447u0 : After 35 447 0 34 :=
  after_step 447 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a447u0) s35a447u4

theorem row35a447n1 : Block 35 447 1 :=
  after_row 447 34 (by decide) s35a447u0

theorem s35a448u19 : After 35 448 19 15 :=
  after_end 448 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a448u19)

theorem s35a448u13 : After 35 448 13 21 :=
  after_step 448 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a448u13) s35a448u19

theorem s35a448u8 : After 35 448 8 26 :=
  after_step 448 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a448u8) s35a448u13

theorem s35a448u4 : After 35 448 4 30 :=
  after_step 448 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a448u4) s35a448u8

theorem s35a448u0 : After 35 448 0 34 :=
  after_step 448 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a448u0) s35a448u4

theorem row35a448n1 : Block 35 448 1 :=
  after_row 448 34 (by decide) s35a448u0

theorem s35a449u19 : After 35 449 19 15 :=
  after_end 449 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a449u19)

theorem s35a449u13 : After 35 449 13 21 :=
  after_step 449 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a449u13) s35a449u19

theorem s35a449u8 : After 35 449 8 26 :=
  after_step 449 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a449u8) s35a449u13

theorem s35a449u4 : After 35 449 4 30 :=
  after_step 449 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a449u4) s35a449u8

theorem s35a449u0 : After 35 449 0 34 :=
  after_step 449 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a449u0) s35a449u4

theorem row35a449n1 : Block 35 449 1 :=
  after_row 449 34 (by decide) s35a449u0

theorem row35a448n2 : Block 35 448 2 :=
  @merge 35 448 1 1 row35a448n1 row35a449n1

theorem row35a447n3 : Block 35 447 3 :=
  @merge 35 447 1 2 row35a447n1 row35a448n2

theorem row35a444n6 : Block 35 444 6 :=
  @merge 35 444 3 3 row35a444n3 row35a447n3

theorem s35a450u19 : After 35 450 19 15 :=
  after_end 450 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a450u19)

theorem s35a450u13 : After 35 450 13 21 :=
  after_step 450 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a450u13) s35a450u19

theorem s35a450u8 : After 35 450 8 26 :=
  after_step 450 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a450u8) s35a450u13

theorem s35a450u4 : After 35 450 4 30 :=
  after_step 450 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a450u4) s35a450u8

theorem s35a450u0 : After 35 450 0 34 :=
  after_step 450 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a450u0) s35a450u4

theorem row35a450n1 : Block 35 450 1 :=
  after_row 450 34 (by decide) s35a450u0

theorem s35a451u19 : After 35 451 19 15 :=
  after_end 451 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a451u19)

theorem s35a451u13 : After 35 451 13 21 :=
  after_step 451 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a451u13) s35a451u19

theorem s35a451u8 : After 35 451 8 26 :=
  after_step 451 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a451u8) s35a451u13

theorem s35a451u4 : After 35 451 4 30 :=
  after_step 451 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a451u4) s35a451u8

theorem s35a451u0 : After 35 451 0 34 :=
  after_step 451 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a451u0) s35a451u4

theorem row35a451n1 : Block 35 451 1 :=
  after_row 451 34 (by decide) s35a451u0

theorem s35a452u19 : After 35 452 19 15 :=
  after_end 452 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a452u19)

theorem s35a452u13 : After 35 452 13 21 :=
  after_step 452 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a452u13) s35a452u19

theorem s35a452u8 : After 35 452 8 26 :=
  after_step 452 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a452u8) s35a452u13

theorem s35a452u4 : After 35 452 4 30 :=
  after_step 452 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a452u4) s35a452u8

theorem s35a452u0 : After 35 452 0 34 :=
  after_step 452 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a452u0) s35a452u4

theorem row35a452n1 : Block 35 452 1 :=
  after_row 452 34 (by decide) s35a452u0

theorem row35a451n2 : Block 35 451 2 :=
  @merge 35 451 1 1 row35a451n1 row35a452n1

theorem row35a450n3 : Block 35 450 3 :=
  @merge 35 450 1 2 row35a450n1 row35a451n2

theorem s35a453u19 : After 35 453 19 15 :=
  after_end 453 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a453u19)

theorem s35a453u13 : After 35 453 13 21 :=
  after_step 453 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a453u13) s35a453u19

theorem s35a453u8 : After 35 453 8 26 :=
  after_step 453 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a453u8) s35a453u13

theorem s35a453u4 : After 35 453 4 30 :=
  after_step 453 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a453u4) s35a453u8

theorem s35a453u0 : After 35 453 0 34 :=
  after_step 453 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a453u0) s35a453u4

theorem row35a453n1 : Block 35 453 1 :=
  after_row 453 34 (by decide) s35a453u0

theorem s35a454u19 : After 35 454 19 15 :=
  after_end 454 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a454u19)

theorem s35a454u13 : After 35 454 13 21 :=
  after_step 454 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a454u13) s35a454u19

theorem s35a454u8 : After 35 454 8 26 :=
  after_step 454 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a454u8) s35a454u13

theorem s35a454u4 : After 35 454 4 30 :=
  after_step 454 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a454u4) s35a454u8

theorem s35a454u0 : After 35 454 0 34 :=
  after_step 454 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a454u0) s35a454u4

theorem row35a454n1 : Block 35 454 1 :=
  after_row 454 34 (by decide) s35a454u0

theorem s35a455u19 : After 35 455 19 15 :=
  after_end 455 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a455u19)

theorem s35a455u13 : After 35 455 13 21 :=
  after_step 455 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a455u13) s35a455u19

theorem s35a455u8 : After 35 455 8 26 :=
  after_step 455 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a455u8) s35a455u13

theorem s35a455u4 : After 35 455 4 30 :=
  after_step 455 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a455u4) s35a455u8

theorem s35a455u0 : After 35 455 0 34 :=
  after_step 455 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a455u0) s35a455u4

theorem row35a455n1 : Block 35 455 1 :=
  after_row 455 34 (by decide) s35a455u0

theorem row35a454n2 : Block 35 454 2 :=
  @merge 35 454 1 1 row35a454n1 row35a455n1

theorem row35a453n3 : Block 35 453 3 :=
  @merge 35 453 1 2 row35a453n1 row35a454n2

theorem row35a450n6 : Block 35 450 6 :=
  @merge 35 450 3 3 row35a450n3 row35a453n3

theorem row35a444n12 : Block 35 444 12 :=
  @merge 35 444 6 6 row35a444n6 row35a450n6

theorem row35a432n24 : Block 35 432 24 :=
  @merge 35 432 12 12 row35a432n12 row35a444n12

theorem s35a456u19 : After 35 456 19 15 :=
  after_end 456 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a456u19)

theorem s35a456u13 : After 35 456 13 21 :=
  after_step 456 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a456u13) s35a456u19

theorem s35a456u8 : After 35 456 8 26 :=
  after_step 456 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a456u8) s35a456u13

theorem s35a456u4 : After 35 456 4 30 :=
  after_step 456 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a456u4) s35a456u8

theorem s35a456u0 : After 35 456 0 34 :=
  after_step 456 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a456u0) s35a456u4

theorem row35a456n1 : Block 35 456 1 :=
  after_row 456 34 (by decide) s35a456u0

theorem s35a457u19 : After 35 457 19 15 :=
  after_end 457 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a457u19)

theorem s35a457u13 : After 35 457 13 21 :=
  after_step 457 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a457u13) s35a457u19

theorem s35a457u8 : After 35 457 8 26 :=
  after_step 457 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a457u8) s35a457u13

theorem s35a457u4 : After 35 457 4 30 :=
  after_step 457 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a457u4) s35a457u8

theorem s35a457u0 : After 35 457 0 34 :=
  after_step 457 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a457u0) s35a457u4

theorem row35a457n1 : Block 35 457 1 :=
  after_row 457 34 (by decide) s35a457u0

theorem s35a458u19 : After 35 458 19 15 :=
  after_end 458 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a458u19)

theorem s35a458u13 : After 35 458 13 21 :=
  after_step 458 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a458u13) s35a458u19

theorem s35a458u8 : After 35 458 8 26 :=
  after_step 458 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a458u8) s35a458u13

theorem s35a458u4 : After 35 458 4 30 :=
  after_step 458 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a458u4) s35a458u8

theorem s35a458u0 : After 35 458 0 34 :=
  after_step 458 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a458u0) s35a458u4

theorem row35a458n1 : Block 35 458 1 :=
  after_row 458 34 (by decide) s35a458u0

theorem row35a457n2 : Block 35 457 2 :=
  @merge 35 457 1 1 row35a457n1 row35a458n1

theorem row35a456n3 : Block 35 456 3 :=
  @merge 35 456 1 2 row35a456n1 row35a457n2

theorem s35a459u19 : After 35 459 19 15 :=
  after_end 459 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a459u19)

theorem s35a459u13 : After 35 459 13 21 :=
  after_step 459 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a459u13) s35a459u19

theorem s35a459u8 : After 35 459 8 26 :=
  after_step 459 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a459u8) s35a459u13

theorem s35a459u4 : After 35 459 4 30 :=
  after_step 459 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a459u4) s35a459u8

theorem s35a459u0 : After 35 459 0 34 :=
  after_step 459 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a459u0) s35a459u4

theorem row35a459n1 : Block 35 459 1 :=
  after_row 459 34 (by decide) s35a459u0

theorem s35a460u19 : After 35 460 19 15 :=
  after_end 460 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a460u19)

theorem s35a460u13 : After 35 460 13 21 :=
  after_step 460 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a460u13) s35a460u19

theorem s35a460u8 : After 35 460 8 26 :=
  after_step 460 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a460u8) s35a460u13

theorem s35a460u4 : After 35 460 4 30 :=
  after_step 460 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a460u4) s35a460u8

theorem s35a460u0 : After 35 460 0 34 :=
  after_step 460 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a460u0) s35a460u4

theorem row35a460n1 : Block 35 460 1 :=
  after_row 460 34 (by decide) s35a460u0

theorem s35a461u19 : After 35 461 19 15 :=
  after_end 461 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a461u19)

theorem s35a461u13 : After 35 461 13 21 :=
  after_step 461 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a461u13) s35a461u19

theorem s35a461u8 : After 35 461 8 26 :=
  after_step 461 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a461u8) s35a461u13

theorem s35a461u4 : After 35 461 4 30 :=
  after_step 461 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a461u4) s35a461u8

theorem s35a461u0 : After 35 461 0 34 :=
  after_step 461 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a461u0) s35a461u4

theorem row35a461n1 : Block 35 461 1 :=
  after_row 461 34 (by decide) s35a461u0

theorem row35a460n2 : Block 35 460 2 :=
  @merge 35 460 1 1 row35a460n1 row35a461n1

theorem row35a459n3 : Block 35 459 3 :=
  @merge 35 459 1 2 row35a459n1 row35a460n2

theorem row35a456n6 : Block 35 456 6 :=
  @merge 35 456 3 3 row35a456n3 row35a459n3

theorem s35a462u19 : After 35 462 19 15 :=
  after_end 462 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a462u19)

theorem s35a462u13 : After 35 462 13 21 :=
  after_step 462 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a462u13) s35a462u19

theorem s35a462u8 : After 35 462 8 26 :=
  after_step 462 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a462u8) s35a462u13

theorem s35a462u4 : After 35 462 4 30 :=
  after_step 462 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a462u4) s35a462u8

theorem s35a462u0 : After 35 462 0 34 :=
  after_step 462 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a462u0) s35a462u4

theorem row35a462n1 : Block 35 462 1 :=
  after_row 462 34 (by decide) s35a462u0

theorem s35a463u19 : After 35 463 19 15 :=
  after_end 463 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a463u19)

theorem s35a463u13 : After 35 463 13 21 :=
  after_step 463 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a463u13) s35a463u19

theorem s35a463u8 : After 35 463 8 26 :=
  after_step 463 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a463u8) s35a463u13

theorem s35a463u4 : After 35 463 4 30 :=
  after_step 463 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a463u4) s35a463u8

theorem s35a463u0 : After 35 463 0 34 :=
  after_step 463 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a463u0) s35a463u4

theorem row35a463n1 : Block 35 463 1 :=
  after_row 463 34 (by decide) s35a463u0

theorem s35a464u19 : After 35 464 19 15 :=
  after_end 464 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a464u19)

theorem s35a464u13 : After 35 464 13 21 :=
  after_step 464 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a464u13) s35a464u19

theorem s35a464u8 : After 35 464 8 26 :=
  after_step 464 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a464u8) s35a464u13

theorem s35a464u4 : After 35 464 4 30 :=
  after_step 464 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a464u4) s35a464u8

theorem s35a464u0 : After 35 464 0 34 :=
  after_step 464 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a464u0) s35a464u4

theorem row35a464n1 : Block 35 464 1 :=
  after_row 464 34 (by decide) s35a464u0

theorem row35a463n2 : Block 35 463 2 :=
  @merge 35 463 1 1 row35a463n1 row35a464n1

theorem row35a462n3 : Block 35 462 3 :=
  @merge 35 462 1 2 row35a462n1 row35a463n2

theorem s35a465u19 : After 35 465 19 15 :=
  after_end 465 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a465u19)

theorem s35a465u13 : After 35 465 13 21 :=
  after_step 465 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a465u13) s35a465u19

theorem s35a465u8 : After 35 465 8 26 :=
  after_step 465 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a465u8) s35a465u13

theorem s35a465u4 : After 35 465 4 30 :=
  after_step 465 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a465u4) s35a465u8

theorem s35a465u0 : After 35 465 0 34 :=
  after_step 465 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a465u0) s35a465u4

theorem row35a465n1 : Block 35 465 1 :=
  after_row 465 34 (by decide) s35a465u0

theorem s35a466u19 : After 35 466 19 15 :=
  after_end 466 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a466u19)

theorem s35a466u13 : After 35 466 13 21 :=
  after_step 466 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a466u13) s35a466u19

theorem s35a466u8 : After 35 466 8 26 :=
  after_step 466 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a466u8) s35a466u13

theorem s35a466u4 : After 35 466 4 30 :=
  after_step 466 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a466u4) s35a466u8

theorem s35a466u0 : After 35 466 0 34 :=
  after_step 466 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a466u0) s35a466u4

theorem row35a466n1 : Block 35 466 1 :=
  after_row 466 34 (by decide) s35a466u0

theorem s35a467u19 : After 35 467 19 15 :=
  after_end 467 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a467u19)

theorem s35a467u13 : After 35 467 13 21 :=
  after_step 467 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a467u13) s35a467u19

theorem s35a467u8 : After 35 467 8 26 :=
  after_step 467 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a467u8) s35a467u13

theorem s35a467u4 : After 35 467 4 30 :=
  after_step 467 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a467u4) s35a467u8

theorem s35a467u0 : After 35 467 0 34 :=
  after_step 467 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a467u0) s35a467u4

theorem row35a467n1 : Block 35 467 1 :=
  after_row 467 34 (by decide) s35a467u0

theorem row35a466n2 : Block 35 466 2 :=
  @merge 35 466 1 1 row35a466n1 row35a467n1

theorem row35a465n3 : Block 35 465 3 :=
  @merge 35 465 1 2 row35a465n1 row35a466n2

theorem row35a462n6 : Block 35 462 6 :=
  @merge 35 462 3 3 row35a462n3 row35a465n3

theorem row35a456n12 : Block 35 456 12 :=
  @merge 35 456 6 6 row35a456n6 row35a462n6

theorem s35a468u19 : After 35 468 19 15 :=
  after_end 468 19 15 (by decide) (by decide) (Light.liftFew Light.cs35a468u19)

theorem s35a468u13 : After 35 468 13 21 :=
  after_step 468 13 15 5 (by decide) (by decide) (Light.liftEarly Light.cs35a468u13) s35a468u19

theorem s35a468u8 : After 35 468 8 26 :=
  after_step 468 8 21 4 (by decide) (by decide) (Light.liftEarly Light.cs35a468u8) s35a468u13

theorem s35a468u4 : After 35 468 4 30 :=
  after_step 468 4 26 3 (by decide) (by decide) (Light.liftEarly Light.cs35a468u4) s35a468u8

theorem s35a468u0 : After 35 468 0 34 :=
  after_step 468 0 30 3 (by decide) (by decide) (Light.liftEarly Light.cs35a468u0) s35a468u4

theorem row35a468n1 : Block 35 468 1 :=
  after_row 468 34 (by decide) s35a468u0

theorem s35a469u18 : After 35 469 18 16 :=
  after_end 469 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a469u18)

theorem s35a469u12 : After 35 469 12 22 :=
  after_step 469 12 16 5 (by decide) (by decide) (Light.liftEarly Light.cs35a469u12) s35a469u18

theorem s35a469u7 : After 35 469 7 27 :=
  after_step 469 7 22 4 (by decide) (by decide) (Light.liftEarly Light.cs35a469u7) s35a469u12

theorem s35a469u3 : After 35 469 3 31 :=
  after_step 469 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a469u3) s35a469u7

theorem s35a469u0 : After 35 469 0 34 :=
  after_step 469 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a469u0) s35a469u3

theorem row35a469n1 : Block 35 469 1 :=
  after_row 469 34 (by decide) s35a469u0

theorem s35a470u18 : After 35 470 18 16 :=
  after_end 470 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a470u18)

theorem s35a470u12 : After 35 470 12 22 :=
  after_step 470 12 16 5 (by decide) (by decide) (Light.liftEarly Light.cs35a470u12) s35a470u18

theorem s35a470u7 : After 35 470 7 27 :=
  after_step 470 7 22 4 (by decide) (by decide) (Light.liftEarly Light.cs35a470u7) s35a470u12

theorem s35a470u3 : After 35 470 3 31 :=
  after_step 470 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a470u3) s35a470u7

theorem s35a470u0 : After 35 470 0 34 :=
  after_step 470 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a470u0) s35a470u3

theorem row35a470n1 : Block 35 470 1 :=
  after_row 470 34 (by decide) s35a470u0

theorem row35a469n2 : Block 35 469 2 :=
  @merge 35 469 1 1 row35a469n1 row35a470n1

theorem row35a468n3 : Block 35 468 3 :=
  @merge 35 468 1 2 row35a468n1 row35a469n2

theorem s35a471u18 : After 35 471 18 16 :=
  after_end 471 18 16 (by decide) (by decide) (Light.liftFew Light.cs35a471u18)

theorem s35a471u12 : After 35 471 12 22 :=
  after_step 471 12 16 5 (by decide) (by decide) (Light.liftEarly Light.cs35a471u12) s35a471u18

theorem s35a471u7 : After 35 471 7 27 :=
  after_step 471 7 22 4 (by decide) (by decide) (Light.liftEarly Light.cs35a471u7) s35a471u12

theorem s35a471u3 : After 35 471 3 31 :=
  after_step 471 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a471u3) s35a471u7

theorem s35a471u0 : After 35 471 0 34 :=
  after_step 471 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a471u0) s35a471u3

theorem row35a471n1 : Block 35 471 1 :=
  after_row 471 34 (by decide) s35a471u0

theorem s35a472u16 : After 35 472 16 18 :=
  after_end 472 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a472u16)

theorem s35a472u11 : After 35 472 11 23 :=
  after_step 472 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a472u11) s35a472u16

theorem s35a472u7 : After 35 472 7 27 :=
  after_step 472 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a472u7) s35a472u11

theorem s35a472u3 : After 35 472 3 31 :=
  after_step 472 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a472u3) s35a472u7

theorem s35a472u0 : After 35 472 0 34 :=
  after_step 472 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a472u0) s35a472u3

theorem row35a472n1 : Block 35 472 1 :=
  after_row 472 34 (by decide) s35a472u0

theorem s35a473u16 : After 35 473 16 18 :=
  after_end 473 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a473u16)

theorem s35a473u11 : After 35 473 11 23 :=
  after_step 473 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a473u11) s35a473u16

theorem s35a473u7 : After 35 473 7 27 :=
  after_step 473 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a473u7) s35a473u11

theorem s35a473u3 : After 35 473 3 31 :=
  after_step 473 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a473u3) s35a473u7

theorem s35a473u0 : After 35 473 0 34 :=
  after_step 473 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a473u0) s35a473u3

theorem row35a473n1 : Block 35 473 1 :=
  after_row 473 34 (by decide) s35a473u0

theorem row35a472n2 : Block 35 472 2 :=
  @merge 35 472 1 1 row35a472n1 row35a473n1

theorem row35a471n3 : Block 35 471 3 :=
  @merge 35 471 1 2 row35a471n1 row35a472n2

theorem row35a468n6 : Block 35 468 6 :=
  @merge 35 468 3 3 row35a468n3 row35a471n3

theorem s35a474u16 : After 35 474 16 18 :=
  after_end 474 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a474u16)

theorem s35a474u11 : After 35 474 11 23 :=
  after_step 474 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a474u11) s35a474u16

theorem s35a474u7 : After 35 474 7 27 :=
  after_step 474 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a474u7) s35a474u11

theorem s35a474u3 : After 35 474 3 31 :=
  after_step 474 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a474u3) s35a474u7

theorem s35a474u0 : After 35 474 0 34 :=
  after_step 474 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a474u0) s35a474u3

theorem row35a474n1 : Block 35 474 1 :=
  after_row 474 34 (by decide) s35a474u0

theorem s35a475u16 : After 35 475 16 18 :=
  after_end 475 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a475u16)

theorem s35a475u11 : After 35 475 11 23 :=
  after_step 475 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a475u11) s35a475u16

theorem s35a475u7 : After 35 475 7 27 :=
  after_step 475 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a475u7) s35a475u11

theorem s35a475u3 : After 35 475 3 31 :=
  after_step 475 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a475u3) s35a475u7

theorem s35a475u0 : After 35 475 0 34 :=
  after_step 475 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a475u0) s35a475u3

theorem row35a475n1 : Block 35 475 1 :=
  after_row 475 34 (by decide) s35a475u0

theorem s35a476u16 : After 35 476 16 18 :=
  after_end 476 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a476u16)

theorem s35a476u11 : After 35 476 11 23 :=
  after_step 476 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a476u11) s35a476u16

theorem s35a476u7 : After 35 476 7 27 :=
  after_step 476 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a476u7) s35a476u11

theorem s35a476u3 : After 35 476 3 31 :=
  after_step 476 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a476u3) s35a476u7

theorem s35a476u0 : After 35 476 0 34 :=
  after_step 476 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a476u0) s35a476u3

theorem row35a476n1 : Block 35 476 1 :=
  after_row 476 34 (by decide) s35a476u0

theorem row35a475n2 : Block 35 475 2 :=
  @merge 35 475 1 1 row35a475n1 row35a476n1

theorem row35a474n3 : Block 35 474 3 :=
  @merge 35 474 1 2 row35a474n1 row35a475n2

theorem s35a477u16 : After 35 477 16 18 :=
  after_end 477 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a477u16)

theorem s35a477u11 : After 35 477 11 23 :=
  after_step 477 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a477u11) s35a477u16

theorem s35a477u7 : After 35 477 7 27 :=
  after_step 477 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a477u7) s35a477u11

theorem s35a477u3 : After 35 477 3 31 :=
  after_step 477 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a477u3) s35a477u7

theorem s35a477u0 : After 35 477 0 34 :=
  after_step 477 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a477u0) s35a477u3

theorem row35a477n1 : Block 35 477 1 :=
  after_row 477 34 (by decide) s35a477u0

theorem s35a478u16 : After 35 478 16 18 :=
  after_end 478 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a478u16)

theorem s35a478u11 : After 35 478 11 23 :=
  after_step 478 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a478u11) s35a478u16

theorem s35a478u7 : After 35 478 7 27 :=
  after_step 478 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a478u7) s35a478u11

theorem s35a478u3 : After 35 478 3 31 :=
  after_step 478 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a478u3) s35a478u7

theorem s35a478u0 : After 35 478 0 34 :=
  after_step 478 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a478u0) s35a478u3

theorem row35a478n1 : Block 35 478 1 :=
  after_row 478 34 (by decide) s35a478u0

theorem s35a479u16 : After 35 479 16 18 :=
  after_end 479 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a479u16)

theorem s35a479u11 : After 35 479 11 23 :=
  after_step 479 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a479u11) s35a479u16

theorem s35a479u7 : After 35 479 7 27 :=
  after_step 479 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a479u7) s35a479u11

theorem s35a479u3 : After 35 479 3 31 :=
  after_step 479 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a479u3) s35a479u7

theorem s35a479u0 : After 35 479 0 34 :=
  after_step 479 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a479u0) s35a479u3

theorem row35a479n1 : Block 35 479 1 :=
  after_row 479 34 (by decide) s35a479u0

theorem row35a478n2 : Block 35 478 2 :=
  @merge 35 478 1 1 row35a478n1 row35a479n1

theorem row35a477n3 : Block 35 477 3 :=
  @merge 35 477 1 2 row35a477n1 row35a478n2

theorem row35a474n6 : Block 35 474 6 :=
  @merge 35 474 3 3 row35a474n3 row35a477n3

theorem row35a468n12 : Block 35 468 12 :=
  @merge 35 468 6 6 row35a468n6 row35a474n6

theorem row35a456n24 : Block 35 456 24 :=
  @merge 35 456 12 12 row35a456n12 row35a468n12

theorem s35a480u16 : After 35 480 16 18 :=
  after_end 480 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a480u16)

theorem s35a480u11 : After 35 480 11 23 :=
  after_step 480 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a480u11) s35a480u16

theorem s35a480u7 : After 35 480 7 27 :=
  after_step 480 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a480u7) s35a480u11

theorem s35a480u3 : After 35 480 3 31 :=
  after_step 480 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a480u3) s35a480u7

theorem s35a480u0 : After 35 480 0 34 :=
  after_step 480 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a480u0) s35a480u3

theorem row35a480n1 : Block 35 480 1 :=
  after_row 480 34 (by decide) s35a480u0

theorem s35a481u16 : After 35 481 16 18 :=
  after_end 481 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a481u16)

theorem s35a481u11 : After 35 481 11 23 :=
  after_step 481 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a481u11) s35a481u16

theorem s35a481u7 : After 35 481 7 27 :=
  after_step 481 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a481u7) s35a481u11

theorem s35a481u3 : After 35 481 3 31 :=
  after_step 481 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a481u3) s35a481u7

theorem s35a481u0 : After 35 481 0 34 :=
  after_step 481 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a481u0) s35a481u3

theorem row35a481n1 : Block 35 481 1 :=
  after_row 481 34 (by decide) s35a481u0

theorem row35a480n2 : Block 35 480 2 :=
  @merge 35 480 1 1 row35a480n1 row35a481n1

theorem s35a482u16 : After 35 482 16 18 :=
  after_end 482 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a482u16)

theorem s35a482u11 : After 35 482 11 23 :=
  after_step 482 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a482u11) s35a482u16

theorem s35a482u7 : After 35 482 7 27 :=
  after_step 482 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a482u7) s35a482u11

theorem s35a482u3 : After 35 482 3 31 :=
  after_step 482 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a482u3) s35a482u7

theorem s35a482u0 : After 35 482 0 34 :=
  after_step 482 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a482u0) s35a482u3

theorem row35a482n1 : Block 35 482 1 :=
  after_row 482 34 (by decide) s35a482u0

theorem s35a483u16 : After 35 483 16 18 :=
  after_end 483 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a483u16)

theorem s35a483u11 : After 35 483 11 23 :=
  after_step 483 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a483u11) s35a483u16

theorem s35a483u7 : After 35 483 7 27 :=
  after_step 483 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a483u7) s35a483u11

theorem s35a483u3 : After 35 483 3 31 :=
  after_step 483 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a483u3) s35a483u7

theorem s35a483u0 : After 35 483 0 34 :=
  after_step 483 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a483u0) s35a483u3

theorem row35a483n1 : Block 35 483 1 :=
  after_row 483 34 (by decide) s35a483u0

theorem s35a484u16 : After 35 484 16 18 :=
  after_end 484 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a484u16)

theorem s35a484u11 : After 35 484 11 23 :=
  after_step 484 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a484u11) s35a484u16

theorem s35a484u7 : After 35 484 7 27 :=
  after_step 484 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a484u7) s35a484u11

theorem s35a484u3 : After 35 484 3 31 :=
  after_step 484 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a484u3) s35a484u7

theorem s35a484u0 : After 35 484 0 34 :=
  after_step 484 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a484u0) s35a484u3

theorem row35a484n1 : Block 35 484 1 :=
  after_row 484 34 (by decide) s35a484u0

theorem row35a483n2 : Block 35 483 2 :=
  @merge 35 483 1 1 row35a483n1 row35a484n1

theorem row35a482n3 : Block 35 482 3 :=
  @merge 35 482 1 2 row35a482n1 row35a483n2

theorem row35a480n5 : Block 35 480 5 :=
  @merge 35 480 2 3 row35a480n2 row35a482n3

theorem s35a485u16 : After 35 485 16 18 :=
  after_end 485 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a485u16)

theorem s35a485u11 : After 35 485 11 23 :=
  after_step 485 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a485u11) s35a485u16

theorem s35a485u7 : After 35 485 7 27 :=
  after_step 485 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a485u7) s35a485u11

theorem s35a485u3 : After 35 485 3 31 :=
  after_step 485 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a485u3) s35a485u7

theorem s35a485u0 : After 35 485 0 34 :=
  after_step 485 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a485u0) s35a485u3

theorem row35a485n1 : Block 35 485 1 :=
  after_row 485 34 (by decide) s35a485u0

theorem s35a486u16 : After 35 486 16 18 :=
  after_end 486 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a486u16)

theorem s35a486u11 : After 35 486 11 23 :=
  after_step 486 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a486u11) s35a486u16

theorem s35a486u7 : After 35 486 7 27 :=
  after_step 486 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a486u7) s35a486u11

theorem s35a486u3 : After 35 486 3 31 :=
  after_step 486 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a486u3) s35a486u7

theorem s35a486u0 : After 35 486 0 34 :=
  after_step 486 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a486u0) s35a486u3

theorem row35a486n1 : Block 35 486 1 :=
  after_row 486 34 (by decide) s35a486u0

theorem s35a487u16 : After 35 487 16 18 :=
  after_end 487 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a487u16)

theorem s35a487u11 : After 35 487 11 23 :=
  after_step 487 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a487u11) s35a487u16

theorem s35a487u7 : After 35 487 7 27 :=
  after_step 487 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a487u7) s35a487u11

theorem s35a487u3 : After 35 487 3 31 :=
  after_step 487 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a487u3) s35a487u7

theorem s35a487u0 : After 35 487 0 34 :=
  after_step 487 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a487u0) s35a487u3

theorem row35a487n1 : Block 35 487 1 :=
  after_row 487 34 (by decide) s35a487u0

theorem row35a486n2 : Block 35 486 2 :=
  @merge 35 486 1 1 row35a486n1 row35a487n1

theorem row35a485n3 : Block 35 485 3 :=
  @merge 35 485 1 2 row35a485n1 row35a486n2

theorem s35a488u16 : After 35 488 16 18 :=
  after_end 488 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a488u16)

theorem s35a488u11 : After 35 488 11 23 :=
  after_step 488 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a488u11) s35a488u16

theorem s35a488u7 : After 35 488 7 27 :=
  after_step 488 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a488u7) s35a488u11

theorem s35a488u3 : After 35 488 3 31 :=
  after_step 488 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a488u3) s35a488u7

theorem s35a488u0 : After 35 488 0 34 :=
  after_step 488 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a488u0) s35a488u3

theorem row35a488n1 : Block 35 488 1 :=
  after_row 488 34 (by decide) s35a488u0

theorem s35a489u16 : After 35 489 16 18 :=
  after_end 489 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a489u16)

theorem s35a489u11 : After 35 489 11 23 :=
  after_step 489 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a489u11) s35a489u16

theorem s35a489u7 : After 35 489 7 27 :=
  after_step 489 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a489u7) s35a489u11

theorem s35a489u3 : After 35 489 3 31 :=
  after_step 489 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a489u3) s35a489u7

theorem s35a489u0 : After 35 489 0 34 :=
  after_step 489 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a489u0) s35a489u3

theorem row35a489n1 : Block 35 489 1 :=
  after_row 489 34 (by decide) s35a489u0

theorem s35a490u16 : After 35 490 16 18 :=
  after_end 490 16 18 (by decide) (by decide) (Light.liftFew Light.cs35a490u16)

theorem s35a490u11 : After 35 490 11 23 :=
  after_step 490 11 18 4 (by decide) (by decide) (Light.liftEarly Light.cs35a490u11) s35a490u16

theorem s35a490u7 : After 35 490 7 27 :=
  after_step 490 7 23 3 (by decide) (by decide) (Light.liftEarly Light.cs35a490u7) s35a490u11

theorem s35a490u3 : After 35 490 3 31 :=
  after_step 490 3 27 3 (by decide) (by decide) (Light.liftEarly Light.cs35a490u3) s35a490u7

theorem s35a490u0 : After 35 490 0 34 :=
  after_step 490 0 31 2 (by decide) (by decide) (Light.liftEarly Light.cs35a490u0) s35a490u3

theorem row35a490n1 : Block 35 490 1 :=
  after_row 490 34 (by decide) s35a490u0

theorem row35a489n2 : Block 35 489 2 :=
  @merge 35 489 1 1 row35a489n1 row35a490n1

theorem row35a488n3 : Block 35 488 3 :=
  @merge 35 488 1 2 row35a488n1 row35a489n2

theorem row35a485n6 : Block 35 485 6 :=
  @merge 35 485 3 3 row35a485n3 row35a488n3

theorem row35a480n11 : Block 35 480 11 :=
  @merge 35 480 5 6 row35a480n5 row35a485n6

theorem row35a72n48 : Block 35 72 48 :=
  @merge 35 72 24 24 row35a72n24 row35a96n24

theorem row35a120n48 : Block 35 120 48 :=
  @merge 35 120 24 24 row35a120n24 row35a144n24

theorem row35a72n96 : Block 35 72 96 :=
  @merge 35 72 48 48 row35a72n48 row35a120n48

theorem row35a168n48 : Block 35 168 48 :=
  @merge 35 168 24 24 row35a168n24 row35a192n24

theorem row35a240n48 : Block 35 240 48 :=
  @merge 35 240 24 24 row35a240n24 row35a264n24

theorem row35a216n72 : Block 35 216 72 :=
  @merge 35 216 24 48 row35a216n24 row35a240n48

theorem row35a168n120 : Block 35 168 120 :=
  @merge 35 168 48 72 row35a168n48 row35a216n72

theorem row35a72n216 : Block 35 72 216 :=
  @merge 35 72 96 120 row35a72n96 row35a168n120

theorem row35a288n48 : Block 35 288 48 :=
  @merge 35 288 24 24 row35a288n24 row35a312n24

theorem row35a336n48 : Block 35 336 48 :=
  @merge 35 336 24 24 row35a336n24 row35a360n24

theorem row35a288n96 : Block 35 288 96 :=
  @merge 35 288 48 48 row35a288n48 row35a336n48

theorem row35a384n48 : Block 35 384 48 :=
  @merge 35 384 24 24 row35a384n24 row35a408n24

theorem row35a456n35 : Block 35 456 35 :=
  @merge 35 456 24 11 row35a456n24 row35a480n11

theorem row35a432n59 : Block 35 432 59 :=
  @merge 35 432 24 35 row35a432n24 row35a456n35

theorem row35a384n107 : Block 35 384 107 :=
  @merge 35 384 48 59 row35a384n48 row35a432n59

theorem row35a288n203 : Block 35 288 203 :=
  @merge 35 288 96 107 row35a288n96 row35a384n107

theorem row35a72n419 : Block 35 72 419 :=
  @merge 35 72 216 203 row35a72n216 row35a288n203

end PathPeriods.SearchBatch
