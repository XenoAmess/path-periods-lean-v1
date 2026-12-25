module

public import PathPeriods.LightProof
public import PathPeriods.DataM36A74N24
public import PathPeriods.DataM36A98N24
public import PathPeriods.DataM36A122N24
public import PathPeriods.DataM36A146N24
public import PathPeriods.DataM36A170N24
public import PathPeriods.DataM36A194N24
public import PathPeriods.DataM36A218N24
public import PathPeriods.DataM36A242N24
public import PathPeriods.DataM36A266N24
public import PathPeriods.DataM36A290N24
public import PathPeriods.DataM36A314N24
public import PathPeriods.DataM36A338N24
public import PathPeriods.DataM36A362N24
public import PathPeriods.DataM36A386N24
public import PathPeriods.DataM36A410N24
public import PathPeriods.DataM36A434N24
public import PathPeriods.DataM36A458N24
public import PathPeriods.DataM36A482N8
public import PathPeriods.JoinM36A490N15

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s36a74u0 : After 36 74 0 35 :=
  after_end 74 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a74u0)

theorem row36a74n1 : Block 36 74 1 :=
  after_row 74 35 (by decide) s36a74u0

theorem s36a75u0 : After 36 75 0 35 :=
  after_end 75 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a75u0)

theorem row36a75n1 : Block 36 75 1 :=
  after_row 75 35 (by decide) s36a75u0

theorem s36a76u0 : After 36 76 0 35 :=
  after_end 76 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a76u0)

theorem row36a76n1 : Block 36 76 1 :=
  after_row 76 35 (by decide) s36a76u0

theorem row36a75n2 : Block 36 75 2 :=
  @merge 36 75 1 1 row36a75n1 row36a76n1

theorem row36a74n3 : Block 36 74 3 :=
  @merge 36 74 1 2 row36a74n1 row36a75n2

theorem s36a77u0 : After 36 77 0 35 :=
  after_end 77 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a77u0)

theorem row36a77n1 : Block 36 77 1 :=
  after_row 77 35 (by decide) s36a77u0

theorem s36a78u0 : After 36 78 0 35 :=
  after_end 78 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a78u0)

theorem row36a78n1 : Block 36 78 1 :=
  after_row 78 35 (by decide) s36a78u0

theorem s36a79u0 : After 36 79 0 35 :=
  after_end 79 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a79u0)

theorem row36a79n1 : Block 36 79 1 :=
  after_row 79 35 (by decide) s36a79u0

theorem row36a78n2 : Block 36 78 2 :=
  @merge 36 78 1 1 row36a78n1 row36a79n1

theorem row36a77n3 : Block 36 77 3 :=
  @merge 36 77 1 2 row36a77n1 row36a78n2

theorem row36a74n6 : Block 36 74 6 :=
  @merge 36 74 3 3 row36a74n3 row36a77n3

theorem s36a80u0 : After 36 80 0 35 :=
  after_end 80 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a80u0)

theorem row36a80n1 : Block 36 80 1 :=
  after_row 80 35 (by decide) s36a80u0

theorem s36a81u0 : After 36 81 0 35 :=
  after_end 81 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a81u0)

theorem row36a81n1 : Block 36 81 1 :=
  after_row 81 35 (by decide) s36a81u0

theorem s36a82u0 : After 36 82 0 35 :=
  after_end 82 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a82u0)

theorem row36a82n1 : Block 36 82 1 :=
  after_row 82 35 (by decide) s36a82u0

theorem row36a81n2 : Block 36 81 2 :=
  @merge 36 81 1 1 row36a81n1 row36a82n1

theorem row36a80n3 : Block 36 80 3 :=
  @merge 36 80 1 2 row36a80n1 row36a81n2

theorem s36a83u0 : After 36 83 0 35 :=
  after_end 83 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a83u0)

theorem row36a83n1 : Block 36 83 1 :=
  after_row 83 35 (by decide) s36a83u0

theorem s36a84u0 : After 36 84 0 35 :=
  after_end 84 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a84u0)

theorem row36a84n1 : Block 36 84 1 :=
  after_row 84 35 (by decide) s36a84u0

theorem s36a85u0 : After 36 85 0 35 :=
  after_end 85 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a85u0)

theorem row36a85n1 : Block 36 85 1 :=
  after_row 85 35 (by decide) s36a85u0

theorem row36a84n2 : Block 36 84 2 :=
  @merge 36 84 1 1 row36a84n1 row36a85n1

theorem row36a83n3 : Block 36 83 3 :=
  @merge 36 83 1 2 row36a83n1 row36a84n2

theorem row36a80n6 : Block 36 80 6 :=
  @merge 36 80 3 3 row36a80n3 row36a83n3

theorem row36a74n12 : Block 36 74 12 :=
  @merge 36 74 6 6 row36a74n6 row36a80n6

theorem s36a86u0 : After 36 86 0 35 :=
  after_end 86 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a86u0)

theorem row36a86n1 : Block 36 86 1 :=
  after_row 86 35 (by decide) s36a86u0

theorem s36a87u0 : After 36 87 0 35 :=
  after_end 87 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a87u0)

theorem row36a87n1 : Block 36 87 1 :=
  after_row 87 35 (by decide) s36a87u0

theorem s36a88u0 : After 36 88 0 35 :=
  after_end 88 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a88u0)

theorem row36a88n1 : Block 36 88 1 :=
  after_row 88 35 (by decide) s36a88u0

theorem row36a87n2 : Block 36 87 2 :=
  @merge 36 87 1 1 row36a87n1 row36a88n1

theorem row36a86n3 : Block 36 86 3 :=
  @merge 36 86 1 2 row36a86n1 row36a87n2

theorem s36a89u0 : After 36 89 0 35 :=
  after_end 89 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a89u0)

theorem row36a89n1 : Block 36 89 1 :=
  after_row 89 35 (by decide) s36a89u0

theorem s36a90u0 : After 36 90 0 35 :=
  after_end 90 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a90u0)

theorem row36a90n1 : Block 36 90 1 :=
  after_row 90 35 (by decide) s36a90u0

theorem s36a91u0 : After 36 91 0 35 :=
  after_end 91 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a91u0)

theorem row36a91n1 : Block 36 91 1 :=
  after_row 91 35 (by decide) s36a91u0

theorem row36a90n2 : Block 36 90 2 :=
  @merge 36 90 1 1 row36a90n1 row36a91n1

theorem row36a89n3 : Block 36 89 3 :=
  @merge 36 89 1 2 row36a89n1 row36a90n2

theorem row36a86n6 : Block 36 86 6 :=
  @merge 36 86 3 3 row36a86n3 row36a89n3

theorem s36a92u0 : After 36 92 0 35 :=
  after_end 92 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a92u0)

theorem row36a92n1 : Block 36 92 1 :=
  after_row 92 35 (by decide) s36a92u0

theorem s36a93u0 : After 36 93 0 35 :=
  after_end 93 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a93u0)

theorem row36a93n1 : Block 36 93 1 :=
  after_row 93 35 (by decide) s36a93u0

theorem s36a94u0 : After 36 94 0 35 :=
  after_end 94 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a94u0)

theorem row36a94n1 : Block 36 94 1 :=
  after_row 94 35 (by decide) s36a94u0

theorem row36a93n2 : Block 36 93 2 :=
  @merge 36 93 1 1 row36a93n1 row36a94n1

theorem row36a92n3 : Block 36 92 3 :=
  @merge 36 92 1 2 row36a92n1 row36a93n2

theorem s36a95u0 : After 36 95 0 35 :=
  after_end 95 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a95u0)

theorem row36a95n1 : Block 36 95 1 :=
  after_row 95 35 (by decide) s36a95u0

theorem s36a96u0 : After 36 96 0 35 :=
  after_end 96 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a96u0)

theorem row36a96n1 : Block 36 96 1 :=
  after_row 96 35 (by decide) s36a96u0

theorem s36a97u0 : After 36 97 0 35 :=
  after_end 97 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a97u0)

theorem row36a97n1 : Block 36 97 1 :=
  after_row 97 35 (by decide) s36a97u0

theorem row36a96n2 : Block 36 96 2 :=
  @merge 36 96 1 1 row36a96n1 row36a97n1

theorem row36a95n3 : Block 36 95 3 :=
  @merge 36 95 1 2 row36a95n1 row36a96n2

theorem row36a92n6 : Block 36 92 6 :=
  @merge 36 92 3 3 row36a92n3 row36a95n3

theorem row36a86n12 : Block 36 86 12 :=
  @merge 36 86 6 6 row36a86n6 row36a92n6

theorem row36a74n24 : Block 36 74 24 :=
  @merge 36 74 12 12 row36a74n12 row36a86n12

theorem s36a98u0 : After 36 98 0 35 :=
  after_end 98 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a98u0)

theorem row36a98n1 : Block 36 98 1 :=
  after_row 98 35 (by decide) s36a98u0

theorem s36a99u0 : After 36 99 0 35 :=
  after_end 99 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a99u0)

theorem row36a99n1 : Block 36 99 1 :=
  after_row 99 35 (by decide) s36a99u0

theorem s36a100u0 : After 36 100 0 35 :=
  after_end 100 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a100u0)

theorem row36a100n1 : Block 36 100 1 :=
  after_row 100 35 (by decide) s36a100u0

theorem row36a99n2 : Block 36 99 2 :=
  @merge 36 99 1 1 row36a99n1 row36a100n1

theorem row36a98n3 : Block 36 98 3 :=
  @merge 36 98 1 2 row36a98n1 row36a99n2

theorem s36a101u0 : After 36 101 0 35 :=
  after_end 101 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a101u0)

theorem row36a101n1 : Block 36 101 1 :=
  after_row 101 35 (by decide) s36a101u0

theorem s36a102u0 : After 36 102 0 35 :=
  after_end 102 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a102u0)

theorem row36a102n1 : Block 36 102 1 :=
  after_row 102 35 (by decide) s36a102u0

theorem s36a103u0 : After 36 103 0 35 :=
  after_end 103 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a103u0)

theorem row36a103n1 : Block 36 103 1 :=
  after_row 103 35 (by decide) s36a103u0

theorem row36a102n2 : Block 36 102 2 :=
  @merge 36 102 1 1 row36a102n1 row36a103n1

theorem row36a101n3 : Block 36 101 3 :=
  @merge 36 101 1 2 row36a101n1 row36a102n2

theorem row36a98n6 : Block 36 98 6 :=
  @merge 36 98 3 3 row36a98n3 row36a101n3

theorem s36a104u0 : After 36 104 0 35 :=
  after_end 104 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a104u0)

theorem row36a104n1 : Block 36 104 1 :=
  after_row 104 35 (by decide) s36a104u0

theorem s36a105u0 : After 36 105 0 35 :=
  after_end 105 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a105u0)

theorem row36a105n1 : Block 36 105 1 :=
  after_row 105 35 (by decide) s36a105u0

theorem s36a106u0 : After 36 106 0 35 :=
  after_end 106 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a106u0)

theorem row36a106n1 : Block 36 106 1 :=
  after_row 106 35 (by decide) s36a106u0

theorem row36a105n2 : Block 36 105 2 :=
  @merge 36 105 1 1 row36a105n1 row36a106n1

theorem row36a104n3 : Block 36 104 3 :=
  @merge 36 104 1 2 row36a104n1 row36a105n2

theorem s36a107u0 : After 36 107 0 35 :=
  after_end 107 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a107u0)

theorem row36a107n1 : Block 36 107 1 :=
  after_row 107 35 (by decide) s36a107u0

theorem s36a108u0 : After 36 108 0 35 :=
  after_end 108 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a108u0)

theorem row36a108n1 : Block 36 108 1 :=
  after_row 108 35 (by decide) s36a108u0

theorem s36a109u0 : After 36 109 0 35 :=
  after_end 109 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a109u0)

theorem row36a109n1 : Block 36 109 1 :=
  after_row 109 35 (by decide) s36a109u0

theorem row36a108n2 : Block 36 108 2 :=
  @merge 36 108 1 1 row36a108n1 row36a109n1

theorem row36a107n3 : Block 36 107 3 :=
  @merge 36 107 1 2 row36a107n1 row36a108n2

theorem row36a104n6 : Block 36 104 6 :=
  @merge 36 104 3 3 row36a104n3 row36a107n3

theorem row36a98n12 : Block 36 98 12 :=
  @merge 36 98 6 6 row36a98n6 row36a104n6

theorem s36a110u0 : After 36 110 0 35 :=
  after_end 110 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a110u0)

theorem row36a110n1 : Block 36 110 1 :=
  after_row 110 35 (by decide) s36a110u0

theorem s36a111u0 : After 36 111 0 35 :=
  after_end 111 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a111u0)

theorem row36a111n1 : Block 36 111 1 :=
  after_row 111 35 (by decide) s36a111u0

theorem s36a112u0 : After 36 112 0 35 :=
  after_end 112 0 35 (by decide) (by decide) (Light.liftFew Light.cs36a112u0)

theorem row36a112n1 : Block 36 112 1 :=
  after_row 112 35 (by decide) s36a112u0

theorem row36a111n2 : Block 36 111 2 :=
  @merge 36 111 1 1 row36a111n1 row36a112n1

theorem row36a110n3 : Block 36 110 3 :=
  @merge 36 110 1 2 row36a110n1 row36a111n2

theorem s36a113u12 : After 36 113 12 23 :=
  after_end 113 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a113u12)

theorem s36a113u0 : After 36 113 0 35 :=
  after_step 113 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a113u0) s36a113u12

theorem row36a113n1 : Block 36 113 1 :=
  after_row 113 35 (by decide) s36a113u0

theorem s36a114u12 : After 36 114 12 23 :=
  after_end 114 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a114u12)

theorem s36a114u0 : After 36 114 0 35 :=
  after_step 114 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a114u0) s36a114u12

theorem row36a114n1 : Block 36 114 1 :=
  after_row 114 35 (by decide) s36a114u0

theorem s36a115u12 : After 36 115 12 23 :=
  after_end 115 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a115u12)

theorem s36a115u0 : After 36 115 0 35 :=
  after_step 115 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a115u0) s36a115u12

theorem row36a115n1 : Block 36 115 1 :=
  after_row 115 35 (by decide) s36a115u0

theorem row36a114n2 : Block 36 114 2 :=
  @merge 36 114 1 1 row36a114n1 row36a115n1

theorem row36a113n3 : Block 36 113 3 :=
  @merge 36 113 1 2 row36a113n1 row36a114n2

theorem row36a110n6 : Block 36 110 6 :=
  @merge 36 110 3 3 row36a110n3 row36a113n3

theorem s36a116u12 : After 36 116 12 23 :=
  after_end 116 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a116u12)

theorem s36a116u0 : After 36 116 0 35 :=
  after_step 116 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a116u0) s36a116u12

theorem row36a116n1 : Block 36 116 1 :=
  after_row 116 35 (by decide) s36a116u0

theorem s36a117u12 : After 36 117 12 23 :=
  after_end 117 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a117u12)

theorem s36a117u0 : After 36 117 0 35 :=
  after_step 117 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a117u0) s36a117u12

theorem row36a117n1 : Block 36 117 1 :=
  after_row 117 35 (by decide) s36a117u0

theorem s36a118u12 : After 36 118 12 23 :=
  after_end 118 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a118u12)

theorem s36a118u0 : After 36 118 0 35 :=
  after_step 118 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a118u0) s36a118u12

theorem row36a118n1 : Block 36 118 1 :=
  after_row 118 35 (by decide) s36a118u0

theorem row36a117n2 : Block 36 117 2 :=
  @merge 36 117 1 1 row36a117n1 row36a118n1

theorem row36a116n3 : Block 36 116 3 :=
  @merge 36 116 1 2 row36a116n1 row36a117n2

theorem s36a119u12 : After 36 119 12 23 :=
  after_end 119 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a119u12)

theorem s36a119u0 : After 36 119 0 35 :=
  after_step 119 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a119u0) s36a119u12

theorem row36a119n1 : Block 36 119 1 :=
  after_row 119 35 (by decide) s36a119u0

theorem s36a120u12 : After 36 120 12 23 :=
  after_end 120 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a120u12)

theorem s36a120u0 : After 36 120 0 35 :=
  after_step 120 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a120u0) s36a120u12

theorem row36a120n1 : Block 36 120 1 :=
  after_row 120 35 (by decide) s36a120u0

theorem s36a121u12 : After 36 121 12 23 :=
  after_end 121 12 23 (by decide) (by decide) (Light.liftFew Light.cs36a121u12)

theorem s36a121u0 : After 36 121 0 35 :=
  after_step 121 0 23 11 (by decide) (by decide) (Light.liftEarly Light.cs36a121u0) s36a121u12

theorem row36a121n1 : Block 36 121 1 :=
  after_row 121 35 (by decide) s36a121u0

theorem row36a120n2 : Block 36 120 2 :=
  @merge 36 120 1 1 row36a120n1 row36a121n1

theorem row36a119n3 : Block 36 119 3 :=
  @merge 36 119 1 2 row36a119n1 row36a120n2

theorem row36a116n6 : Block 36 116 6 :=
  @merge 36 116 3 3 row36a116n3 row36a119n3

theorem row36a110n12 : Block 36 110 12 :=
  @merge 36 110 6 6 row36a110n6 row36a116n6

theorem row36a98n24 : Block 36 98 24 :=
  @merge 36 98 12 12 row36a98n12 row36a110n12

theorem s36a122u11 : After 36 122 11 24 :=
  after_end 122 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a122u11)

theorem s36a122u0 : After 36 122 0 35 :=
  after_step 122 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a122u0) s36a122u11

theorem row36a122n1 : Block 36 122 1 :=
  after_row 122 35 (by decide) s36a122u0

theorem s36a123u11 : After 36 123 11 24 :=
  after_end 123 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a123u11)

theorem s36a123u0 : After 36 123 0 35 :=
  after_step 123 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a123u0) s36a123u11

theorem row36a123n1 : Block 36 123 1 :=
  after_row 123 35 (by decide) s36a123u0

theorem s36a124u11 : After 36 124 11 24 :=
  after_end 124 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a124u11)

theorem s36a124u0 : After 36 124 0 35 :=
  after_step 124 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a124u0) s36a124u11

theorem row36a124n1 : Block 36 124 1 :=
  after_row 124 35 (by decide) s36a124u0

theorem row36a123n2 : Block 36 123 2 :=
  @merge 36 123 1 1 row36a123n1 row36a124n1

theorem row36a122n3 : Block 36 122 3 :=
  @merge 36 122 1 2 row36a122n1 row36a123n2

theorem s36a125u11 : After 36 125 11 24 :=
  after_end 125 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a125u11)

theorem s36a125u0 : After 36 125 0 35 :=
  after_step 125 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a125u0) s36a125u11

theorem row36a125n1 : Block 36 125 1 :=
  after_row 125 35 (by decide) s36a125u0

theorem s36a126u11 : After 36 126 11 24 :=
  after_end 126 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a126u11)

theorem s36a126u0 : After 36 126 0 35 :=
  after_step 126 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a126u0) s36a126u11

theorem row36a126n1 : Block 36 126 1 :=
  after_row 126 35 (by decide) s36a126u0

theorem s36a127u11 : After 36 127 11 24 :=
  after_end 127 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a127u11)

theorem s36a127u0 : After 36 127 0 35 :=
  after_step 127 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a127u0) s36a127u11

theorem row36a127n1 : Block 36 127 1 :=
  after_row 127 35 (by decide) s36a127u0

theorem row36a126n2 : Block 36 126 2 :=
  @merge 36 126 1 1 row36a126n1 row36a127n1

theorem row36a125n3 : Block 36 125 3 :=
  @merge 36 125 1 2 row36a125n1 row36a126n2

theorem row36a122n6 : Block 36 122 6 :=
  @merge 36 122 3 3 row36a122n3 row36a125n3

theorem s36a128u11 : After 36 128 11 24 :=
  after_end 128 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a128u11)

theorem s36a128u0 : After 36 128 0 35 :=
  after_step 128 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a128u0) s36a128u11

theorem row36a128n1 : Block 36 128 1 :=
  after_row 128 35 (by decide) s36a128u0

theorem s36a129u11 : After 36 129 11 24 :=
  after_end 129 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a129u11)

theorem s36a129u0 : After 36 129 0 35 :=
  after_step 129 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a129u0) s36a129u11

theorem row36a129n1 : Block 36 129 1 :=
  after_row 129 35 (by decide) s36a129u0

theorem s36a130u11 : After 36 130 11 24 :=
  after_end 130 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a130u11)

theorem s36a130u0 : After 36 130 0 35 :=
  after_step 130 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a130u0) s36a130u11

theorem row36a130n1 : Block 36 130 1 :=
  after_row 130 35 (by decide) s36a130u0

theorem row36a129n2 : Block 36 129 2 :=
  @merge 36 129 1 1 row36a129n1 row36a130n1

theorem row36a128n3 : Block 36 128 3 :=
  @merge 36 128 1 2 row36a128n1 row36a129n2

theorem s36a131u11 : After 36 131 11 24 :=
  after_end 131 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a131u11)

theorem s36a131u0 : After 36 131 0 35 :=
  after_step 131 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a131u0) s36a131u11

theorem row36a131n1 : Block 36 131 1 :=
  after_row 131 35 (by decide) s36a131u0

theorem s36a132u11 : After 36 132 11 24 :=
  after_end 132 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a132u11)

theorem s36a132u0 : After 36 132 0 35 :=
  after_step 132 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a132u0) s36a132u11

theorem row36a132n1 : Block 36 132 1 :=
  after_row 132 35 (by decide) s36a132u0

theorem s36a133u11 : After 36 133 11 24 :=
  after_end 133 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a133u11)

theorem s36a133u0 : After 36 133 0 35 :=
  after_step 133 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a133u0) s36a133u11

theorem row36a133n1 : Block 36 133 1 :=
  after_row 133 35 (by decide) s36a133u0

theorem row36a132n2 : Block 36 132 2 :=
  @merge 36 132 1 1 row36a132n1 row36a133n1

theorem row36a131n3 : Block 36 131 3 :=
  @merge 36 131 1 2 row36a131n1 row36a132n2

theorem row36a128n6 : Block 36 128 6 :=
  @merge 36 128 3 3 row36a128n3 row36a131n3

theorem row36a122n12 : Block 36 122 12 :=
  @merge 36 122 6 6 row36a122n6 row36a128n6

theorem s36a134u11 : After 36 134 11 24 :=
  after_end 134 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a134u11)

theorem s36a134u0 : After 36 134 0 35 :=
  after_step 134 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a134u0) s36a134u11

theorem row36a134n1 : Block 36 134 1 :=
  after_row 134 35 (by decide) s36a134u0

theorem s36a135u11 : After 36 135 11 24 :=
  after_end 135 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a135u11)

theorem s36a135u0 : After 36 135 0 35 :=
  after_step 135 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a135u0) s36a135u11

theorem row36a135n1 : Block 36 135 1 :=
  after_row 135 35 (by decide) s36a135u0

theorem s36a136u11 : After 36 136 11 24 :=
  after_end 136 11 24 (by decide) (by decide) (Light.liftFew Light.cs36a136u11)

theorem s36a136u0 : After 36 136 0 35 :=
  after_step 136 0 24 10 (by decide) (by decide) (Light.liftEarly Light.cs36a136u0) s36a136u11

theorem row36a136n1 : Block 36 136 1 :=
  after_row 136 35 (by decide) s36a136u0

theorem row36a135n2 : Block 36 135 2 :=
  @merge 36 135 1 1 row36a135n1 row36a136n1

theorem row36a134n3 : Block 36 134 3 :=
  @merge 36 134 1 2 row36a134n1 row36a135n2

theorem s36a137u10 : After 36 137 10 25 :=
  after_end 137 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a137u10)

theorem s36a137u0 : After 36 137 0 35 :=
  after_step 137 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a137u0) s36a137u10

theorem row36a137n1 : Block 36 137 1 :=
  after_row 137 35 (by decide) s36a137u0

theorem s36a138u10 : After 36 138 10 25 :=
  after_end 138 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a138u10)

theorem s36a138u0 : After 36 138 0 35 :=
  after_step 138 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a138u0) s36a138u10

theorem row36a138n1 : Block 36 138 1 :=
  after_row 138 35 (by decide) s36a138u0

theorem s36a139u10 : After 36 139 10 25 :=
  after_end 139 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a139u10)

theorem s36a139u0 : After 36 139 0 35 :=
  after_step 139 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a139u0) s36a139u10

theorem row36a139n1 : Block 36 139 1 :=
  after_row 139 35 (by decide) s36a139u0

theorem row36a138n2 : Block 36 138 2 :=
  @merge 36 138 1 1 row36a138n1 row36a139n1

theorem row36a137n3 : Block 36 137 3 :=
  @merge 36 137 1 2 row36a137n1 row36a138n2

theorem row36a134n6 : Block 36 134 6 :=
  @merge 36 134 3 3 row36a134n3 row36a137n3

theorem s36a140u10 : After 36 140 10 25 :=
  after_end 140 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a140u10)

theorem s36a140u0 : After 36 140 0 35 :=
  after_step 140 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a140u0) s36a140u10

theorem row36a140n1 : Block 36 140 1 :=
  after_row 140 35 (by decide) s36a140u0

theorem s36a141u10 : After 36 141 10 25 :=
  after_end 141 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a141u10)

theorem s36a141u0 : After 36 141 0 35 :=
  after_step 141 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a141u0) s36a141u10

theorem row36a141n1 : Block 36 141 1 :=
  after_row 141 35 (by decide) s36a141u0

theorem s36a142u10 : After 36 142 10 25 :=
  after_end 142 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a142u10)

theorem s36a142u0 : After 36 142 0 35 :=
  after_step 142 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a142u0) s36a142u10

theorem row36a142n1 : Block 36 142 1 :=
  after_row 142 35 (by decide) s36a142u0

theorem row36a141n2 : Block 36 141 2 :=
  @merge 36 141 1 1 row36a141n1 row36a142n1

theorem row36a140n3 : Block 36 140 3 :=
  @merge 36 140 1 2 row36a140n1 row36a141n2

theorem s36a143u10 : After 36 143 10 25 :=
  after_end 143 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a143u10)

theorem s36a143u0 : After 36 143 0 35 :=
  after_step 143 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a143u0) s36a143u10

theorem row36a143n1 : Block 36 143 1 :=
  after_row 143 35 (by decide) s36a143u0

theorem s36a144u10 : After 36 144 10 25 :=
  after_end 144 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a144u10)

theorem s36a144u0 : After 36 144 0 35 :=
  after_step 144 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a144u0) s36a144u10

theorem row36a144n1 : Block 36 144 1 :=
  after_row 144 35 (by decide) s36a144u0

theorem s36a145u10 : After 36 145 10 25 :=
  after_end 145 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a145u10)

theorem s36a145u0 : After 36 145 0 35 :=
  after_step 145 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a145u0) s36a145u10

theorem row36a145n1 : Block 36 145 1 :=
  after_row 145 35 (by decide) s36a145u0

theorem row36a144n2 : Block 36 144 2 :=
  @merge 36 144 1 1 row36a144n1 row36a145n1

theorem row36a143n3 : Block 36 143 3 :=
  @merge 36 143 1 2 row36a143n1 row36a144n2

theorem row36a140n6 : Block 36 140 6 :=
  @merge 36 140 3 3 row36a140n3 row36a143n3

theorem row36a134n12 : Block 36 134 12 :=
  @merge 36 134 6 6 row36a134n6 row36a140n6

theorem row36a122n24 : Block 36 122 24 :=
  @merge 36 122 12 12 row36a122n12 row36a134n12

theorem s36a146u10 : After 36 146 10 25 :=
  after_end 146 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a146u10)

theorem s36a146u0 : After 36 146 0 35 :=
  after_step 146 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a146u0) s36a146u10

theorem row36a146n1 : Block 36 146 1 :=
  after_row 146 35 (by decide) s36a146u0

theorem s36a147u10 : After 36 147 10 25 :=
  after_end 147 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a147u10)

theorem s36a147u0 : After 36 147 0 35 :=
  after_step 147 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a147u0) s36a147u10

theorem row36a147n1 : Block 36 147 1 :=
  after_row 147 35 (by decide) s36a147u0

theorem s36a148u10 : After 36 148 10 25 :=
  after_end 148 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a148u10)

theorem s36a148u0 : After 36 148 0 35 :=
  after_step 148 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a148u0) s36a148u10

theorem row36a148n1 : Block 36 148 1 :=
  after_row 148 35 (by decide) s36a148u0

theorem row36a147n2 : Block 36 147 2 :=
  @merge 36 147 1 1 row36a147n1 row36a148n1

theorem row36a146n3 : Block 36 146 3 :=
  @merge 36 146 1 2 row36a146n1 row36a147n2

theorem s36a149u10 : After 36 149 10 25 :=
  after_end 149 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a149u10)

theorem s36a149u0 : After 36 149 0 35 :=
  after_step 149 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a149u0) s36a149u10

theorem row36a149n1 : Block 36 149 1 :=
  after_row 149 35 (by decide) s36a149u0

theorem s36a150u10 : After 36 150 10 25 :=
  after_end 150 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a150u10)

theorem s36a150u0 : After 36 150 0 35 :=
  after_step 150 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a150u0) s36a150u10

theorem row36a150n1 : Block 36 150 1 :=
  after_row 150 35 (by decide) s36a150u0

theorem s36a151u10 : After 36 151 10 25 :=
  after_end 151 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a151u10)

theorem s36a151u0 : After 36 151 0 35 :=
  after_step 151 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a151u0) s36a151u10

theorem row36a151n1 : Block 36 151 1 :=
  after_row 151 35 (by decide) s36a151u0

theorem row36a150n2 : Block 36 150 2 :=
  @merge 36 150 1 1 row36a150n1 row36a151n1

theorem row36a149n3 : Block 36 149 3 :=
  @merge 36 149 1 2 row36a149n1 row36a150n2

theorem row36a146n6 : Block 36 146 6 :=
  @merge 36 146 3 3 row36a146n3 row36a149n3

theorem s36a152u10 : After 36 152 10 25 :=
  after_end 152 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a152u10)

theorem s36a152u0 : After 36 152 0 35 :=
  after_step 152 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a152u0) s36a152u10

theorem row36a152n1 : Block 36 152 1 :=
  after_row 152 35 (by decide) s36a152u0

theorem s36a153u10 : After 36 153 10 25 :=
  after_end 153 10 25 (by decide) (by decide) (Light.liftFew Light.cs36a153u10)

theorem s36a153u0 : After 36 153 0 35 :=
  after_step 153 0 25 9 (by decide) (by decide) (Light.liftEarly Light.cs36a153u0) s36a153u10

theorem row36a153n1 : Block 36 153 1 :=
  after_row 153 35 (by decide) s36a153u0

theorem s36a154u9 : After 36 154 9 26 :=
  after_end 154 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a154u9)

theorem s36a154u0 : After 36 154 0 35 :=
  after_step 154 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a154u0) s36a154u9

theorem row36a154n1 : Block 36 154 1 :=
  after_row 154 35 (by decide) s36a154u0

theorem row36a153n2 : Block 36 153 2 :=
  @merge 36 153 1 1 row36a153n1 row36a154n1

theorem row36a152n3 : Block 36 152 3 :=
  @merge 36 152 1 2 row36a152n1 row36a153n2

theorem s36a155u9 : After 36 155 9 26 :=
  after_end 155 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a155u9)

theorem s36a155u0 : After 36 155 0 35 :=
  after_step 155 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a155u0) s36a155u9

theorem row36a155n1 : Block 36 155 1 :=
  after_row 155 35 (by decide) s36a155u0

theorem s36a156u9 : After 36 156 9 26 :=
  after_end 156 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a156u9)

theorem s36a156u0 : After 36 156 0 35 :=
  after_step 156 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a156u0) s36a156u9

theorem row36a156n1 : Block 36 156 1 :=
  after_row 156 35 (by decide) s36a156u0

theorem s36a157u9 : After 36 157 9 26 :=
  after_end 157 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a157u9)

theorem s36a157u0 : After 36 157 0 35 :=
  after_step 157 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a157u0) s36a157u9

theorem row36a157n1 : Block 36 157 1 :=
  after_row 157 35 (by decide) s36a157u0

theorem row36a156n2 : Block 36 156 2 :=
  @merge 36 156 1 1 row36a156n1 row36a157n1

theorem row36a155n3 : Block 36 155 3 :=
  @merge 36 155 1 2 row36a155n1 row36a156n2

theorem row36a152n6 : Block 36 152 6 :=
  @merge 36 152 3 3 row36a152n3 row36a155n3

theorem row36a146n12 : Block 36 146 12 :=
  @merge 36 146 6 6 row36a146n6 row36a152n6

theorem s36a158u9 : After 36 158 9 26 :=
  after_end 158 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a158u9)

theorem s36a158u0 : After 36 158 0 35 :=
  after_step 158 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a158u0) s36a158u9

theorem row36a158n1 : Block 36 158 1 :=
  after_row 158 35 (by decide) s36a158u0

theorem s36a159u9 : After 36 159 9 26 :=
  after_end 159 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a159u9)

theorem s36a159u0 : After 36 159 0 35 :=
  after_step 159 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a159u0) s36a159u9

theorem row36a159n1 : Block 36 159 1 :=
  after_row 159 35 (by decide) s36a159u0

theorem s36a160u9 : After 36 160 9 26 :=
  after_end 160 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a160u9)

theorem s36a160u0 : After 36 160 0 35 :=
  after_step 160 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a160u0) s36a160u9

theorem row36a160n1 : Block 36 160 1 :=
  after_row 160 35 (by decide) s36a160u0

theorem row36a159n2 : Block 36 159 2 :=
  @merge 36 159 1 1 row36a159n1 row36a160n1

theorem row36a158n3 : Block 36 158 3 :=
  @merge 36 158 1 2 row36a158n1 row36a159n2

theorem s36a161u9 : After 36 161 9 26 :=
  after_end 161 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a161u9)

theorem s36a161u0 : After 36 161 0 35 :=
  after_step 161 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a161u0) s36a161u9

theorem row36a161n1 : Block 36 161 1 :=
  after_row 161 35 (by decide) s36a161u0

theorem s36a162u9 : After 36 162 9 26 :=
  after_end 162 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a162u9)

theorem s36a162u0 : After 36 162 0 35 :=
  after_step 162 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a162u0) s36a162u9

theorem row36a162n1 : Block 36 162 1 :=
  after_row 162 35 (by decide) s36a162u0

theorem s36a163u9 : After 36 163 9 26 :=
  after_end 163 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a163u9)

theorem s36a163u0 : After 36 163 0 35 :=
  after_step 163 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a163u0) s36a163u9

theorem row36a163n1 : Block 36 163 1 :=
  after_row 163 35 (by decide) s36a163u0

theorem row36a162n2 : Block 36 162 2 :=
  @merge 36 162 1 1 row36a162n1 row36a163n1

theorem row36a161n3 : Block 36 161 3 :=
  @merge 36 161 1 2 row36a161n1 row36a162n2

theorem row36a158n6 : Block 36 158 6 :=
  @merge 36 158 3 3 row36a158n3 row36a161n3

theorem s36a164u9 : After 36 164 9 26 :=
  after_end 164 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a164u9)

theorem s36a164u0 : After 36 164 0 35 :=
  after_step 164 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a164u0) s36a164u9

theorem row36a164n1 : Block 36 164 1 :=
  after_row 164 35 (by decide) s36a164u0

theorem s36a165u9 : After 36 165 9 26 :=
  after_end 165 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a165u9)

theorem s36a165u0 : After 36 165 0 35 :=
  after_step 165 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a165u0) s36a165u9

theorem row36a165n1 : Block 36 165 1 :=
  after_row 165 35 (by decide) s36a165u0

theorem s36a166u9 : After 36 166 9 26 :=
  after_end 166 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a166u9)

theorem s36a166u0 : After 36 166 0 35 :=
  after_step 166 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a166u0) s36a166u9

theorem row36a166n1 : Block 36 166 1 :=
  after_row 166 35 (by decide) s36a166u0

theorem row36a165n2 : Block 36 165 2 :=
  @merge 36 165 1 1 row36a165n1 row36a166n1

theorem row36a164n3 : Block 36 164 3 :=
  @merge 36 164 1 2 row36a164n1 row36a165n2

theorem s36a167u9 : After 36 167 9 26 :=
  after_end 167 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a167u9)

theorem s36a167u0 : After 36 167 0 35 :=
  after_step 167 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a167u0) s36a167u9

theorem row36a167n1 : Block 36 167 1 :=
  after_row 167 35 (by decide) s36a167u0

theorem s36a168u9 : After 36 168 9 26 :=
  after_end 168 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a168u9)

theorem s36a168u0 : After 36 168 0 35 :=
  after_step 168 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a168u0) s36a168u9

theorem row36a168n1 : Block 36 168 1 :=
  after_row 168 35 (by decide) s36a168u0

theorem s36a169u9 : After 36 169 9 26 :=
  after_end 169 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a169u9)

theorem s36a169u0 : After 36 169 0 35 :=
  after_step 169 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a169u0) s36a169u9

theorem row36a169n1 : Block 36 169 1 :=
  after_row 169 35 (by decide) s36a169u0

theorem row36a168n2 : Block 36 168 2 :=
  @merge 36 168 1 1 row36a168n1 row36a169n1

theorem row36a167n3 : Block 36 167 3 :=
  @merge 36 167 1 2 row36a167n1 row36a168n2

theorem row36a164n6 : Block 36 164 6 :=
  @merge 36 164 3 3 row36a164n3 row36a167n3

theorem row36a158n12 : Block 36 158 12 :=
  @merge 36 158 6 6 row36a158n6 row36a164n6

theorem row36a146n24 : Block 36 146 24 :=
  @merge 36 146 12 12 row36a146n12 row36a158n12

theorem s36a170u9 : After 36 170 9 26 :=
  after_end 170 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a170u9)

theorem s36a170u0 : After 36 170 0 35 :=
  after_step 170 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a170u0) s36a170u9

theorem row36a170n1 : Block 36 170 1 :=
  after_row 170 35 (by decide) s36a170u0

theorem s36a171u9 : After 36 171 9 26 :=
  after_end 171 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a171u9)

theorem s36a171u0 : After 36 171 0 35 :=
  after_step 171 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a171u0) s36a171u9

theorem row36a171n1 : Block 36 171 1 :=
  after_row 171 35 (by decide) s36a171u0

theorem s36a172u9 : After 36 172 9 26 :=
  after_end 172 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a172u9)

theorem s36a172u0 : After 36 172 0 35 :=
  after_step 172 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a172u0) s36a172u9

theorem row36a172n1 : Block 36 172 1 :=
  after_row 172 35 (by decide) s36a172u0

theorem row36a171n2 : Block 36 171 2 :=
  @merge 36 171 1 1 row36a171n1 row36a172n1

theorem row36a170n3 : Block 36 170 3 :=
  @merge 36 170 1 2 row36a170n1 row36a171n2

theorem s36a173u9 : After 36 173 9 26 :=
  after_end 173 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a173u9)

theorem s36a173u0 : After 36 173 0 35 :=
  after_step 173 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a173u0) s36a173u9

theorem row36a173n1 : Block 36 173 1 :=
  after_row 173 35 (by decide) s36a173u0

theorem s36a174u9 : After 36 174 9 26 :=
  after_end 174 9 26 (by decide) (by decide) (Light.liftFew Light.cs36a174u9)

theorem s36a174u0 : After 36 174 0 35 :=
  after_step 174 0 26 8 (by decide) (by decide) (Light.liftEarly Light.cs36a174u0) s36a174u9

theorem row36a174n1 : Block 36 174 1 :=
  after_row 174 35 (by decide) s36a174u0

theorem s36a175u8 : After 36 175 8 27 :=
  after_end 175 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a175u8)

theorem s36a175u0 : After 36 175 0 35 :=
  after_step 175 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a175u0) s36a175u8

theorem row36a175n1 : Block 36 175 1 :=
  after_row 175 35 (by decide) s36a175u0

theorem row36a174n2 : Block 36 174 2 :=
  @merge 36 174 1 1 row36a174n1 row36a175n1

theorem row36a173n3 : Block 36 173 3 :=
  @merge 36 173 1 2 row36a173n1 row36a174n2

theorem row36a170n6 : Block 36 170 6 :=
  @merge 36 170 3 3 row36a170n3 row36a173n3

theorem s36a176u8 : After 36 176 8 27 :=
  after_end 176 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a176u8)

theorem s36a176u0 : After 36 176 0 35 :=
  after_step 176 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a176u0) s36a176u8

theorem row36a176n1 : Block 36 176 1 :=
  after_row 176 35 (by decide) s36a176u0

theorem s36a177u8 : After 36 177 8 27 :=
  after_end 177 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a177u8)

theorem s36a177u0 : After 36 177 0 35 :=
  after_step 177 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a177u0) s36a177u8

theorem row36a177n1 : Block 36 177 1 :=
  after_row 177 35 (by decide) s36a177u0

theorem s36a178u8 : After 36 178 8 27 :=
  after_end 178 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a178u8)

theorem s36a178u0 : After 36 178 0 35 :=
  after_step 178 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a178u0) s36a178u8

theorem row36a178n1 : Block 36 178 1 :=
  after_row 178 35 (by decide) s36a178u0

theorem row36a177n2 : Block 36 177 2 :=
  @merge 36 177 1 1 row36a177n1 row36a178n1

theorem row36a176n3 : Block 36 176 3 :=
  @merge 36 176 1 2 row36a176n1 row36a177n2

theorem s36a179u8 : After 36 179 8 27 :=
  after_end 179 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a179u8)

theorem s36a179u0 : After 36 179 0 35 :=
  after_step 179 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a179u0) s36a179u8

theorem row36a179n1 : Block 36 179 1 :=
  after_row 179 35 (by decide) s36a179u0

theorem s36a180u8 : After 36 180 8 27 :=
  after_end 180 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a180u8)

theorem s36a180u0 : After 36 180 0 35 :=
  after_step 180 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a180u0) s36a180u8

theorem row36a180n1 : Block 36 180 1 :=
  after_row 180 35 (by decide) s36a180u0

theorem s36a181u8 : After 36 181 8 27 :=
  after_end 181 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a181u8)

theorem s36a181u0 : After 36 181 0 35 :=
  after_step 181 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a181u0) s36a181u8

theorem row36a181n1 : Block 36 181 1 :=
  after_row 181 35 (by decide) s36a181u0

theorem row36a180n2 : Block 36 180 2 :=
  @merge 36 180 1 1 row36a180n1 row36a181n1

theorem row36a179n3 : Block 36 179 3 :=
  @merge 36 179 1 2 row36a179n1 row36a180n2

theorem row36a176n6 : Block 36 176 6 :=
  @merge 36 176 3 3 row36a176n3 row36a179n3

theorem row36a170n12 : Block 36 170 12 :=
  @merge 36 170 6 6 row36a170n6 row36a176n6

theorem s36a182u8 : After 36 182 8 27 :=
  after_end 182 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a182u8)

theorem s36a182u0 : After 36 182 0 35 :=
  after_step 182 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a182u0) s36a182u8

theorem row36a182n1 : Block 36 182 1 :=
  after_row 182 35 (by decide) s36a182u0

theorem s36a183u8 : After 36 183 8 27 :=
  after_end 183 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a183u8)

theorem s36a183u0 : After 36 183 0 35 :=
  after_step 183 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a183u0) s36a183u8

theorem row36a183n1 : Block 36 183 1 :=
  after_row 183 35 (by decide) s36a183u0

theorem s36a184u8 : After 36 184 8 27 :=
  after_end 184 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a184u8)

theorem s36a184u0 : After 36 184 0 35 :=
  after_step 184 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a184u0) s36a184u8

theorem row36a184n1 : Block 36 184 1 :=
  after_row 184 35 (by decide) s36a184u0

theorem row36a183n2 : Block 36 183 2 :=
  @merge 36 183 1 1 row36a183n1 row36a184n1

theorem row36a182n3 : Block 36 182 3 :=
  @merge 36 182 1 2 row36a182n1 row36a183n2

theorem s36a185u8 : After 36 185 8 27 :=
  after_end 185 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a185u8)

theorem s36a185u0 : After 36 185 0 35 :=
  after_step 185 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a185u0) s36a185u8

theorem row36a185n1 : Block 36 185 1 :=
  after_row 185 35 (by decide) s36a185u0

theorem s36a186u8 : After 36 186 8 27 :=
  after_end 186 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a186u8)

theorem s36a186u0 : After 36 186 0 35 :=
  after_step 186 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a186u0) s36a186u8

theorem row36a186n1 : Block 36 186 1 :=
  after_row 186 35 (by decide) s36a186u0

theorem s36a187u8 : After 36 187 8 27 :=
  after_end 187 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a187u8)

theorem s36a187u0 : After 36 187 0 35 :=
  after_step 187 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a187u0) s36a187u8

theorem row36a187n1 : Block 36 187 1 :=
  after_row 187 35 (by decide) s36a187u0

theorem row36a186n2 : Block 36 186 2 :=
  @merge 36 186 1 1 row36a186n1 row36a187n1

theorem row36a185n3 : Block 36 185 3 :=
  @merge 36 185 1 2 row36a185n1 row36a186n2

theorem row36a182n6 : Block 36 182 6 :=
  @merge 36 182 3 3 row36a182n3 row36a185n3

theorem s36a188u8 : After 36 188 8 27 :=
  after_end 188 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a188u8)

theorem s36a188u0 : After 36 188 0 35 :=
  after_step 188 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a188u0) s36a188u8

theorem row36a188n1 : Block 36 188 1 :=
  after_row 188 35 (by decide) s36a188u0

theorem s36a189u8 : After 36 189 8 27 :=
  after_end 189 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a189u8)

theorem s36a189u0 : After 36 189 0 35 :=
  after_step 189 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a189u0) s36a189u8

theorem row36a189n1 : Block 36 189 1 :=
  after_row 189 35 (by decide) s36a189u0

theorem s36a190u8 : After 36 190 8 27 :=
  after_end 190 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a190u8)

theorem s36a190u0 : After 36 190 0 35 :=
  after_step 190 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a190u0) s36a190u8

theorem row36a190n1 : Block 36 190 1 :=
  after_row 190 35 (by decide) s36a190u0

theorem row36a189n2 : Block 36 189 2 :=
  @merge 36 189 1 1 row36a189n1 row36a190n1

theorem row36a188n3 : Block 36 188 3 :=
  @merge 36 188 1 2 row36a188n1 row36a189n2

theorem s36a191u8 : After 36 191 8 27 :=
  after_end 191 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a191u8)

theorem s36a191u0 : After 36 191 0 35 :=
  after_step 191 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a191u0) s36a191u8

theorem row36a191n1 : Block 36 191 1 :=
  after_row 191 35 (by decide) s36a191u0

theorem s36a192u8 : After 36 192 8 27 :=
  after_end 192 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a192u8)

theorem s36a192u0 : After 36 192 0 35 :=
  after_step 192 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a192u0) s36a192u8

theorem row36a192n1 : Block 36 192 1 :=
  after_row 192 35 (by decide) s36a192u0

theorem s36a193u8 : After 36 193 8 27 :=
  after_end 193 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a193u8)

theorem s36a193u0 : After 36 193 0 35 :=
  after_step 193 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a193u0) s36a193u8

theorem row36a193n1 : Block 36 193 1 :=
  after_row 193 35 (by decide) s36a193u0

theorem row36a192n2 : Block 36 192 2 :=
  @merge 36 192 1 1 row36a192n1 row36a193n1

theorem row36a191n3 : Block 36 191 3 :=
  @merge 36 191 1 2 row36a191n1 row36a192n2

theorem row36a188n6 : Block 36 188 6 :=
  @merge 36 188 3 3 row36a188n3 row36a191n3

theorem row36a182n12 : Block 36 182 12 :=
  @merge 36 182 6 6 row36a182n6 row36a188n6

theorem row36a170n24 : Block 36 170 24 :=
  @merge 36 170 12 12 row36a170n12 row36a182n12

theorem s36a194u8 : After 36 194 8 27 :=
  after_end 194 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a194u8)

theorem s36a194u0 : After 36 194 0 35 :=
  after_step 194 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a194u0) s36a194u8

theorem row36a194n1 : Block 36 194 1 :=
  after_row 194 35 (by decide) s36a194u0

theorem s36a195u8 : After 36 195 8 27 :=
  after_end 195 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a195u8)

theorem s36a195u0 : After 36 195 0 35 :=
  after_step 195 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a195u0) s36a195u8

theorem row36a195n1 : Block 36 195 1 :=
  after_row 195 35 (by decide) s36a195u0

theorem s36a196u8 : After 36 196 8 27 :=
  after_end 196 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a196u8)

theorem s36a196u0 : After 36 196 0 35 :=
  after_step 196 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a196u0) s36a196u8

theorem row36a196n1 : Block 36 196 1 :=
  after_row 196 35 (by decide) s36a196u0

theorem row36a195n2 : Block 36 195 2 :=
  @merge 36 195 1 1 row36a195n1 row36a196n1

theorem row36a194n3 : Block 36 194 3 :=
  @merge 36 194 1 2 row36a194n1 row36a195n2

theorem s36a197u8 : After 36 197 8 27 :=
  after_end 197 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a197u8)

theorem s36a197u0 : After 36 197 0 35 :=
  after_step 197 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a197u0) s36a197u8

theorem row36a197n1 : Block 36 197 1 :=
  after_row 197 35 (by decide) s36a197u0

theorem s36a198u8 : After 36 198 8 27 :=
  after_end 198 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a198u8)

theorem s36a198u0 : After 36 198 0 35 :=
  after_step 198 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a198u0) s36a198u8

theorem row36a198n1 : Block 36 198 1 :=
  after_row 198 35 (by decide) s36a198u0

theorem s36a199u8 : After 36 199 8 27 :=
  after_end 199 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a199u8)

theorem s36a199u0 : After 36 199 0 35 :=
  after_step 199 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a199u0) s36a199u8

theorem row36a199n1 : Block 36 199 1 :=
  after_row 199 35 (by decide) s36a199u0

theorem row36a198n2 : Block 36 198 2 :=
  @merge 36 198 1 1 row36a198n1 row36a199n1

theorem row36a197n3 : Block 36 197 3 :=
  @merge 36 197 1 2 row36a197n1 row36a198n2

theorem row36a194n6 : Block 36 194 6 :=
  @merge 36 194 3 3 row36a194n3 row36a197n3

theorem s36a200u8 : After 36 200 8 27 :=
  after_end 200 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a200u8)

theorem s36a200u0 : After 36 200 0 35 :=
  after_step 200 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a200u0) s36a200u8

theorem row36a200n1 : Block 36 200 1 :=
  after_row 200 35 (by decide) s36a200u0

theorem s36a201u8 : After 36 201 8 27 :=
  after_end 201 8 27 (by decide) (by decide) (Light.liftFew Light.cs36a201u8)

theorem s36a201u0 : After 36 201 0 35 :=
  after_step 201 0 27 7 (by decide) (by decide) (Light.liftEarly Light.cs36a201u0) s36a201u8

theorem row36a201n1 : Block 36 201 1 :=
  after_row 201 35 (by decide) s36a201u0

theorem s36a202u16 : After 36 202 16 19 :=
  after_end 202 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a202u16)

theorem s36a202u7 : After 36 202 7 28 :=
  after_step 202 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a202u7) s36a202u16

theorem s36a202u0 : After 36 202 0 35 :=
  after_step 202 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a202u0) s36a202u7

theorem row36a202n1 : Block 36 202 1 :=
  after_row 202 35 (by decide) s36a202u0

theorem row36a201n2 : Block 36 201 2 :=
  @merge 36 201 1 1 row36a201n1 row36a202n1

theorem row36a200n3 : Block 36 200 3 :=
  @merge 36 200 1 2 row36a200n1 row36a201n2

theorem s36a203u16 : After 36 203 16 19 :=
  after_end 203 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a203u16)

theorem s36a203u7 : After 36 203 7 28 :=
  after_step 203 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a203u7) s36a203u16

theorem s36a203u0 : After 36 203 0 35 :=
  after_step 203 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a203u0) s36a203u7

theorem row36a203n1 : Block 36 203 1 :=
  after_row 203 35 (by decide) s36a203u0

theorem s36a204u16 : After 36 204 16 19 :=
  after_end 204 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a204u16)

theorem s36a204u7 : After 36 204 7 28 :=
  after_step 204 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a204u7) s36a204u16

theorem s36a204u0 : After 36 204 0 35 :=
  after_step 204 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a204u0) s36a204u7

theorem row36a204n1 : Block 36 204 1 :=
  after_row 204 35 (by decide) s36a204u0

theorem s36a205u16 : After 36 205 16 19 :=
  after_end 205 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a205u16)

theorem s36a205u7 : After 36 205 7 28 :=
  after_step 205 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a205u7) s36a205u16

theorem s36a205u0 : After 36 205 0 35 :=
  after_step 205 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a205u0) s36a205u7

theorem row36a205n1 : Block 36 205 1 :=
  after_row 205 35 (by decide) s36a205u0

theorem row36a204n2 : Block 36 204 2 :=
  @merge 36 204 1 1 row36a204n1 row36a205n1

theorem row36a203n3 : Block 36 203 3 :=
  @merge 36 203 1 2 row36a203n1 row36a204n2

theorem row36a200n6 : Block 36 200 6 :=
  @merge 36 200 3 3 row36a200n3 row36a203n3

theorem row36a194n12 : Block 36 194 12 :=
  @merge 36 194 6 6 row36a194n6 row36a200n6

theorem s36a206u16 : After 36 206 16 19 :=
  after_end 206 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a206u16)

theorem s36a206u7 : After 36 206 7 28 :=
  after_step 206 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a206u7) s36a206u16

theorem s36a206u0 : After 36 206 0 35 :=
  after_step 206 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a206u0) s36a206u7

theorem row36a206n1 : Block 36 206 1 :=
  after_row 206 35 (by decide) s36a206u0

theorem s36a207u16 : After 36 207 16 19 :=
  after_end 207 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a207u16)

theorem s36a207u7 : After 36 207 7 28 :=
  after_step 207 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a207u7) s36a207u16

theorem s36a207u0 : After 36 207 0 35 :=
  after_step 207 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a207u0) s36a207u7

theorem row36a207n1 : Block 36 207 1 :=
  after_row 207 35 (by decide) s36a207u0

theorem s36a208u16 : After 36 208 16 19 :=
  after_end 208 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a208u16)

theorem s36a208u7 : After 36 208 7 28 :=
  after_step 208 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a208u7) s36a208u16

theorem s36a208u0 : After 36 208 0 35 :=
  after_step 208 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a208u0) s36a208u7

theorem row36a208n1 : Block 36 208 1 :=
  after_row 208 35 (by decide) s36a208u0

theorem row36a207n2 : Block 36 207 2 :=
  @merge 36 207 1 1 row36a207n1 row36a208n1

theorem row36a206n3 : Block 36 206 3 :=
  @merge 36 206 1 2 row36a206n1 row36a207n2

theorem s36a209u16 : After 36 209 16 19 :=
  after_end 209 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a209u16)

theorem s36a209u7 : After 36 209 7 28 :=
  after_step 209 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a209u7) s36a209u16

theorem s36a209u0 : After 36 209 0 35 :=
  after_step 209 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a209u0) s36a209u7

theorem row36a209n1 : Block 36 209 1 :=
  after_row 209 35 (by decide) s36a209u0

theorem s36a210u16 : After 36 210 16 19 :=
  after_end 210 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a210u16)

theorem s36a210u7 : After 36 210 7 28 :=
  after_step 210 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a210u7) s36a210u16

theorem s36a210u0 : After 36 210 0 35 :=
  after_step 210 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a210u0) s36a210u7

theorem row36a210n1 : Block 36 210 1 :=
  after_row 210 35 (by decide) s36a210u0

theorem s36a211u16 : After 36 211 16 19 :=
  after_end 211 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a211u16)

theorem s36a211u7 : After 36 211 7 28 :=
  after_step 211 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a211u7) s36a211u16

theorem s36a211u0 : After 36 211 0 35 :=
  after_step 211 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a211u0) s36a211u7

theorem row36a211n1 : Block 36 211 1 :=
  after_row 211 35 (by decide) s36a211u0

theorem row36a210n2 : Block 36 210 2 :=
  @merge 36 210 1 1 row36a210n1 row36a211n1

theorem row36a209n3 : Block 36 209 3 :=
  @merge 36 209 1 2 row36a209n1 row36a210n2

theorem row36a206n6 : Block 36 206 6 :=
  @merge 36 206 3 3 row36a206n3 row36a209n3

theorem s36a212u16 : After 36 212 16 19 :=
  after_end 212 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a212u16)

theorem s36a212u7 : After 36 212 7 28 :=
  after_step 212 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a212u7) s36a212u16

theorem s36a212u0 : After 36 212 0 35 :=
  after_step 212 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a212u0) s36a212u7

theorem row36a212n1 : Block 36 212 1 :=
  after_row 212 35 (by decide) s36a212u0

theorem s36a213u16 : After 36 213 16 19 :=
  after_end 213 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a213u16)

theorem s36a213u7 : After 36 213 7 28 :=
  after_step 213 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a213u7) s36a213u16

theorem s36a213u0 : After 36 213 0 35 :=
  after_step 213 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a213u0) s36a213u7

theorem row36a213n1 : Block 36 213 1 :=
  after_row 213 35 (by decide) s36a213u0

theorem s36a214u16 : After 36 214 16 19 :=
  after_end 214 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a214u16)

theorem s36a214u7 : After 36 214 7 28 :=
  after_step 214 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a214u7) s36a214u16

theorem s36a214u0 : After 36 214 0 35 :=
  after_step 214 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a214u0) s36a214u7

theorem row36a214n1 : Block 36 214 1 :=
  after_row 214 35 (by decide) s36a214u0

theorem row36a213n2 : Block 36 213 2 :=
  @merge 36 213 1 1 row36a213n1 row36a214n1

theorem row36a212n3 : Block 36 212 3 :=
  @merge 36 212 1 2 row36a212n1 row36a213n2

theorem s36a215u16 : After 36 215 16 19 :=
  after_end 215 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a215u16)

theorem s36a215u7 : After 36 215 7 28 :=
  after_step 215 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a215u7) s36a215u16

theorem s36a215u0 : After 36 215 0 35 :=
  after_step 215 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a215u0) s36a215u7

theorem row36a215n1 : Block 36 215 1 :=
  after_row 215 35 (by decide) s36a215u0

theorem s36a216u16 : After 36 216 16 19 :=
  after_end 216 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a216u16)

theorem s36a216u7 : After 36 216 7 28 :=
  after_step 216 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a216u7) s36a216u16

theorem s36a216u0 : After 36 216 0 35 :=
  after_step 216 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a216u0) s36a216u7

theorem row36a216n1 : Block 36 216 1 :=
  after_row 216 35 (by decide) s36a216u0

theorem s36a217u16 : After 36 217 16 19 :=
  after_end 217 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a217u16)

theorem s36a217u7 : After 36 217 7 28 :=
  after_step 217 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a217u7) s36a217u16

theorem s36a217u0 : After 36 217 0 35 :=
  after_step 217 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a217u0) s36a217u7

theorem row36a217n1 : Block 36 217 1 :=
  after_row 217 35 (by decide) s36a217u0

theorem row36a216n2 : Block 36 216 2 :=
  @merge 36 216 1 1 row36a216n1 row36a217n1

theorem row36a215n3 : Block 36 215 3 :=
  @merge 36 215 1 2 row36a215n1 row36a216n2

theorem row36a212n6 : Block 36 212 6 :=
  @merge 36 212 3 3 row36a212n3 row36a215n3

theorem row36a206n12 : Block 36 206 12 :=
  @merge 36 206 6 6 row36a206n6 row36a212n6

theorem row36a194n24 : Block 36 194 24 :=
  @merge 36 194 12 12 row36a194n12 row36a206n12

theorem s36a218u16 : After 36 218 16 19 :=
  after_end 218 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a218u16)

theorem s36a218u7 : After 36 218 7 28 :=
  after_step 218 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a218u7) s36a218u16

theorem s36a218u0 : After 36 218 0 35 :=
  after_step 218 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a218u0) s36a218u7

theorem row36a218n1 : Block 36 218 1 :=
  after_row 218 35 (by decide) s36a218u0

theorem s36a219u16 : After 36 219 16 19 :=
  after_end 219 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a219u16)

theorem s36a219u7 : After 36 219 7 28 :=
  after_step 219 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a219u7) s36a219u16

theorem s36a219u0 : After 36 219 0 35 :=
  after_step 219 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a219u0) s36a219u7

theorem row36a219n1 : Block 36 219 1 :=
  after_row 219 35 (by decide) s36a219u0

theorem s36a220u16 : After 36 220 16 19 :=
  after_end 220 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a220u16)

theorem s36a220u7 : After 36 220 7 28 :=
  after_step 220 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a220u7) s36a220u16

theorem s36a220u0 : After 36 220 0 35 :=
  after_step 220 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a220u0) s36a220u7

theorem row36a220n1 : Block 36 220 1 :=
  after_row 220 35 (by decide) s36a220u0

theorem row36a219n2 : Block 36 219 2 :=
  @merge 36 219 1 1 row36a219n1 row36a220n1

theorem row36a218n3 : Block 36 218 3 :=
  @merge 36 218 1 2 row36a218n1 row36a219n2

theorem s36a221u16 : After 36 221 16 19 :=
  after_end 221 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a221u16)

theorem s36a221u7 : After 36 221 7 28 :=
  after_step 221 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a221u7) s36a221u16

theorem s36a221u0 : After 36 221 0 35 :=
  after_step 221 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a221u0) s36a221u7

theorem row36a221n1 : Block 36 221 1 :=
  after_row 221 35 (by decide) s36a221u0

theorem s36a222u16 : After 36 222 16 19 :=
  after_end 222 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a222u16)

theorem s36a222u7 : After 36 222 7 28 :=
  after_step 222 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a222u7) s36a222u16

theorem s36a222u0 : After 36 222 0 35 :=
  after_step 222 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a222u0) s36a222u7

theorem row36a222n1 : Block 36 222 1 :=
  after_row 222 35 (by decide) s36a222u0

theorem s36a223u16 : After 36 223 16 19 :=
  after_end 223 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a223u16)

theorem s36a223u7 : After 36 223 7 28 :=
  after_step 223 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a223u7) s36a223u16

theorem s36a223u0 : After 36 223 0 35 :=
  after_step 223 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a223u0) s36a223u7

theorem row36a223n1 : Block 36 223 1 :=
  after_row 223 35 (by decide) s36a223u0

theorem row36a222n2 : Block 36 222 2 :=
  @merge 36 222 1 1 row36a222n1 row36a223n1

theorem row36a221n3 : Block 36 221 3 :=
  @merge 36 221 1 2 row36a221n1 row36a222n2

theorem row36a218n6 : Block 36 218 6 :=
  @merge 36 218 3 3 row36a218n3 row36a221n3

theorem s36a224u16 : After 36 224 16 19 :=
  after_end 224 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a224u16)

theorem s36a224u7 : After 36 224 7 28 :=
  after_step 224 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a224u7) s36a224u16

theorem s36a224u0 : After 36 224 0 35 :=
  after_step 224 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a224u0) s36a224u7

theorem row36a224n1 : Block 36 224 1 :=
  after_row 224 35 (by decide) s36a224u0

theorem s36a225u16 : After 36 225 16 19 :=
  after_end 225 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a225u16)

theorem s36a225u7 : After 36 225 7 28 :=
  after_step 225 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a225u7) s36a225u16

theorem s36a225u0 : After 36 225 0 35 :=
  after_step 225 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a225u0) s36a225u7

theorem row36a225n1 : Block 36 225 1 :=
  after_row 225 35 (by decide) s36a225u0

theorem s36a226u16 : After 36 226 16 19 :=
  after_end 226 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a226u16)

theorem s36a226u7 : After 36 226 7 28 :=
  after_step 226 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a226u7) s36a226u16

theorem s36a226u0 : After 36 226 0 35 :=
  after_step 226 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a226u0) s36a226u7

theorem row36a226n1 : Block 36 226 1 :=
  after_row 226 35 (by decide) s36a226u0

theorem row36a225n2 : Block 36 225 2 :=
  @merge 36 225 1 1 row36a225n1 row36a226n1

theorem row36a224n3 : Block 36 224 3 :=
  @merge 36 224 1 2 row36a224n1 row36a225n2

theorem s36a227u16 : After 36 227 16 19 :=
  after_end 227 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a227u16)

theorem s36a227u7 : After 36 227 7 28 :=
  after_step 227 7 19 8 (by decide) (by decide) (Light.liftEarly Light.cs36a227u7) s36a227u16

theorem s36a227u0 : After 36 227 0 35 :=
  after_step 227 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a227u0) s36a227u7

theorem row36a227n1 : Block 36 227 1 :=
  after_row 227 35 (by decide) s36a227u0

theorem s36a228u15 : After 36 228 15 20 :=
  after_end 228 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a228u15)

theorem s36a228u7 : After 36 228 7 28 :=
  after_step 228 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a228u7) s36a228u15

theorem s36a228u0 : After 36 228 0 35 :=
  after_step 228 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a228u0) s36a228u7

theorem row36a228n1 : Block 36 228 1 :=
  after_row 228 35 (by decide) s36a228u0

theorem s36a229u15 : After 36 229 15 20 :=
  after_end 229 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a229u15)

theorem s36a229u7 : After 36 229 7 28 :=
  after_step 229 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a229u7) s36a229u15

theorem s36a229u0 : After 36 229 0 35 :=
  after_step 229 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a229u0) s36a229u7

theorem row36a229n1 : Block 36 229 1 :=
  after_row 229 35 (by decide) s36a229u0

theorem row36a228n2 : Block 36 228 2 :=
  @merge 36 228 1 1 row36a228n1 row36a229n1

theorem row36a227n3 : Block 36 227 3 :=
  @merge 36 227 1 2 row36a227n1 row36a228n2

theorem row36a224n6 : Block 36 224 6 :=
  @merge 36 224 3 3 row36a224n3 row36a227n3

theorem row36a218n12 : Block 36 218 12 :=
  @merge 36 218 6 6 row36a218n6 row36a224n6

theorem s36a230u15 : After 36 230 15 20 :=
  after_end 230 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a230u15)

theorem s36a230u7 : After 36 230 7 28 :=
  after_step 230 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a230u7) s36a230u15

theorem s36a230u0 : After 36 230 0 35 :=
  after_step 230 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a230u0) s36a230u7

theorem row36a230n1 : Block 36 230 1 :=
  after_row 230 35 (by decide) s36a230u0

theorem s36a231u15 : After 36 231 15 20 :=
  after_end 231 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a231u15)

theorem s36a231u7 : After 36 231 7 28 :=
  after_step 231 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a231u7) s36a231u15

theorem s36a231u0 : After 36 231 0 35 :=
  after_step 231 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a231u0) s36a231u7

theorem row36a231n1 : Block 36 231 1 :=
  after_row 231 35 (by decide) s36a231u0

theorem s36a232u15 : After 36 232 15 20 :=
  after_end 232 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a232u15)

theorem s36a232u7 : After 36 232 7 28 :=
  after_step 232 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a232u7) s36a232u15

theorem s36a232u0 : After 36 232 0 35 :=
  after_step 232 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a232u0) s36a232u7

theorem row36a232n1 : Block 36 232 1 :=
  after_row 232 35 (by decide) s36a232u0

theorem row36a231n2 : Block 36 231 2 :=
  @merge 36 231 1 1 row36a231n1 row36a232n1

theorem row36a230n3 : Block 36 230 3 :=
  @merge 36 230 1 2 row36a230n1 row36a231n2

theorem s36a233u15 : After 36 233 15 20 :=
  after_end 233 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a233u15)

theorem s36a233u7 : After 36 233 7 28 :=
  after_step 233 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a233u7) s36a233u15

theorem s36a233u0 : After 36 233 0 35 :=
  after_step 233 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a233u0) s36a233u7

theorem row36a233n1 : Block 36 233 1 :=
  after_row 233 35 (by decide) s36a233u0

theorem s36a234u15 : After 36 234 15 20 :=
  after_end 234 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a234u15)

theorem s36a234u7 : After 36 234 7 28 :=
  after_step 234 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a234u7) s36a234u15

theorem s36a234u0 : After 36 234 0 35 :=
  after_step 234 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a234u0) s36a234u7

theorem row36a234n1 : Block 36 234 1 :=
  after_row 234 35 (by decide) s36a234u0

theorem s36a235u15 : After 36 235 15 20 :=
  after_end 235 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a235u15)

theorem s36a235u7 : After 36 235 7 28 :=
  after_step 235 7 20 7 (by decide) (by decide) (Light.liftEarly Light.cs36a235u7) s36a235u15

theorem s36a235u0 : After 36 235 0 35 :=
  after_step 235 0 28 6 (by decide) (by decide) (Light.liftEarly Light.cs36a235u0) s36a235u7

theorem row36a235n1 : Block 36 235 1 :=
  after_row 235 35 (by decide) s36a235u0

theorem row36a234n2 : Block 36 234 2 :=
  @merge 36 234 1 1 row36a234n1 row36a235n1

theorem row36a233n3 : Block 36 233 3 :=
  @merge 36 233 1 2 row36a233n1 row36a234n2

theorem row36a230n6 : Block 36 230 6 :=
  @merge 36 230 3 3 row36a230n3 row36a233n3

theorem s36a236u14 : After 36 236 14 21 :=
  after_end 236 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a236u14)

theorem s36a236u6 : After 36 236 6 29 :=
  after_step 236 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a236u6) s36a236u14

theorem s36a236u0 : After 36 236 0 35 :=
  after_step 236 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a236u0) s36a236u6

theorem row36a236n1 : Block 36 236 1 :=
  after_row 236 35 (by decide) s36a236u0

theorem s36a237u14 : After 36 237 14 21 :=
  after_end 237 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a237u14)

theorem s36a237u6 : After 36 237 6 29 :=
  after_step 237 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a237u6) s36a237u14

theorem s36a237u0 : After 36 237 0 35 :=
  after_step 237 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a237u0) s36a237u6

theorem row36a237n1 : Block 36 237 1 :=
  after_row 237 35 (by decide) s36a237u0

theorem s36a238u14 : After 36 238 14 21 :=
  after_end 238 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a238u14)

theorem s36a238u6 : After 36 238 6 29 :=
  after_step 238 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a238u6) s36a238u14

theorem s36a238u0 : After 36 238 0 35 :=
  after_step 238 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a238u0) s36a238u6

theorem row36a238n1 : Block 36 238 1 :=
  after_row 238 35 (by decide) s36a238u0

theorem row36a237n2 : Block 36 237 2 :=
  @merge 36 237 1 1 row36a237n1 row36a238n1

theorem row36a236n3 : Block 36 236 3 :=
  @merge 36 236 1 2 row36a236n1 row36a237n2

theorem s36a239u14 : After 36 239 14 21 :=
  after_end 239 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a239u14)

theorem s36a239u6 : After 36 239 6 29 :=
  after_step 239 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a239u6) s36a239u14

theorem s36a239u0 : After 36 239 0 35 :=
  after_step 239 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a239u0) s36a239u6

theorem row36a239n1 : Block 36 239 1 :=
  after_row 239 35 (by decide) s36a239u0

theorem s36a240u14 : After 36 240 14 21 :=
  after_end 240 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a240u14)

theorem s36a240u6 : After 36 240 6 29 :=
  after_step 240 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a240u6) s36a240u14

theorem s36a240u0 : After 36 240 0 35 :=
  after_step 240 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a240u0) s36a240u6

theorem row36a240n1 : Block 36 240 1 :=
  after_row 240 35 (by decide) s36a240u0

theorem s36a241u14 : After 36 241 14 21 :=
  after_end 241 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a241u14)

theorem s36a241u6 : After 36 241 6 29 :=
  after_step 241 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a241u6) s36a241u14

theorem s36a241u0 : After 36 241 0 35 :=
  after_step 241 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a241u0) s36a241u6

theorem row36a241n1 : Block 36 241 1 :=
  after_row 241 35 (by decide) s36a241u0

theorem row36a240n2 : Block 36 240 2 :=
  @merge 36 240 1 1 row36a240n1 row36a241n1

theorem row36a239n3 : Block 36 239 3 :=
  @merge 36 239 1 2 row36a239n1 row36a240n2

theorem row36a236n6 : Block 36 236 6 :=
  @merge 36 236 3 3 row36a236n3 row36a239n3

theorem row36a230n12 : Block 36 230 12 :=
  @merge 36 230 6 6 row36a230n6 row36a236n6

theorem row36a218n24 : Block 36 218 24 :=
  @merge 36 218 12 12 row36a218n12 row36a230n12

theorem s36a242u14 : After 36 242 14 21 :=
  after_end 242 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a242u14)

theorem s36a242u6 : After 36 242 6 29 :=
  after_step 242 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a242u6) s36a242u14

theorem s36a242u0 : After 36 242 0 35 :=
  after_step 242 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a242u0) s36a242u6

theorem row36a242n1 : Block 36 242 1 :=
  after_row 242 35 (by decide) s36a242u0

theorem s36a243u14 : After 36 243 14 21 :=
  after_end 243 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a243u14)

theorem s36a243u6 : After 36 243 6 29 :=
  after_step 243 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a243u6) s36a243u14

theorem s36a243u0 : After 36 243 0 35 :=
  after_step 243 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a243u0) s36a243u6

theorem row36a243n1 : Block 36 243 1 :=
  after_row 243 35 (by decide) s36a243u0

theorem s36a244u14 : After 36 244 14 21 :=
  after_end 244 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a244u14)

theorem s36a244u6 : After 36 244 6 29 :=
  after_step 244 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a244u6) s36a244u14

theorem s36a244u0 : After 36 244 0 35 :=
  after_step 244 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a244u0) s36a244u6

theorem row36a244n1 : Block 36 244 1 :=
  after_row 244 35 (by decide) s36a244u0

theorem row36a243n2 : Block 36 243 2 :=
  @merge 36 243 1 1 row36a243n1 row36a244n1

theorem row36a242n3 : Block 36 242 3 :=
  @merge 36 242 1 2 row36a242n1 row36a243n2

theorem s36a245u14 : After 36 245 14 21 :=
  after_end 245 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a245u14)

theorem s36a245u6 : After 36 245 6 29 :=
  after_step 245 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a245u6) s36a245u14

theorem s36a245u0 : After 36 245 0 35 :=
  after_step 245 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a245u0) s36a245u6

theorem row36a245n1 : Block 36 245 1 :=
  after_row 245 35 (by decide) s36a245u0

theorem s36a246u14 : After 36 246 14 21 :=
  after_end 246 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a246u14)

theorem s36a246u6 : After 36 246 6 29 :=
  after_step 246 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a246u6) s36a246u14

theorem s36a246u0 : After 36 246 0 35 :=
  after_step 246 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a246u0) s36a246u6

theorem row36a246n1 : Block 36 246 1 :=
  after_row 246 35 (by decide) s36a246u0

theorem s36a247u14 : After 36 247 14 21 :=
  after_end 247 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a247u14)

theorem s36a247u6 : After 36 247 6 29 :=
  after_step 247 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a247u6) s36a247u14

theorem s36a247u0 : After 36 247 0 35 :=
  after_step 247 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a247u0) s36a247u6

theorem row36a247n1 : Block 36 247 1 :=
  after_row 247 35 (by decide) s36a247u0

theorem row36a246n2 : Block 36 246 2 :=
  @merge 36 246 1 1 row36a246n1 row36a247n1

theorem row36a245n3 : Block 36 245 3 :=
  @merge 36 245 1 2 row36a245n1 row36a246n2

theorem row36a242n6 : Block 36 242 6 :=
  @merge 36 242 3 3 row36a242n3 row36a245n3

theorem s36a248u14 : After 36 248 14 21 :=
  after_end 248 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a248u14)

theorem s36a248u6 : After 36 248 6 29 :=
  after_step 248 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a248u6) s36a248u14

theorem s36a248u0 : After 36 248 0 35 :=
  after_step 248 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a248u0) s36a248u6

theorem row36a248n1 : Block 36 248 1 :=
  after_row 248 35 (by decide) s36a248u0

theorem s36a249u14 : After 36 249 14 21 :=
  after_end 249 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a249u14)

theorem s36a249u6 : After 36 249 6 29 :=
  after_step 249 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a249u6) s36a249u14

theorem s36a249u0 : After 36 249 0 35 :=
  after_step 249 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a249u0) s36a249u6

theorem row36a249n1 : Block 36 249 1 :=
  after_row 249 35 (by decide) s36a249u0

theorem s36a250u14 : After 36 250 14 21 :=
  after_end 250 14 21 (by decide) (by decide) (Light.liftFew Light.cs36a250u14)

theorem s36a250u6 : After 36 250 6 29 :=
  after_step 250 6 21 7 (by decide) (by decide) (Light.liftEarly Light.cs36a250u6) s36a250u14

theorem s36a250u0 : After 36 250 0 35 :=
  after_step 250 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a250u0) s36a250u6

theorem row36a250n1 : Block 36 250 1 :=
  after_row 250 35 (by decide) s36a250u0

theorem row36a249n2 : Block 36 249 2 :=
  @merge 36 249 1 1 row36a249n1 row36a250n1

theorem row36a248n3 : Block 36 248 3 :=
  @merge 36 248 1 2 row36a248n1 row36a249n2

theorem s36a251u13 : After 36 251 13 22 :=
  after_end 251 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a251u13)

theorem s36a251u6 : After 36 251 6 29 :=
  after_step 251 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a251u6) s36a251u13

theorem s36a251u0 : After 36 251 0 35 :=
  after_step 251 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a251u0) s36a251u6

theorem row36a251n1 : Block 36 251 1 :=
  after_row 251 35 (by decide) s36a251u0

theorem s36a252u13 : After 36 252 13 22 :=
  after_end 252 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a252u13)

theorem s36a252u6 : After 36 252 6 29 :=
  after_step 252 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a252u6) s36a252u13

theorem s36a252u0 : After 36 252 0 35 :=
  after_step 252 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a252u0) s36a252u6

theorem row36a252n1 : Block 36 252 1 :=
  after_row 252 35 (by decide) s36a252u0

theorem s36a253u13 : After 36 253 13 22 :=
  after_end 253 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a253u13)

theorem s36a253u6 : After 36 253 6 29 :=
  after_step 253 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a253u6) s36a253u13

theorem s36a253u0 : After 36 253 0 35 :=
  after_step 253 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a253u0) s36a253u6

theorem row36a253n1 : Block 36 253 1 :=
  after_row 253 35 (by decide) s36a253u0

theorem row36a252n2 : Block 36 252 2 :=
  @merge 36 252 1 1 row36a252n1 row36a253n1

theorem row36a251n3 : Block 36 251 3 :=
  @merge 36 251 1 2 row36a251n1 row36a252n2

theorem row36a248n6 : Block 36 248 6 :=
  @merge 36 248 3 3 row36a248n3 row36a251n3

theorem row36a242n12 : Block 36 242 12 :=
  @merge 36 242 6 6 row36a242n6 row36a248n6

theorem s36a254u13 : After 36 254 13 22 :=
  after_end 254 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a254u13)

theorem s36a254u6 : After 36 254 6 29 :=
  after_step 254 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a254u6) s36a254u13

theorem s36a254u0 : After 36 254 0 35 :=
  after_step 254 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a254u0) s36a254u6

theorem row36a254n1 : Block 36 254 1 :=
  after_row 254 35 (by decide) s36a254u0

theorem s36a255u13 : After 36 255 13 22 :=
  after_end 255 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a255u13)

theorem s36a255u6 : After 36 255 6 29 :=
  after_step 255 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a255u6) s36a255u13

theorem s36a255u0 : After 36 255 0 35 :=
  after_step 255 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a255u0) s36a255u6

theorem row36a255n1 : Block 36 255 1 :=
  after_row 255 35 (by decide) s36a255u0

theorem s36a256u13 : After 36 256 13 22 :=
  after_end 256 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a256u13)

theorem s36a256u6 : After 36 256 6 29 :=
  after_step 256 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a256u6) s36a256u13

theorem s36a256u0 : After 36 256 0 35 :=
  after_step 256 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a256u0) s36a256u6

theorem row36a256n1 : Block 36 256 1 :=
  after_row 256 35 (by decide) s36a256u0

theorem row36a255n2 : Block 36 255 2 :=
  @merge 36 255 1 1 row36a255n1 row36a256n1

theorem row36a254n3 : Block 36 254 3 :=
  @merge 36 254 1 2 row36a254n1 row36a255n2

theorem s36a257u13 : After 36 257 13 22 :=
  after_end 257 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a257u13)

theorem s36a257u6 : After 36 257 6 29 :=
  after_step 257 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a257u6) s36a257u13

theorem s36a257u0 : After 36 257 0 35 :=
  after_step 257 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a257u0) s36a257u6

theorem row36a257n1 : Block 36 257 1 :=
  after_row 257 35 (by decide) s36a257u0

theorem s36a258u13 : After 36 258 13 22 :=
  after_end 258 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a258u13)

theorem s36a258u6 : After 36 258 6 29 :=
  after_step 258 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a258u6) s36a258u13

theorem s36a258u0 : After 36 258 0 35 :=
  after_step 258 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a258u0) s36a258u6

theorem row36a258n1 : Block 36 258 1 :=
  after_row 258 35 (by decide) s36a258u0

theorem s36a259u13 : After 36 259 13 22 :=
  after_end 259 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a259u13)

theorem s36a259u6 : After 36 259 6 29 :=
  after_step 259 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a259u6) s36a259u13

theorem s36a259u0 : After 36 259 0 35 :=
  after_step 259 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a259u0) s36a259u6

theorem row36a259n1 : Block 36 259 1 :=
  after_row 259 35 (by decide) s36a259u0

theorem row36a258n2 : Block 36 258 2 :=
  @merge 36 258 1 1 row36a258n1 row36a259n1

theorem row36a257n3 : Block 36 257 3 :=
  @merge 36 257 1 2 row36a257n1 row36a258n2

theorem row36a254n6 : Block 36 254 6 :=
  @merge 36 254 3 3 row36a254n3 row36a257n3

theorem s36a260u13 : After 36 260 13 22 :=
  after_end 260 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a260u13)

theorem s36a260u6 : After 36 260 6 29 :=
  after_step 260 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a260u6) s36a260u13

theorem s36a260u0 : After 36 260 0 35 :=
  after_step 260 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a260u0) s36a260u6

theorem row36a260n1 : Block 36 260 1 :=
  after_row 260 35 (by decide) s36a260u0

theorem s36a261u13 : After 36 261 13 22 :=
  after_end 261 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a261u13)

theorem s36a261u6 : After 36 261 6 29 :=
  after_step 261 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a261u6) s36a261u13

theorem s36a261u0 : After 36 261 0 35 :=
  after_step 261 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a261u0) s36a261u6

theorem row36a261n1 : Block 36 261 1 :=
  after_row 261 35 (by decide) s36a261u0

theorem s36a262u13 : After 36 262 13 22 :=
  after_end 262 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a262u13)

theorem s36a262u6 : After 36 262 6 29 :=
  after_step 262 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a262u6) s36a262u13

theorem s36a262u0 : After 36 262 0 35 :=
  after_step 262 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a262u0) s36a262u6

theorem row36a262n1 : Block 36 262 1 :=
  after_row 262 35 (by decide) s36a262u0

theorem row36a261n2 : Block 36 261 2 :=
  @merge 36 261 1 1 row36a261n1 row36a262n1

theorem row36a260n3 : Block 36 260 3 :=
  @merge 36 260 1 2 row36a260n1 row36a261n2

theorem s36a263u13 : After 36 263 13 22 :=
  after_end 263 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a263u13)

theorem s36a263u6 : After 36 263 6 29 :=
  after_step 263 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a263u6) s36a263u13

theorem s36a263u0 : After 36 263 0 35 :=
  after_step 263 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a263u0) s36a263u6

theorem row36a263n1 : Block 36 263 1 :=
  after_row 263 35 (by decide) s36a263u0

theorem s36a264u13 : After 36 264 13 22 :=
  after_end 264 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a264u13)

theorem s36a264u6 : After 36 264 6 29 :=
  after_step 264 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a264u6) s36a264u13

theorem s36a264u0 : After 36 264 0 35 :=
  after_step 264 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a264u0) s36a264u6

theorem row36a264n1 : Block 36 264 1 :=
  after_row 264 35 (by decide) s36a264u0

theorem s36a265u13 : After 36 265 13 22 :=
  after_end 265 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a265u13)

theorem s36a265u6 : After 36 265 6 29 :=
  after_step 265 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a265u6) s36a265u13

theorem s36a265u0 : After 36 265 0 35 :=
  after_step 265 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a265u0) s36a265u6

theorem row36a265n1 : Block 36 265 1 :=
  after_row 265 35 (by decide) s36a265u0

theorem row36a264n2 : Block 36 264 2 :=
  @merge 36 264 1 1 row36a264n1 row36a265n1

theorem row36a263n3 : Block 36 263 3 :=
  @merge 36 263 1 2 row36a263n1 row36a264n2

theorem row36a260n6 : Block 36 260 6 :=
  @merge 36 260 3 3 row36a260n3 row36a263n3

theorem row36a254n12 : Block 36 254 12 :=
  @merge 36 254 6 6 row36a254n6 row36a260n6

theorem row36a242n24 : Block 36 242 24 :=
  @merge 36 242 12 12 row36a242n12 row36a254n12

theorem s36a266u13 : After 36 266 13 22 :=
  after_end 266 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a266u13)

theorem s36a266u6 : After 36 266 6 29 :=
  after_step 266 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a266u6) s36a266u13

theorem s36a266u0 : After 36 266 0 35 :=
  after_step 266 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a266u0) s36a266u6

theorem row36a266n1 : Block 36 266 1 :=
  after_row 266 35 (by decide) s36a266u0

theorem s36a267u13 : After 36 267 13 22 :=
  after_end 267 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a267u13)

theorem s36a267u6 : After 36 267 6 29 :=
  after_step 267 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a267u6) s36a267u13

theorem s36a267u0 : After 36 267 0 35 :=
  after_step 267 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a267u0) s36a267u6

theorem row36a267n1 : Block 36 267 1 :=
  after_row 267 35 (by decide) s36a267u0

theorem s36a268u13 : After 36 268 13 22 :=
  after_end 268 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a268u13)

theorem s36a268u6 : After 36 268 6 29 :=
  after_step 268 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a268u6) s36a268u13

theorem s36a268u0 : After 36 268 0 35 :=
  after_step 268 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a268u0) s36a268u6

theorem row36a268n1 : Block 36 268 1 :=
  after_row 268 35 (by decide) s36a268u0

theorem row36a267n2 : Block 36 267 2 :=
  @merge 36 267 1 1 row36a267n1 row36a268n1

theorem row36a266n3 : Block 36 266 3 :=
  @merge 36 266 1 2 row36a266n1 row36a267n2

theorem s36a269u13 : After 36 269 13 22 :=
  after_end 269 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a269u13)

theorem s36a269u6 : After 36 269 6 29 :=
  after_step 269 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a269u6) s36a269u13

theorem s36a269u0 : After 36 269 0 35 :=
  after_step 269 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a269u0) s36a269u6

theorem row36a269n1 : Block 36 269 1 :=
  after_row 269 35 (by decide) s36a269u0

theorem s36a270u13 : After 36 270 13 22 :=
  after_end 270 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a270u13)

theorem s36a270u6 : After 36 270 6 29 :=
  after_step 270 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a270u6) s36a270u13

theorem s36a270u0 : After 36 270 0 35 :=
  after_step 270 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a270u0) s36a270u6

theorem row36a270n1 : Block 36 270 1 :=
  after_row 270 35 (by decide) s36a270u0

theorem s36a271u13 : After 36 271 13 22 :=
  after_end 271 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a271u13)

theorem s36a271u6 : After 36 271 6 29 :=
  after_step 271 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a271u6) s36a271u13

theorem s36a271u0 : After 36 271 0 35 :=
  after_step 271 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a271u0) s36a271u6

theorem row36a271n1 : Block 36 271 1 :=
  after_row 271 35 (by decide) s36a271u0

theorem row36a270n2 : Block 36 270 2 :=
  @merge 36 270 1 1 row36a270n1 row36a271n1

theorem row36a269n3 : Block 36 269 3 :=
  @merge 36 269 1 2 row36a269n1 row36a270n2

theorem row36a266n6 : Block 36 266 6 :=
  @merge 36 266 3 3 row36a266n3 row36a269n3

theorem s36a272u13 : After 36 272 13 22 :=
  after_end 272 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a272u13)

theorem s36a272u6 : After 36 272 6 29 :=
  after_step 272 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a272u6) s36a272u13

theorem s36a272u0 : After 36 272 0 35 :=
  after_step 272 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a272u0) s36a272u6

theorem row36a272n1 : Block 36 272 1 :=
  after_row 272 35 (by decide) s36a272u0

theorem s36a273u13 : After 36 273 13 22 :=
  after_end 273 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a273u13)

theorem s36a273u6 : After 36 273 6 29 :=
  after_step 273 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a273u6) s36a273u13

theorem s36a273u0 : After 36 273 0 35 :=
  after_step 273 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a273u0) s36a273u6

theorem row36a273n1 : Block 36 273 1 :=
  after_row 273 35 (by decide) s36a273u0

theorem s36a274u13 : After 36 274 13 22 :=
  after_end 274 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a274u13)

theorem s36a274u6 : After 36 274 6 29 :=
  after_step 274 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a274u6) s36a274u13

theorem s36a274u0 : After 36 274 0 35 :=
  after_step 274 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a274u0) s36a274u6

theorem row36a274n1 : Block 36 274 1 :=
  after_row 274 35 (by decide) s36a274u0

theorem row36a273n2 : Block 36 273 2 :=
  @merge 36 273 1 1 row36a273n1 row36a274n1

theorem row36a272n3 : Block 36 272 3 :=
  @merge 36 272 1 2 row36a272n1 row36a273n2

theorem s36a275u13 : After 36 275 13 22 :=
  after_end 275 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a275u13)

theorem s36a275u6 : After 36 275 6 29 :=
  after_step 275 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a275u6) s36a275u13

theorem s36a275u0 : After 36 275 0 35 :=
  after_step 275 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a275u0) s36a275u6

theorem row36a275n1 : Block 36 275 1 :=
  after_row 275 35 (by decide) s36a275u0

theorem s36a276u13 : After 36 276 13 22 :=
  after_end 276 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a276u13)

theorem s36a276u6 : After 36 276 6 29 :=
  after_step 276 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a276u6) s36a276u13

theorem s36a276u0 : After 36 276 0 35 :=
  after_step 276 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a276u0) s36a276u6

theorem row36a276n1 : Block 36 276 1 :=
  after_row 276 35 (by decide) s36a276u0

theorem s36a277u13 : After 36 277 13 22 :=
  after_end 277 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a277u13)

theorem s36a277u6 : After 36 277 6 29 :=
  after_step 277 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a277u6) s36a277u13

theorem s36a277u0 : After 36 277 0 35 :=
  after_step 277 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a277u0) s36a277u6

theorem row36a277n1 : Block 36 277 1 :=
  after_row 277 35 (by decide) s36a277u0

theorem row36a276n2 : Block 36 276 2 :=
  @merge 36 276 1 1 row36a276n1 row36a277n1

theorem row36a275n3 : Block 36 275 3 :=
  @merge 36 275 1 2 row36a275n1 row36a276n2

theorem row36a272n6 : Block 36 272 6 :=
  @merge 36 272 3 3 row36a272n3 row36a275n3

theorem row36a266n12 : Block 36 266 12 :=
  @merge 36 266 6 6 row36a266n6 row36a272n6

theorem s36a278u13 : After 36 278 13 22 :=
  after_end 278 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a278u13)

theorem s36a278u6 : After 36 278 6 29 :=
  after_step 278 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a278u6) s36a278u13

theorem s36a278u0 : After 36 278 0 35 :=
  after_step 278 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a278u0) s36a278u6

theorem row36a278n1 : Block 36 278 1 :=
  after_row 278 35 (by decide) s36a278u0

theorem s36a279u13 : After 36 279 13 22 :=
  after_end 279 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a279u13)

theorem s36a279u6 : After 36 279 6 29 :=
  after_step 279 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a279u6) s36a279u13

theorem s36a279u0 : After 36 279 0 35 :=
  after_step 279 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a279u0) s36a279u6

theorem row36a279n1 : Block 36 279 1 :=
  after_row 279 35 (by decide) s36a279u0

theorem s36a280u13 : After 36 280 13 22 :=
  after_end 280 13 22 (by decide) (by decide) (Light.liftFew Light.cs36a280u13)

theorem s36a280u6 : After 36 280 6 29 :=
  after_step 280 6 22 6 (by decide) (by decide) (Light.liftEarly Light.cs36a280u6) s36a280u13

theorem s36a280u0 : After 36 280 0 35 :=
  after_step 280 0 29 5 (by decide) (by decide) (Light.liftEarly Light.cs36a280u0) s36a280u6

theorem row36a280n1 : Block 36 280 1 :=
  after_row 280 35 (by decide) s36a280u0

theorem row36a279n2 : Block 36 279 2 :=
  @merge 36 279 1 1 row36a279n1 row36a280n1

theorem row36a278n3 : Block 36 278 3 :=
  @merge 36 278 1 2 row36a278n1 row36a279n2

theorem s36a281u19 : After 36 281 19 16 :=
  after_end 281 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a281u19)

theorem s36a281u11 : After 36 281 11 24 :=
  after_step 281 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a281u11) s36a281u19

theorem s36a281u5 : After 36 281 5 30 :=
  after_step 281 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a281u5) s36a281u11

theorem s36a281u0 : After 36 281 0 35 :=
  after_step 281 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a281u0) s36a281u5

theorem row36a281n1 : Block 36 281 1 :=
  after_row 281 35 (by decide) s36a281u0

theorem s36a282u19 : After 36 282 19 16 :=
  after_end 282 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a282u19)

theorem s36a282u11 : After 36 282 11 24 :=
  after_step 282 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a282u11) s36a282u19

theorem s36a282u5 : After 36 282 5 30 :=
  after_step 282 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a282u5) s36a282u11

theorem s36a282u0 : After 36 282 0 35 :=
  after_step 282 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a282u0) s36a282u5

theorem row36a282n1 : Block 36 282 1 :=
  after_row 282 35 (by decide) s36a282u0

theorem s36a283u19 : After 36 283 19 16 :=
  after_end 283 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a283u19)

theorem s36a283u11 : After 36 283 11 24 :=
  after_step 283 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a283u11) s36a283u19

theorem s36a283u5 : After 36 283 5 30 :=
  after_step 283 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a283u5) s36a283u11

theorem s36a283u0 : After 36 283 0 35 :=
  after_step 283 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a283u0) s36a283u5

theorem row36a283n1 : Block 36 283 1 :=
  after_row 283 35 (by decide) s36a283u0

theorem row36a282n2 : Block 36 282 2 :=
  @merge 36 282 1 1 row36a282n1 row36a283n1

theorem row36a281n3 : Block 36 281 3 :=
  @merge 36 281 1 2 row36a281n1 row36a282n2

theorem row36a278n6 : Block 36 278 6 :=
  @merge 36 278 3 3 row36a278n3 row36a281n3

theorem s36a284u19 : After 36 284 19 16 :=
  after_end 284 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a284u19)

theorem s36a284u11 : After 36 284 11 24 :=
  after_step 284 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a284u11) s36a284u19

theorem s36a284u5 : After 36 284 5 30 :=
  after_step 284 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a284u5) s36a284u11

theorem s36a284u0 : After 36 284 0 35 :=
  after_step 284 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a284u0) s36a284u5

theorem row36a284n1 : Block 36 284 1 :=
  after_row 284 35 (by decide) s36a284u0

theorem s36a285u19 : After 36 285 19 16 :=
  after_end 285 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a285u19)

theorem s36a285u11 : After 36 285 11 24 :=
  after_step 285 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a285u11) s36a285u19

theorem s36a285u5 : After 36 285 5 30 :=
  after_step 285 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a285u5) s36a285u11

theorem s36a285u0 : After 36 285 0 35 :=
  after_step 285 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a285u0) s36a285u5

theorem row36a285n1 : Block 36 285 1 :=
  after_row 285 35 (by decide) s36a285u0

theorem s36a286u19 : After 36 286 19 16 :=
  after_end 286 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a286u19)

theorem s36a286u11 : After 36 286 11 24 :=
  after_step 286 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a286u11) s36a286u19

theorem s36a286u5 : After 36 286 5 30 :=
  after_step 286 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a286u5) s36a286u11

theorem s36a286u0 : After 36 286 0 35 :=
  after_step 286 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a286u0) s36a286u5

theorem row36a286n1 : Block 36 286 1 :=
  after_row 286 35 (by decide) s36a286u0

theorem row36a285n2 : Block 36 285 2 :=
  @merge 36 285 1 1 row36a285n1 row36a286n1

theorem row36a284n3 : Block 36 284 3 :=
  @merge 36 284 1 2 row36a284n1 row36a285n2

theorem s36a287u19 : After 36 287 19 16 :=
  after_end 287 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a287u19)

theorem s36a287u11 : After 36 287 11 24 :=
  after_step 287 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a287u11) s36a287u19

theorem s36a287u5 : After 36 287 5 30 :=
  after_step 287 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a287u5) s36a287u11

theorem s36a287u0 : After 36 287 0 35 :=
  after_step 287 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a287u0) s36a287u5

theorem row36a287n1 : Block 36 287 1 :=
  after_row 287 35 (by decide) s36a287u0

theorem s36a288u19 : After 36 288 19 16 :=
  after_end 288 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a288u19)

theorem s36a288u11 : After 36 288 11 24 :=
  after_step 288 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a288u11) s36a288u19

theorem s36a288u5 : After 36 288 5 30 :=
  after_step 288 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a288u5) s36a288u11

theorem s36a288u0 : After 36 288 0 35 :=
  after_step 288 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a288u0) s36a288u5

theorem row36a288n1 : Block 36 288 1 :=
  after_row 288 35 (by decide) s36a288u0

theorem s36a289u19 : After 36 289 19 16 :=
  after_end 289 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a289u19)

theorem s36a289u11 : After 36 289 11 24 :=
  after_step 289 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a289u11) s36a289u19

theorem s36a289u5 : After 36 289 5 30 :=
  after_step 289 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a289u5) s36a289u11

theorem s36a289u0 : After 36 289 0 35 :=
  after_step 289 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a289u0) s36a289u5

theorem row36a289n1 : Block 36 289 1 :=
  after_row 289 35 (by decide) s36a289u0

theorem row36a288n2 : Block 36 288 2 :=
  @merge 36 288 1 1 row36a288n1 row36a289n1

theorem row36a287n3 : Block 36 287 3 :=
  @merge 36 287 1 2 row36a287n1 row36a288n2

theorem row36a284n6 : Block 36 284 6 :=
  @merge 36 284 3 3 row36a284n3 row36a287n3

theorem row36a278n12 : Block 36 278 12 :=
  @merge 36 278 6 6 row36a278n6 row36a284n6

theorem row36a266n24 : Block 36 266 24 :=
  @merge 36 266 12 12 row36a266n12 row36a278n12

theorem s36a290u19 : After 36 290 19 16 :=
  after_end 290 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a290u19)

theorem s36a290u11 : After 36 290 11 24 :=
  after_step 290 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a290u11) s36a290u19

theorem s36a290u5 : After 36 290 5 30 :=
  after_step 290 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a290u5) s36a290u11

theorem s36a290u0 : After 36 290 0 35 :=
  after_step 290 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a290u0) s36a290u5

theorem row36a290n1 : Block 36 290 1 :=
  after_row 290 35 (by decide) s36a290u0

theorem s36a291u19 : After 36 291 19 16 :=
  after_end 291 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a291u19)

theorem s36a291u11 : After 36 291 11 24 :=
  after_step 291 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a291u11) s36a291u19

theorem s36a291u5 : After 36 291 5 30 :=
  after_step 291 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a291u5) s36a291u11

theorem s36a291u0 : After 36 291 0 35 :=
  after_step 291 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a291u0) s36a291u5

theorem row36a291n1 : Block 36 291 1 :=
  after_row 291 35 (by decide) s36a291u0

theorem s36a292u19 : After 36 292 19 16 :=
  after_end 292 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a292u19)

theorem s36a292u11 : After 36 292 11 24 :=
  after_step 292 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a292u11) s36a292u19

theorem s36a292u5 : After 36 292 5 30 :=
  after_step 292 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a292u5) s36a292u11

theorem s36a292u0 : After 36 292 0 35 :=
  after_step 292 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a292u0) s36a292u5

theorem row36a292n1 : Block 36 292 1 :=
  after_row 292 35 (by decide) s36a292u0

theorem row36a291n2 : Block 36 291 2 :=
  @merge 36 291 1 1 row36a291n1 row36a292n1

theorem row36a290n3 : Block 36 290 3 :=
  @merge 36 290 1 2 row36a290n1 row36a291n2

theorem s36a293u19 : After 36 293 19 16 :=
  after_end 293 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a293u19)

theorem s36a293u11 : After 36 293 11 24 :=
  after_step 293 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a293u11) s36a293u19

theorem s36a293u5 : After 36 293 5 30 :=
  after_step 293 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a293u5) s36a293u11

theorem s36a293u0 : After 36 293 0 35 :=
  after_step 293 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a293u0) s36a293u5

theorem row36a293n1 : Block 36 293 1 :=
  after_row 293 35 (by decide) s36a293u0

theorem s36a294u19 : After 36 294 19 16 :=
  after_end 294 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a294u19)

theorem s36a294u11 : After 36 294 11 24 :=
  after_step 294 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a294u11) s36a294u19

theorem s36a294u5 : After 36 294 5 30 :=
  after_step 294 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a294u5) s36a294u11

theorem s36a294u0 : After 36 294 0 35 :=
  after_step 294 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a294u0) s36a294u5

theorem row36a294n1 : Block 36 294 1 :=
  after_row 294 35 (by decide) s36a294u0

theorem s36a295u19 : After 36 295 19 16 :=
  after_end 295 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a295u19)

theorem s36a295u11 : After 36 295 11 24 :=
  after_step 295 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a295u11) s36a295u19

theorem s36a295u5 : After 36 295 5 30 :=
  after_step 295 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a295u5) s36a295u11

theorem s36a295u0 : After 36 295 0 35 :=
  after_step 295 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a295u0) s36a295u5

theorem row36a295n1 : Block 36 295 1 :=
  after_row 295 35 (by decide) s36a295u0

theorem row36a294n2 : Block 36 294 2 :=
  @merge 36 294 1 1 row36a294n1 row36a295n1

theorem row36a293n3 : Block 36 293 3 :=
  @merge 36 293 1 2 row36a293n1 row36a294n2

theorem row36a290n6 : Block 36 290 6 :=
  @merge 36 290 3 3 row36a290n3 row36a293n3

theorem s36a296u19 : After 36 296 19 16 :=
  after_end 296 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a296u19)

theorem s36a296u11 : After 36 296 11 24 :=
  after_step 296 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a296u11) s36a296u19

theorem s36a296u5 : After 36 296 5 30 :=
  after_step 296 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a296u5) s36a296u11

theorem s36a296u0 : After 36 296 0 35 :=
  after_step 296 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a296u0) s36a296u5

theorem row36a296n1 : Block 36 296 1 :=
  after_row 296 35 (by decide) s36a296u0

theorem s36a297u19 : After 36 297 19 16 :=
  after_end 297 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a297u19)

theorem s36a297u11 : After 36 297 11 24 :=
  after_step 297 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a297u11) s36a297u19

theorem s36a297u5 : After 36 297 5 30 :=
  after_step 297 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a297u5) s36a297u11

theorem s36a297u0 : After 36 297 0 35 :=
  after_step 297 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a297u0) s36a297u5

theorem row36a297n1 : Block 36 297 1 :=
  after_row 297 35 (by decide) s36a297u0

theorem s36a298u19 : After 36 298 19 16 :=
  after_end 298 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a298u19)

theorem s36a298u11 : After 36 298 11 24 :=
  after_step 298 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a298u11) s36a298u19

theorem s36a298u5 : After 36 298 5 30 :=
  after_step 298 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a298u5) s36a298u11

theorem s36a298u0 : After 36 298 0 35 :=
  after_step 298 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a298u0) s36a298u5

theorem row36a298n1 : Block 36 298 1 :=
  after_row 298 35 (by decide) s36a298u0

theorem row36a297n2 : Block 36 297 2 :=
  @merge 36 297 1 1 row36a297n1 row36a298n1

theorem row36a296n3 : Block 36 296 3 :=
  @merge 36 296 1 2 row36a296n1 row36a297n2

theorem s36a299u19 : After 36 299 19 16 :=
  after_end 299 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a299u19)

theorem s36a299u11 : After 36 299 11 24 :=
  after_step 299 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a299u11) s36a299u19

theorem s36a299u5 : After 36 299 5 30 :=
  after_step 299 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a299u5) s36a299u11

theorem s36a299u0 : After 36 299 0 35 :=
  after_step 299 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a299u0) s36a299u5

theorem row36a299n1 : Block 36 299 1 :=
  after_row 299 35 (by decide) s36a299u0

theorem s36a300u19 : After 36 300 19 16 :=
  after_end 300 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a300u19)

theorem s36a300u11 : After 36 300 11 24 :=
  after_step 300 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a300u11) s36a300u19

theorem s36a300u5 : After 36 300 5 30 :=
  after_step 300 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a300u5) s36a300u11

theorem s36a300u0 : After 36 300 0 35 :=
  after_step 300 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a300u0) s36a300u5

theorem row36a300n1 : Block 36 300 1 :=
  after_row 300 35 (by decide) s36a300u0

theorem s36a301u19 : After 36 301 19 16 :=
  after_end 301 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a301u19)

theorem s36a301u11 : After 36 301 11 24 :=
  after_step 301 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a301u11) s36a301u19

theorem s36a301u5 : After 36 301 5 30 :=
  after_step 301 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a301u5) s36a301u11

theorem s36a301u0 : After 36 301 0 35 :=
  after_step 301 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a301u0) s36a301u5

theorem row36a301n1 : Block 36 301 1 :=
  after_row 301 35 (by decide) s36a301u0

theorem row36a300n2 : Block 36 300 2 :=
  @merge 36 300 1 1 row36a300n1 row36a301n1

theorem row36a299n3 : Block 36 299 3 :=
  @merge 36 299 1 2 row36a299n1 row36a300n2

theorem row36a296n6 : Block 36 296 6 :=
  @merge 36 296 3 3 row36a296n3 row36a299n3

theorem row36a290n12 : Block 36 290 12 :=
  @merge 36 290 6 6 row36a290n6 row36a296n6

theorem s36a302u19 : After 36 302 19 16 :=
  after_end 302 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a302u19)

theorem s36a302u11 : After 36 302 11 24 :=
  after_step 302 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a302u11) s36a302u19

theorem s36a302u5 : After 36 302 5 30 :=
  after_step 302 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a302u5) s36a302u11

theorem s36a302u0 : After 36 302 0 35 :=
  after_step 302 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a302u0) s36a302u5

theorem row36a302n1 : Block 36 302 1 :=
  after_row 302 35 (by decide) s36a302u0

theorem s36a303u19 : After 36 303 19 16 :=
  after_end 303 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a303u19)

theorem s36a303u11 : After 36 303 11 24 :=
  after_step 303 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a303u11) s36a303u19

theorem s36a303u5 : After 36 303 5 30 :=
  after_step 303 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a303u5) s36a303u11

theorem s36a303u0 : After 36 303 0 35 :=
  after_step 303 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a303u0) s36a303u5

theorem row36a303n1 : Block 36 303 1 :=
  after_row 303 35 (by decide) s36a303u0

theorem s36a304u19 : After 36 304 19 16 :=
  after_end 304 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a304u19)

theorem s36a304u11 : After 36 304 11 24 :=
  after_step 304 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a304u11) s36a304u19

theorem s36a304u5 : After 36 304 5 30 :=
  after_step 304 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a304u5) s36a304u11

theorem s36a304u0 : After 36 304 0 35 :=
  after_step 304 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a304u0) s36a304u5

theorem row36a304n1 : Block 36 304 1 :=
  after_row 304 35 (by decide) s36a304u0

theorem row36a303n2 : Block 36 303 2 :=
  @merge 36 303 1 1 row36a303n1 row36a304n1

theorem row36a302n3 : Block 36 302 3 :=
  @merge 36 302 1 2 row36a302n1 row36a303n2

theorem s36a305u19 : After 36 305 19 16 :=
  after_end 305 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a305u19)

theorem s36a305u11 : After 36 305 11 24 :=
  after_step 305 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a305u11) s36a305u19

theorem s36a305u5 : After 36 305 5 30 :=
  after_step 305 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a305u5) s36a305u11

theorem s36a305u0 : After 36 305 0 35 :=
  after_step 305 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a305u0) s36a305u5

theorem row36a305n1 : Block 36 305 1 :=
  after_row 305 35 (by decide) s36a305u0

theorem s36a306u19 : After 36 306 19 16 :=
  after_end 306 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a306u19)

theorem s36a306u11 : After 36 306 11 24 :=
  after_step 306 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a306u11) s36a306u19

theorem s36a306u5 : After 36 306 5 30 :=
  after_step 306 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a306u5) s36a306u11

theorem s36a306u0 : After 36 306 0 35 :=
  after_step 306 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a306u0) s36a306u5

theorem row36a306n1 : Block 36 306 1 :=
  after_row 306 35 (by decide) s36a306u0

theorem s36a307u19 : After 36 307 19 16 :=
  after_end 307 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a307u19)

theorem s36a307u11 : After 36 307 11 24 :=
  after_step 307 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a307u11) s36a307u19

theorem s36a307u5 : After 36 307 5 30 :=
  after_step 307 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a307u5) s36a307u11

theorem s36a307u0 : After 36 307 0 35 :=
  after_step 307 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a307u0) s36a307u5

theorem row36a307n1 : Block 36 307 1 :=
  after_row 307 35 (by decide) s36a307u0

theorem row36a306n2 : Block 36 306 2 :=
  @merge 36 306 1 1 row36a306n1 row36a307n1

theorem row36a305n3 : Block 36 305 3 :=
  @merge 36 305 1 2 row36a305n1 row36a306n2

theorem row36a302n6 : Block 36 302 6 :=
  @merge 36 302 3 3 row36a302n3 row36a305n3

theorem s36a308u19 : After 36 308 19 16 :=
  after_end 308 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a308u19)

theorem s36a308u11 : After 36 308 11 24 :=
  after_step 308 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a308u11) s36a308u19

theorem s36a308u5 : After 36 308 5 30 :=
  after_step 308 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a308u5) s36a308u11

theorem s36a308u0 : After 36 308 0 35 :=
  after_step 308 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a308u0) s36a308u5

theorem row36a308n1 : Block 36 308 1 :=
  after_row 308 35 (by decide) s36a308u0

theorem s36a309u19 : After 36 309 19 16 :=
  after_end 309 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a309u19)

theorem s36a309u11 : After 36 309 11 24 :=
  after_step 309 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a309u11) s36a309u19

theorem s36a309u5 : After 36 309 5 30 :=
  after_step 309 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a309u5) s36a309u11

theorem s36a309u0 : After 36 309 0 35 :=
  after_step 309 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a309u0) s36a309u5

theorem row36a309n1 : Block 36 309 1 :=
  after_row 309 35 (by decide) s36a309u0

theorem s36a310u19 : After 36 310 19 16 :=
  after_end 310 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a310u19)

theorem s36a310u11 : After 36 310 11 24 :=
  after_step 310 11 16 7 (by decide) (by decide) (Light.liftEarly Light.cs36a310u11) s36a310u19

theorem s36a310u5 : After 36 310 5 30 :=
  after_step 310 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a310u5) s36a310u11

theorem s36a310u0 : After 36 310 0 35 :=
  after_step 310 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a310u0) s36a310u5

theorem row36a310n1 : Block 36 310 1 :=
  after_row 310 35 (by decide) s36a310u0

theorem row36a309n2 : Block 36 309 2 :=
  @merge 36 309 1 1 row36a309n1 row36a310n1

theorem row36a308n3 : Block 36 308 3 :=
  @merge 36 308 1 2 row36a308n1 row36a309n2

theorem s36a311u18 : After 36 311 18 17 :=
  after_end 311 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a311u18)

theorem s36a311u11 : After 36 311 11 24 :=
  after_step 311 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a311u11) s36a311u18

theorem s36a311u5 : After 36 311 5 30 :=
  after_step 311 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a311u5) s36a311u11

theorem s36a311u0 : After 36 311 0 35 :=
  after_step 311 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a311u0) s36a311u5

theorem row36a311n1 : Block 36 311 1 :=
  after_row 311 35 (by decide) s36a311u0

theorem s36a312u18 : After 36 312 18 17 :=
  after_end 312 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a312u18)

theorem s36a312u11 : After 36 312 11 24 :=
  after_step 312 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a312u11) s36a312u18

theorem s36a312u5 : After 36 312 5 30 :=
  after_step 312 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a312u5) s36a312u11

theorem s36a312u0 : After 36 312 0 35 :=
  after_step 312 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a312u0) s36a312u5

theorem row36a312n1 : Block 36 312 1 :=
  after_row 312 35 (by decide) s36a312u0

theorem s36a313u18 : After 36 313 18 17 :=
  after_end 313 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a313u18)

theorem s36a313u11 : After 36 313 11 24 :=
  after_step 313 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a313u11) s36a313u18

theorem s36a313u5 : After 36 313 5 30 :=
  after_step 313 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a313u5) s36a313u11

theorem s36a313u0 : After 36 313 0 35 :=
  after_step 313 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a313u0) s36a313u5

theorem row36a313n1 : Block 36 313 1 :=
  after_row 313 35 (by decide) s36a313u0

theorem row36a312n2 : Block 36 312 2 :=
  @merge 36 312 1 1 row36a312n1 row36a313n1

theorem row36a311n3 : Block 36 311 3 :=
  @merge 36 311 1 2 row36a311n1 row36a312n2

theorem row36a308n6 : Block 36 308 6 :=
  @merge 36 308 3 3 row36a308n3 row36a311n3

theorem row36a302n12 : Block 36 302 12 :=
  @merge 36 302 6 6 row36a302n6 row36a308n6

theorem row36a290n24 : Block 36 290 24 :=
  @merge 36 290 12 12 row36a290n12 row36a302n12

theorem s36a314u18 : After 36 314 18 17 :=
  after_end 314 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a314u18)

theorem s36a314u11 : After 36 314 11 24 :=
  after_step 314 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a314u11) s36a314u18

theorem s36a314u5 : After 36 314 5 30 :=
  after_step 314 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a314u5) s36a314u11

theorem s36a314u0 : After 36 314 0 35 :=
  after_step 314 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a314u0) s36a314u5

theorem row36a314n1 : Block 36 314 1 :=
  after_row 314 35 (by decide) s36a314u0

theorem s36a315u18 : After 36 315 18 17 :=
  after_end 315 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a315u18)

theorem s36a315u11 : After 36 315 11 24 :=
  after_step 315 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a315u11) s36a315u18

theorem s36a315u5 : After 36 315 5 30 :=
  after_step 315 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a315u5) s36a315u11

theorem s36a315u0 : After 36 315 0 35 :=
  after_step 315 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a315u0) s36a315u5

theorem row36a315n1 : Block 36 315 1 :=
  after_row 315 35 (by decide) s36a315u0

theorem s36a316u18 : After 36 316 18 17 :=
  after_end 316 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a316u18)

theorem s36a316u11 : After 36 316 11 24 :=
  after_step 316 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a316u11) s36a316u18

theorem s36a316u5 : After 36 316 5 30 :=
  after_step 316 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a316u5) s36a316u11

theorem s36a316u0 : After 36 316 0 35 :=
  after_step 316 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a316u0) s36a316u5

theorem row36a316n1 : Block 36 316 1 :=
  after_row 316 35 (by decide) s36a316u0

theorem row36a315n2 : Block 36 315 2 :=
  @merge 36 315 1 1 row36a315n1 row36a316n1

theorem row36a314n3 : Block 36 314 3 :=
  @merge 36 314 1 2 row36a314n1 row36a315n2

theorem s36a317u18 : After 36 317 18 17 :=
  after_end 317 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a317u18)

theorem s36a317u11 : After 36 317 11 24 :=
  after_step 317 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a317u11) s36a317u18

theorem s36a317u5 : After 36 317 5 30 :=
  after_step 317 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a317u5) s36a317u11

theorem s36a317u0 : After 36 317 0 35 :=
  after_step 317 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a317u0) s36a317u5

theorem row36a317n1 : Block 36 317 1 :=
  after_row 317 35 (by decide) s36a317u0

theorem s36a318u18 : After 36 318 18 17 :=
  after_end 318 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a318u18)

theorem s36a318u11 : After 36 318 11 24 :=
  after_step 318 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a318u11) s36a318u18

theorem s36a318u5 : After 36 318 5 30 :=
  after_step 318 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a318u5) s36a318u11

theorem s36a318u0 : After 36 318 0 35 :=
  after_step 318 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a318u0) s36a318u5

theorem row36a318n1 : Block 36 318 1 :=
  after_row 318 35 (by decide) s36a318u0

theorem s36a319u18 : After 36 319 18 17 :=
  after_end 319 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a319u18)

theorem s36a319u11 : After 36 319 11 24 :=
  after_step 319 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a319u11) s36a319u18

theorem s36a319u5 : After 36 319 5 30 :=
  after_step 319 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a319u5) s36a319u11

theorem s36a319u0 : After 36 319 0 35 :=
  after_step 319 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a319u0) s36a319u5

theorem row36a319n1 : Block 36 319 1 :=
  after_row 319 35 (by decide) s36a319u0

theorem row36a318n2 : Block 36 318 2 :=
  @merge 36 318 1 1 row36a318n1 row36a319n1

theorem row36a317n3 : Block 36 317 3 :=
  @merge 36 317 1 2 row36a317n1 row36a318n2

theorem row36a314n6 : Block 36 314 6 :=
  @merge 36 314 3 3 row36a314n3 row36a317n3

theorem s36a320u18 : After 36 320 18 17 :=
  after_end 320 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a320u18)

theorem s36a320u11 : After 36 320 11 24 :=
  after_step 320 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a320u11) s36a320u18

theorem s36a320u5 : After 36 320 5 30 :=
  after_step 320 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a320u5) s36a320u11

theorem s36a320u0 : After 36 320 0 35 :=
  after_step 320 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a320u0) s36a320u5

theorem row36a320n1 : Block 36 320 1 :=
  after_row 320 35 (by decide) s36a320u0

theorem s36a321u18 : After 36 321 18 17 :=
  after_end 321 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a321u18)

theorem s36a321u11 : After 36 321 11 24 :=
  after_step 321 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a321u11) s36a321u18

theorem s36a321u5 : After 36 321 5 30 :=
  after_step 321 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a321u5) s36a321u11

theorem s36a321u0 : After 36 321 0 35 :=
  after_step 321 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a321u0) s36a321u5

theorem row36a321n1 : Block 36 321 1 :=
  after_row 321 35 (by decide) s36a321u0

theorem s36a322u18 : After 36 322 18 17 :=
  after_end 322 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a322u18)

theorem s36a322u11 : After 36 322 11 24 :=
  after_step 322 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a322u11) s36a322u18

theorem s36a322u5 : After 36 322 5 30 :=
  after_step 322 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a322u5) s36a322u11

theorem s36a322u0 : After 36 322 0 35 :=
  after_step 322 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a322u0) s36a322u5

theorem row36a322n1 : Block 36 322 1 :=
  after_row 322 35 (by decide) s36a322u0

theorem row36a321n2 : Block 36 321 2 :=
  @merge 36 321 1 1 row36a321n1 row36a322n1

theorem row36a320n3 : Block 36 320 3 :=
  @merge 36 320 1 2 row36a320n1 row36a321n2

theorem s36a323u18 : After 36 323 18 17 :=
  after_end 323 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a323u18)

theorem s36a323u11 : After 36 323 11 24 :=
  after_step 323 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a323u11) s36a323u18

theorem s36a323u5 : After 36 323 5 30 :=
  after_step 323 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a323u5) s36a323u11

theorem s36a323u0 : After 36 323 0 35 :=
  after_step 323 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a323u0) s36a323u5

theorem row36a323n1 : Block 36 323 1 :=
  after_row 323 35 (by decide) s36a323u0

theorem s36a324u18 : After 36 324 18 17 :=
  after_end 324 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a324u18)

theorem s36a324u11 : After 36 324 11 24 :=
  after_step 324 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a324u11) s36a324u18

theorem s36a324u5 : After 36 324 5 30 :=
  after_step 324 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a324u5) s36a324u11

theorem s36a324u0 : After 36 324 0 35 :=
  after_step 324 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a324u0) s36a324u5

theorem row36a324n1 : Block 36 324 1 :=
  after_row 324 35 (by decide) s36a324u0

theorem s36a325u18 : After 36 325 18 17 :=
  after_end 325 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a325u18)

theorem s36a325u11 : After 36 325 11 24 :=
  after_step 325 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a325u11) s36a325u18

theorem s36a325u5 : After 36 325 5 30 :=
  after_step 325 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a325u5) s36a325u11

theorem s36a325u0 : After 36 325 0 35 :=
  after_step 325 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a325u0) s36a325u5

theorem row36a325n1 : Block 36 325 1 :=
  after_row 325 35 (by decide) s36a325u0

theorem row36a324n2 : Block 36 324 2 :=
  @merge 36 324 1 1 row36a324n1 row36a325n1

theorem row36a323n3 : Block 36 323 3 :=
  @merge 36 323 1 2 row36a323n1 row36a324n2

theorem row36a320n6 : Block 36 320 6 :=
  @merge 36 320 3 3 row36a320n3 row36a323n3

theorem row36a314n12 : Block 36 314 12 :=
  @merge 36 314 6 6 row36a314n6 row36a320n6

theorem s36a326u18 : After 36 326 18 17 :=
  after_end 326 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a326u18)

theorem s36a326u11 : After 36 326 11 24 :=
  after_step 326 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a326u11) s36a326u18

theorem s36a326u5 : After 36 326 5 30 :=
  after_step 326 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a326u5) s36a326u11

theorem s36a326u0 : After 36 326 0 35 :=
  after_step 326 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a326u0) s36a326u5

theorem row36a326n1 : Block 36 326 1 :=
  after_row 326 35 (by decide) s36a326u0

theorem s36a327u18 : After 36 327 18 17 :=
  after_end 327 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a327u18)

theorem s36a327u11 : After 36 327 11 24 :=
  after_step 327 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a327u11) s36a327u18

theorem s36a327u5 : After 36 327 5 30 :=
  after_step 327 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a327u5) s36a327u11

theorem s36a327u0 : After 36 327 0 35 :=
  after_step 327 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a327u0) s36a327u5

theorem row36a327n1 : Block 36 327 1 :=
  after_row 327 35 (by decide) s36a327u0

theorem s36a328u18 : After 36 328 18 17 :=
  after_end 328 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a328u18)

theorem s36a328u11 : After 36 328 11 24 :=
  after_step 328 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a328u11) s36a328u18

theorem s36a328u5 : After 36 328 5 30 :=
  after_step 328 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a328u5) s36a328u11

theorem s36a328u0 : After 36 328 0 35 :=
  after_step 328 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a328u0) s36a328u5

theorem row36a328n1 : Block 36 328 1 :=
  after_row 328 35 (by decide) s36a328u0

theorem row36a327n2 : Block 36 327 2 :=
  @merge 36 327 1 1 row36a327n1 row36a328n1

theorem row36a326n3 : Block 36 326 3 :=
  @merge 36 326 1 2 row36a326n1 row36a327n2

theorem s36a329u18 : After 36 329 18 17 :=
  after_end 329 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a329u18)

theorem s36a329u11 : After 36 329 11 24 :=
  after_step 329 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a329u11) s36a329u18

theorem s36a329u5 : After 36 329 5 30 :=
  after_step 329 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a329u5) s36a329u11

theorem s36a329u0 : After 36 329 0 35 :=
  after_step 329 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a329u0) s36a329u5

theorem row36a329n1 : Block 36 329 1 :=
  after_row 329 35 (by decide) s36a329u0

theorem s36a330u18 : After 36 330 18 17 :=
  after_end 330 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a330u18)

theorem s36a330u11 : After 36 330 11 24 :=
  after_step 330 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a330u11) s36a330u18

theorem s36a330u5 : After 36 330 5 30 :=
  after_step 330 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a330u5) s36a330u11

theorem s36a330u0 : After 36 330 0 35 :=
  after_step 330 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a330u0) s36a330u5

theorem row36a330n1 : Block 36 330 1 :=
  after_row 330 35 (by decide) s36a330u0

theorem s36a331u18 : After 36 331 18 17 :=
  after_end 331 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a331u18)

theorem s36a331u11 : After 36 331 11 24 :=
  after_step 331 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a331u11) s36a331u18

theorem s36a331u5 : After 36 331 5 30 :=
  after_step 331 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a331u5) s36a331u11

theorem s36a331u0 : After 36 331 0 35 :=
  after_step 331 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a331u0) s36a331u5

theorem row36a331n1 : Block 36 331 1 :=
  after_row 331 35 (by decide) s36a331u0

theorem row36a330n2 : Block 36 330 2 :=
  @merge 36 330 1 1 row36a330n1 row36a331n1

theorem row36a329n3 : Block 36 329 3 :=
  @merge 36 329 1 2 row36a329n1 row36a330n2

theorem row36a326n6 : Block 36 326 6 :=
  @merge 36 326 3 3 row36a326n3 row36a329n3

theorem s36a332u18 : After 36 332 18 17 :=
  after_end 332 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a332u18)

theorem s36a332u11 : After 36 332 11 24 :=
  after_step 332 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a332u11) s36a332u18

theorem s36a332u5 : After 36 332 5 30 :=
  after_step 332 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a332u5) s36a332u11

theorem s36a332u0 : After 36 332 0 35 :=
  after_step 332 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a332u0) s36a332u5

theorem row36a332n1 : Block 36 332 1 :=
  after_row 332 35 (by decide) s36a332u0

theorem s36a333u18 : After 36 333 18 17 :=
  after_end 333 18 17 (by decide) (by decide) (Light.liftFew Light.cs36a333u18)

theorem s36a333u11 : After 36 333 11 24 :=
  after_step 333 11 17 6 (by decide) (by decide) (Light.liftEarly Light.cs36a333u11) s36a333u18

theorem s36a333u5 : After 36 333 5 30 :=
  after_step 333 5 24 5 (by decide) (by decide) (Light.liftEarly Light.cs36a333u5) s36a333u11

theorem s36a333u0 : After 36 333 0 35 :=
  after_step 333 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a333u0) s36a333u5

theorem row36a333n1 : Block 36 333 1 :=
  after_row 333 35 (by decide) s36a333u0

theorem s36a334u17 : After 36 334 17 18 :=
  after_end 334 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a334u17)

theorem s36a334u10 : After 36 334 10 25 :=
  after_step 334 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a334u10) s36a334u17

theorem s36a334u5 : After 36 334 5 30 :=
  after_step 334 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a334u5) s36a334u10

theorem s36a334u0 : After 36 334 0 35 :=
  after_step 334 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a334u0) s36a334u5

theorem row36a334n1 : Block 36 334 1 :=
  after_row 334 35 (by decide) s36a334u0

theorem row36a333n2 : Block 36 333 2 :=
  @merge 36 333 1 1 row36a333n1 row36a334n1

theorem row36a332n3 : Block 36 332 3 :=
  @merge 36 332 1 2 row36a332n1 row36a333n2

theorem s36a335u17 : After 36 335 17 18 :=
  after_end 335 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a335u17)

theorem s36a335u10 : After 36 335 10 25 :=
  after_step 335 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a335u10) s36a335u17

theorem s36a335u5 : After 36 335 5 30 :=
  after_step 335 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a335u5) s36a335u10

theorem s36a335u0 : After 36 335 0 35 :=
  after_step 335 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a335u0) s36a335u5

theorem row36a335n1 : Block 36 335 1 :=
  after_row 335 35 (by decide) s36a335u0

theorem s36a336u17 : After 36 336 17 18 :=
  after_end 336 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a336u17)

theorem s36a336u10 : After 36 336 10 25 :=
  after_step 336 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a336u10) s36a336u17

theorem s36a336u5 : After 36 336 5 30 :=
  after_step 336 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a336u5) s36a336u10

theorem s36a336u0 : After 36 336 0 35 :=
  after_step 336 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a336u0) s36a336u5

theorem row36a336n1 : Block 36 336 1 :=
  after_row 336 35 (by decide) s36a336u0

theorem s36a337u17 : After 36 337 17 18 :=
  after_end 337 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a337u17)

theorem s36a337u10 : After 36 337 10 25 :=
  after_step 337 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a337u10) s36a337u17

theorem s36a337u5 : After 36 337 5 30 :=
  after_step 337 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a337u5) s36a337u10

theorem s36a337u0 : After 36 337 0 35 :=
  after_step 337 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a337u0) s36a337u5

theorem row36a337n1 : Block 36 337 1 :=
  after_row 337 35 (by decide) s36a337u0

theorem row36a336n2 : Block 36 336 2 :=
  @merge 36 336 1 1 row36a336n1 row36a337n1

theorem row36a335n3 : Block 36 335 3 :=
  @merge 36 335 1 2 row36a335n1 row36a336n2

theorem row36a332n6 : Block 36 332 6 :=
  @merge 36 332 3 3 row36a332n3 row36a335n3

theorem row36a326n12 : Block 36 326 12 :=
  @merge 36 326 6 6 row36a326n6 row36a332n6

theorem row36a314n24 : Block 36 314 24 :=
  @merge 36 314 12 12 row36a314n12 row36a326n12

theorem s36a338u17 : After 36 338 17 18 :=
  after_end 338 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a338u17)

theorem s36a338u10 : After 36 338 10 25 :=
  after_step 338 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a338u10) s36a338u17

theorem s36a338u5 : After 36 338 5 30 :=
  after_step 338 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a338u5) s36a338u10

theorem s36a338u0 : After 36 338 0 35 :=
  after_step 338 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a338u0) s36a338u5

theorem row36a338n1 : Block 36 338 1 :=
  after_row 338 35 (by decide) s36a338u0

theorem s36a339u17 : After 36 339 17 18 :=
  after_end 339 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a339u17)

theorem s36a339u10 : After 36 339 10 25 :=
  after_step 339 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a339u10) s36a339u17

theorem s36a339u5 : After 36 339 5 30 :=
  after_step 339 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a339u5) s36a339u10

theorem s36a339u0 : After 36 339 0 35 :=
  after_step 339 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a339u0) s36a339u5

theorem row36a339n1 : Block 36 339 1 :=
  after_row 339 35 (by decide) s36a339u0

theorem s36a340u17 : After 36 340 17 18 :=
  after_end 340 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a340u17)

theorem s36a340u10 : After 36 340 10 25 :=
  after_step 340 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a340u10) s36a340u17

theorem s36a340u5 : After 36 340 5 30 :=
  after_step 340 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a340u5) s36a340u10

theorem s36a340u0 : After 36 340 0 35 :=
  after_step 340 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a340u0) s36a340u5

theorem row36a340n1 : Block 36 340 1 :=
  after_row 340 35 (by decide) s36a340u0

theorem row36a339n2 : Block 36 339 2 :=
  @merge 36 339 1 1 row36a339n1 row36a340n1

theorem row36a338n3 : Block 36 338 3 :=
  @merge 36 338 1 2 row36a338n1 row36a339n2

theorem s36a341u17 : After 36 341 17 18 :=
  after_end 341 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a341u17)

theorem s36a341u10 : After 36 341 10 25 :=
  after_step 341 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a341u10) s36a341u17

theorem s36a341u5 : After 36 341 5 30 :=
  after_step 341 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a341u5) s36a341u10

theorem s36a341u0 : After 36 341 0 35 :=
  after_step 341 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a341u0) s36a341u5

theorem row36a341n1 : Block 36 341 1 :=
  after_row 341 35 (by decide) s36a341u0

theorem s36a342u17 : After 36 342 17 18 :=
  after_end 342 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a342u17)

theorem s36a342u10 : After 36 342 10 25 :=
  after_step 342 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a342u10) s36a342u17

theorem s36a342u5 : After 36 342 5 30 :=
  after_step 342 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a342u5) s36a342u10

theorem s36a342u0 : After 36 342 0 35 :=
  after_step 342 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a342u0) s36a342u5

theorem row36a342n1 : Block 36 342 1 :=
  after_row 342 35 (by decide) s36a342u0

theorem s36a343u17 : After 36 343 17 18 :=
  after_end 343 17 18 (by decide) (by decide) (Light.liftFew Light.cs36a343u17)

theorem s36a343u10 : After 36 343 10 25 :=
  after_step 343 10 18 6 (by decide) (by decide) (Light.liftEarly Light.cs36a343u10) s36a343u17

theorem s36a343u5 : After 36 343 5 30 :=
  after_step 343 5 25 4 (by decide) (by decide) (Light.liftEarly Light.cs36a343u5) s36a343u10

theorem s36a343u0 : After 36 343 0 35 :=
  after_step 343 0 30 4 (by decide) (by decide) (Light.liftEarly Light.cs36a343u0) s36a343u5

theorem row36a343n1 : Block 36 343 1 :=
  after_row 343 35 (by decide) s36a343u0

theorem row36a342n2 : Block 36 342 2 :=
  @merge 36 342 1 1 row36a342n1 row36a343n1

theorem row36a341n3 : Block 36 341 3 :=
  @merge 36 341 1 2 row36a341n1 row36a342n2

theorem row36a338n6 : Block 36 338 6 :=
  @merge 36 338 3 3 row36a338n3 row36a341n3

theorem s36a344u15 : After 36 344 15 20 :=
  after_end 344 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a344u15)

theorem s36a344u9 : After 36 344 9 26 :=
  after_step 344 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a344u9) s36a344u15

theorem s36a344u4 : After 36 344 4 31 :=
  after_step 344 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a344u4) s36a344u9

theorem s36a344u0 : After 36 344 0 35 :=
  after_step 344 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a344u0) s36a344u4

theorem row36a344n1 : Block 36 344 1 :=
  after_row 344 35 (by decide) s36a344u0

theorem s36a345u15 : After 36 345 15 20 :=
  after_end 345 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a345u15)

theorem s36a345u9 : After 36 345 9 26 :=
  after_step 345 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a345u9) s36a345u15

theorem s36a345u4 : After 36 345 4 31 :=
  after_step 345 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a345u4) s36a345u9

theorem s36a345u0 : After 36 345 0 35 :=
  after_step 345 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a345u0) s36a345u4

theorem row36a345n1 : Block 36 345 1 :=
  after_row 345 35 (by decide) s36a345u0

theorem s36a346u15 : After 36 346 15 20 :=
  after_end 346 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a346u15)

theorem s36a346u9 : After 36 346 9 26 :=
  after_step 346 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a346u9) s36a346u15

theorem s36a346u4 : After 36 346 4 31 :=
  after_step 346 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a346u4) s36a346u9

theorem s36a346u0 : After 36 346 0 35 :=
  after_step 346 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a346u0) s36a346u4

theorem row36a346n1 : Block 36 346 1 :=
  after_row 346 35 (by decide) s36a346u0

theorem row36a345n2 : Block 36 345 2 :=
  @merge 36 345 1 1 row36a345n1 row36a346n1

theorem row36a344n3 : Block 36 344 3 :=
  @merge 36 344 1 2 row36a344n1 row36a345n2

theorem s36a347u15 : After 36 347 15 20 :=
  after_end 347 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a347u15)

theorem s36a347u9 : After 36 347 9 26 :=
  after_step 347 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a347u9) s36a347u15

theorem s36a347u4 : After 36 347 4 31 :=
  after_step 347 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a347u4) s36a347u9

theorem s36a347u0 : After 36 347 0 35 :=
  after_step 347 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a347u0) s36a347u4

theorem row36a347n1 : Block 36 347 1 :=
  after_row 347 35 (by decide) s36a347u0

theorem s36a348u15 : After 36 348 15 20 :=
  after_end 348 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a348u15)

theorem s36a348u9 : After 36 348 9 26 :=
  after_step 348 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a348u9) s36a348u15

theorem s36a348u4 : After 36 348 4 31 :=
  after_step 348 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a348u4) s36a348u9

theorem s36a348u0 : After 36 348 0 35 :=
  after_step 348 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a348u0) s36a348u4

theorem row36a348n1 : Block 36 348 1 :=
  after_row 348 35 (by decide) s36a348u0

theorem s36a349u15 : After 36 349 15 20 :=
  after_end 349 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a349u15)

theorem s36a349u9 : After 36 349 9 26 :=
  after_step 349 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a349u9) s36a349u15

theorem s36a349u4 : After 36 349 4 31 :=
  after_step 349 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a349u4) s36a349u9

theorem s36a349u0 : After 36 349 0 35 :=
  after_step 349 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a349u0) s36a349u4

theorem row36a349n1 : Block 36 349 1 :=
  after_row 349 35 (by decide) s36a349u0

theorem row36a348n2 : Block 36 348 2 :=
  @merge 36 348 1 1 row36a348n1 row36a349n1

theorem row36a347n3 : Block 36 347 3 :=
  @merge 36 347 1 2 row36a347n1 row36a348n2

theorem row36a344n6 : Block 36 344 6 :=
  @merge 36 344 3 3 row36a344n3 row36a347n3

theorem row36a338n12 : Block 36 338 12 :=
  @merge 36 338 6 6 row36a338n6 row36a344n6

theorem s36a350u15 : After 36 350 15 20 :=
  after_end 350 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a350u15)

theorem s36a350u9 : After 36 350 9 26 :=
  after_step 350 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a350u9) s36a350u15

theorem s36a350u4 : After 36 350 4 31 :=
  after_step 350 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a350u4) s36a350u9

theorem s36a350u0 : After 36 350 0 35 :=
  after_step 350 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a350u0) s36a350u4

theorem row36a350n1 : Block 36 350 1 :=
  after_row 350 35 (by decide) s36a350u0

theorem s36a351u15 : After 36 351 15 20 :=
  after_end 351 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a351u15)

theorem s36a351u9 : After 36 351 9 26 :=
  after_step 351 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a351u9) s36a351u15

theorem s36a351u4 : After 36 351 4 31 :=
  after_step 351 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a351u4) s36a351u9

theorem s36a351u0 : After 36 351 0 35 :=
  after_step 351 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a351u0) s36a351u4

theorem row36a351n1 : Block 36 351 1 :=
  after_row 351 35 (by decide) s36a351u0

theorem s36a352u15 : After 36 352 15 20 :=
  after_end 352 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a352u15)

theorem s36a352u9 : After 36 352 9 26 :=
  after_step 352 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a352u9) s36a352u15

theorem s36a352u4 : After 36 352 4 31 :=
  after_step 352 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a352u4) s36a352u9

theorem s36a352u0 : After 36 352 0 35 :=
  after_step 352 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a352u0) s36a352u4

theorem row36a352n1 : Block 36 352 1 :=
  after_row 352 35 (by decide) s36a352u0

theorem row36a351n2 : Block 36 351 2 :=
  @merge 36 351 1 1 row36a351n1 row36a352n1

theorem row36a350n3 : Block 36 350 3 :=
  @merge 36 350 1 2 row36a350n1 row36a351n2

theorem s36a353u15 : After 36 353 15 20 :=
  after_end 353 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a353u15)

theorem s36a353u9 : After 36 353 9 26 :=
  after_step 353 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a353u9) s36a353u15

theorem s36a353u4 : After 36 353 4 31 :=
  after_step 353 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a353u4) s36a353u9

theorem s36a353u0 : After 36 353 0 35 :=
  after_step 353 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a353u0) s36a353u4

theorem row36a353n1 : Block 36 353 1 :=
  after_row 353 35 (by decide) s36a353u0

theorem s36a354u15 : After 36 354 15 20 :=
  after_end 354 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a354u15)

theorem s36a354u9 : After 36 354 9 26 :=
  after_step 354 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a354u9) s36a354u15

theorem s36a354u4 : After 36 354 4 31 :=
  after_step 354 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a354u4) s36a354u9

theorem s36a354u0 : After 36 354 0 35 :=
  after_step 354 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a354u0) s36a354u4

theorem row36a354n1 : Block 36 354 1 :=
  after_row 354 35 (by decide) s36a354u0

theorem s36a355u15 : After 36 355 15 20 :=
  after_end 355 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a355u15)

theorem s36a355u9 : After 36 355 9 26 :=
  after_step 355 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a355u9) s36a355u15

theorem s36a355u4 : After 36 355 4 31 :=
  after_step 355 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a355u4) s36a355u9

theorem s36a355u0 : After 36 355 0 35 :=
  after_step 355 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a355u0) s36a355u4

theorem row36a355n1 : Block 36 355 1 :=
  after_row 355 35 (by decide) s36a355u0

theorem row36a354n2 : Block 36 354 2 :=
  @merge 36 354 1 1 row36a354n1 row36a355n1

theorem row36a353n3 : Block 36 353 3 :=
  @merge 36 353 1 2 row36a353n1 row36a354n2

theorem row36a350n6 : Block 36 350 6 :=
  @merge 36 350 3 3 row36a350n3 row36a353n3

theorem s36a356u15 : After 36 356 15 20 :=
  after_end 356 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a356u15)

theorem s36a356u9 : After 36 356 9 26 :=
  after_step 356 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a356u9) s36a356u15

theorem s36a356u4 : After 36 356 4 31 :=
  after_step 356 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a356u4) s36a356u9

theorem s36a356u0 : After 36 356 0 35 :=
  after_step 356 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a356u0) s36a356u4

theorem row36a356n1 : Block 36 356 1 :=
  after_row 356 35 (by decide) s36a356u0

theorem s36a357u15 : After 36 357 15 20 :=
  after_end 357 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a357u15)

theorem s36a357u9 : After 36 357 9 26 :=
  after_step 357 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a357u9) s36a357u15

theorem s36a357u4 : After 36 357 4 31 :=
  after_step 357 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a357u4) s36a357u9

theorem s36a357u0 : After 36 357 0 35 :=
  after_step 357 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a357u0) s36a357u4

theorem row36a357n1 : Block 36 357 1 :=
  after_row 357 35 (by decide) s36a357u0

theorem s36a358u15 : After 36 358 15 20 :=
  after_end 358 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a358u15)

theorem s36a358u9 : After 36 358 9 26 :=
  after_step 358 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a358u9) s36a358u15

theorem s36a358u4 : After 36 358 4 31 :=
  after_step 358 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a358u4) s36a358u9

theorem s36a358u0 : After 36 358 0 35 :=
  after_step 358 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a358u0) s36a358u4

theorem row36a358n1 : Block 36 358 1 :=
  after_row 358 35 (by decide) s36a358u0

theorem row36a357n2 : Block 36 357 2 :=
  @merge 36 357 1 1 row36a357n1 row36a358n1

theorem row36a356n3 : Block 36 356 3 :=
  @merge 36 356 1 2 row36a356n1 row36a357n2

theorem s36a359u15 : After 36 359 15 20 :=
  after_end 359 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a359u15)

theorem s36a359u9 : After 36 359 9 26 :=
  after_step 359 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a359u9) s36a359u15

theorem s36a359u4 : After 36 359 4 31 :=
  after_step 359 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a359u4) s36a359u9

theorem s36a359u0 : After 36 359 0 35 :=
  after_step 359 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a359u0) s36a359u4

theorem row36a359n1 : Block 36 359 1 :=
  after_row 359 35 (by decide) s36a359u0

theorem s36a360u15 : After 36 360 15 20 :=
  after_end 360 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a360u15)

theorem s36a360u9 : After 36 360 9 26 :=
  after_step 360 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a360u9) s36a360u15

theorem s36a360u4 : After 36 360 4 31 :=
  after_step 360 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a360u4) s36a360u9

theorem s36a360u0 : After 36 360 0 35 :=
  after_step 360 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a360u0) s36a360u4

theorem row36a360n1 : Block 36 360 1 :=
  after_row 360 35 (by decide) s36a360u0

theorem s36a361u15 : After 36 361 15 20 :=
  after_end 361 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a361u15)

theorem s36a361u9 : After 36 361 9 26 :=
  after_step 361 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a361u9) s36a361u15

theorem s36a361u4 : After 36 361 4 31 :=
  after_step 361 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a361u4) s36a361u9

theorem s36a361u0 : After 36 361 0 35 :=
  after_step 361 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a361u0) s36a361u4

theorem row36a361n1 : Block 36 361 1 :=
  after_row 361 35 (by decide) s36a361u0

theorem row36a360n2 : Block 36 360 2 :=
  @merge 36 360 1 1 row36a360n1 row36a361n1

theorem row36a359n3 : Block 36 359 3 :=
  @merge 36 359 1 2 row36a359n1 row36a360n2

theorem row36a356n6 : Block 36 356 6 :=
  @merge 36 356 3 3 row36a356n3 row36a359n3

theorem row36a350n12 : Block 36 350 12 :=
  @merge 36 350 6 6 row36a350n6 row36a356n6

theorem row36a338n24 : Block 36 338 24 :=
  @merge 36 338 12 12 row36a338n12 row36a350n12

theorem s36a362u15 : After 36 362 15 20 :=
  after_end 362 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a362u15)

theorem s36a362u9 : After 36 362 9 26 :=
  after_step 362 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a362u9) s36a362u15

theorem s36a362u4 : After 36 362 4 31 :=
  after_step 362 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a362u4) s36a362u9

theorem s36a362u0 : After 36 362 0 35 :=
  after_step 362 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a362u0) s36a362u4

theorem row36a362n1 : Block 36 362 1 :=
  after_row 362 35 (by decide) s36a362u0

theorem s36a363u15 : After 36 363 15 20 :=
  after_end 363 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a363u15)

theorem s36a363u9 : After 36 363 9 26 :=
  after_step 363 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a363u9) s36a363u15

theorem s36a363u4 : After 36 363 4 31 :=
  after_step 363 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a363u4) s36a363u9

theorem s36a363u0 : After 36 363 0 35 :=
  after_step 363 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a363u0) s36a363u4

theorem row36a363n1 : Block 36 363 1 :=
  after_row 363 35 (by decide) s36a363u0

theorem s36a364u15 : After 36 364 15 20 :=
  after_end 364 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a364u15)

theorem s36a364u9 : After 36 364 9 26 :=
  after_step 364 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a364u9) s36a364u15

theorem s36a364u4 : After 36 364 4 31 :=
  after_step 364 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a364u4) s36a364u9

theorem s36a364u0 : After 36 364 0 35 :=
  after_step 364 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a364u0) s36a364u4

theorem row36a364n1 : Block 36 364 1 :=
  after_row 364 35 (by decide) s36a364u0

theorem row36a363n2 : Block 36 363 2 :=
  @merge 36 363 1 1 row36a363n1 row36a364n1

theorem row36a362n3 : Block 36 362 3 :=
  @merge 36 362 1 2 row36a362n1 row36a363n2

theorem s36a365u15 : After 36 365 15 20 :=
  after_end 365 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a365u15)

theorem s36a365u9 : After 36 365 9 26 :=
  after_step 365 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a365u9) s36a365u15

theorem s36a365u4 : After 36 365 4 31 :=
  after_step 365 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a365u4) s36a365u9

theorem s36a365u0 : After 36 365 0 35 :=
  after_step 365 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a365u0) s36a365u4

theorem row36a365n1 : Block 36 365 1 :=
  after_row 365 35 (by decide) s36a365u0

theorem s36a366u15 : After 36 366 15 20 :=
  after_end 366 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a366u15)

theorem s36a366u9 : After 36 366 9 26 :=
  after_step 366 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a366u9) s36a366u15

theorem s36a366u4 : After 36 366 4 31 :=
  after_step 366 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a366u4) s36a366u9

theorem s36a366u0 : After 36 366 0 35 :=
  after_step 366 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a366u0) s36a366u4

theorem row36a366n1 : Block 36 366 1 :=
  after_row 366 35 (by decide) s36a366u0

theorem s36a367u15 : After 36 367 15 20 :=
  after_end 367 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a367u15)

theorem s36a367u9 : After 36 367 9 26 :=
  after_step 367 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a367u9) s36a367u15

theorem s36a367u4 : After 36 367 4 31 :=
  after_step 367 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a367u4) s36a367u9

theorem s36a367u0 : After 36 367 0 35 :=
  after_step 367 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a367u0) s36a367u4

theorem row36a367n1 : Block 36 367 1 :=
  after_row 367 35 (by decide) s36a367u0

theorem row36a366n2 : Block 36 366 2 :=
  @merge 36 366 1 1 row36a366n1 row36a367n1

theorem row36a365n3 : Block 36 365 3 :=
  @merge 36 365 1 2 row36a365n1 row36a366n2

theorem row36a362n6 : Block 36 362 6 :=
  @merge 36 362 3 3 row36a362n3 row36a365n3

theorem s36a368u15 : After 36 368 15 20 :=
  after_end 368 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a368u15)

theorem s36a368u9 : After 36 368 9 26 :=
  after_step 368 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a368u9) s36a368u15

theorem s36a368u4 : After 36 368 4 31 :=
  after_step 368 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a368u4) s36a368u9

theorem s36a368u0 : After 36 368 0 35 :=
  after_step 368 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a368u0) s36a368u4

theorem row36a368n1 : Block 36 368 1 :=
  after_row 368 35 (by decide) s36a368u0

theorem s36a369u15 : After 36 369 15 20 :=
  after_end 369 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a369u15)

theorem s36a369u9 : After 36 369 9 26 :=
  after_step 369 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a369u9) s36a369u15

theorem s36a369u4 : After 36 369 4 31 :=
  after_step 369 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a369u4) s36a369u9

theorem s36a369u0 : After 36 369 0 35 :=
  after_step 369 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a369u0) s36a369u4

theorem row36a369n1 : Block 36 369 1 :=
  after_row 369 35 (by decide) s36a369u0

theorem s36a370u15 : After 36 370 15 20 :=
  after_end 370 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a370u15)

theorem s36a370u9 : After 36 370 9 26 :=
  after_step 370 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a370u9) s36a370u15

theorem s36a370u4 : After 36 370 4 31 :=
  after_step 370 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a370u4) s36a370u9

theorem s36a370u0 : After 36 370 0 35 :=
  after_step 370 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a370u0) s36a370u4

theorem row36a370n1 : Block 36 370 1 :=
  after_row 370 35 (by decide) s36a370u0

theorem row36a369n2 : Block 36 369 2 :=
  @merge 36 369 1 1 row36a369n1 row36a370n1

theorem row36a368n3 : Block 36 368 3 :=
  @merge 36 368 1 2 row36a368n1 row36a369n2

theorem s36a371u15 : After 36 371 15 20 :=
  after_end 371 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a371u15)

theorem s36a371u9 : After 36 371 9 26 :=
  after_step 371 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a371u9) s36a371u15

theorem s36a371u4 : After 36 371 4 31 :=
  after_step 371 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a371u4) s36a371u9

theorem s36a371u0 : After 36 371 0 35 :=
  after_step 371 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a371u0) s36a371u4

theorem row36a371n1 : Block 36 371 1 :=
  after_row 371 35 (by decide) s36a371u0

theorem s36a372u15 : After 36 372 15 20 :=
  after_end 372 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a372u15)

theorem s36a372u9 : After 36 372 9 26 :=
  after_step 372 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a372u9) s36a372u15

theorem s36a372u4 : After 36 372 4 31 :=
  after_step 372 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a372u4) s36a372u9

theorem s36a372u0 : After 36 372 0 35 :=
  after_step 372 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a372u0) s36a372u4

theorem row36a372n1 : Block 36 372 1 :=
  after_row 372 35 (by decide) s36a372u0

theorem s36a373u15 : After 36 373 15 20 :=
  after_end 373 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a373u15)

theorem s36a373u9 : After 36 373 9 26 :=
  after_step 373 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a373u9) s36a373u15

theorem s36a373u4 : After 36 373 4 31 :=
  after_step 373 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a373u4) s36a373u9

theorem s36a373u0 : After 36 373 0 35 :=
  after_step 373 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a373u0) s36a373u4

theorem row36a373n1 : Block 36 373 1 :=
  after_row 373 35 (by decide) s36a373u0

theorem row36a372n2 : Block 36 372 2 :=
  @merge 36 372 1 1 row36a372n1 row36a373n1

theorem row36a371n3 : Block 36 371 3 :=
  @merge 36 371 1 2 row36a371n1 row36a372n2

theorem row36a368n6 : Block 36 368 6 :=
  @merge 36 368 3 3 row36a368n3 row36a371n3

theorem row36a362n12 : Block 36 362 12 :=
  @merge 36 362 6 6 row36a362n6 row36a368n6

theorem s36a374u15 : After 36 374 15 20 :=
  after_end 374 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a374u15)

theorem s36a374u9 : After 36 374 9 26 :=
  after_step 374 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a374u9) s36a374u15

theorem s36a374u4 : After 36 374 4 31 :=
  after_step 374 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a374u4) s36a374u9

theorem s36a374u0 : After 36 374 0 35 :=
  after_step 374 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a374u0) s36a374u4

theorem row36a374n1 : Block 36 374 1 :=
  after_row 374 35 (by decide) s36a374u0

theorem s36a375u15 : After 36 375 15 20 :=
  after_end 375 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a375u15)

theorem s36a375u9 : After 36 375 9 26 :=
  after_step 375 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a375u9) s36a375u15

theorem s36a375u4 : After 36 375 4 31 :=
  after_step 375 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a375u4) s36a375u9

theorem s36a375u0 : After 36 375 0 35 :=
  after_step 375 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a375u0) s36a375u4

theorem row36a375n1 : Block 36 375 1 :=
  after_row 375 35 (by decide) s36a375u0

theorem s36a376u15 : After 36 376 15 20 :=
  after_end 376 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a376u15)

theorem s36a376u9 : After 36 376 9 26 :=
  after_step 376 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a376u9) s36a376u15

theorem s36a376u4 : After 36 376 4 31 :=
  after_step 376 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a376u4) s36a376u9

theorem s36a376u0 : After 36 376 0 35 :=
  after_step 376 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a376u0) s36a376u4

theorem row36a376n1 : Block 36 376 1 :=
  after_row 376 35 (by decide) s36a376u0

theorem row36a375n2 : Block 36 375 2 :=
  @merge 36 375 1 1 row36a375n1 row36a376n1

theorem row36a374n3 : Block 36 374 3 :=
  @merge 36 374 1 2 row36a374n1 row36a375n2

theorem s36a377u15 : After 36 377 15 20 :=
  after_end 377 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a377u15)

theorem s36a377u9 : After 36 377 9 26 :=
  after_step 377 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a377u9) s36a377u15

theorem s36a377u4 : After 36 377 4 31 :=
  after_step 377 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a377u4) s36a377u9

theorem s36a377u0 : After 36 377 0 35 :=
  after_step 377 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a377u0) s36a377u4

theorem row36a377n1 : Block 36 377 1 :=
  after_row 377 35 (by decide) s36a377u0

theorem s36a378u15 : After 36 378 15 20 :=
  after_end 378 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a378u15)

theorem s36a378u9 : After 36 378 9 26 :=
  after_step 378 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a378u9) s36a378u15

theorem s36a378u4 : After 36 378 4 31 :=
  after_step 378 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a378u4) s36a378u9

theorem s36a378u0 : After 36 378 0 35 :=
  after_step 378 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a378u0) s36a378u4

theorem row36a378n1 : Block 36 378 1 :=
  after_row 378 35 (by decide) s36a378u0

theorem s36a379u15 : After 36 379 15 20 :=
  after_end 379 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a379u15)

theorem s36a379u9 : After 36 379 9 26 :=
  after_step 379 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a379u9) s36a379u15

theorem s36a379u4 : After 36 379 4 31 :=
  after_step 379 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a379u4) s36a379u9

theorem s36a379u0 : After 36 379 0 35 :=
  after_step 379 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a379u0) s36a379u4

theorem row36a379n1 : Block 36 379 1 :=
  after_row 379 35 (by decide) s36a379u0

theorem row36a378n2 : Block 36 378 2 :=
  @merge 36 378 1 1 row36a378n1 row36a379n1

theorem row36a377n3 : Block 36 377 3 :=
  @merge 36 377 1 2 row36a377n1 row36a378n2

theorem row36a374n6 : Block 36 374 6 :=
  @merge 36 374 3 3 row36a374n3 row36a377n3

theorem s36a380u15 : After 36 380 15 20 :=
  after_end 380 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a380u15)

theorem s36a380u9 : After 36 380 9 26 :=
  after_step 380 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a380u9) s36a380u15

theorem s36a380u4 : After 36 380 4 31 :=
  after_step 380 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a380u4) s36a380u9

theorem s36a380u0 : After 36 380 0 35 :=
  after_step 380 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a380u0) s36a380u4

theorem row36a380n1 : Block 36 380 1 :=
  after_row 380 35 (by decide) s36a380u0

theorem s36a381u15 : After 36 381 15 20 :=
  after_end 381 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a381u15)

theorem s36a381u9 : After 36 381 9 26 :=
  after_step 381 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a381u9) s36a381u15

theorem s36a381u4 : After 36 381 4 31 :=
  after_step 381 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a381u4) s36a381u9

theorem s36a381u0 : After 36 381 0 35 :=
  after_step 381 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a381u0) s36a381u4

theorem row36a381n1 : Block 36 381 1 :=
  after_row 381 35 (by decide) s36a381u0

theorem s36a382u15 : After 36 382 15 20 :=
  after_end 382 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a382u15)

theorem s36a382u9 : After 36 382 9 26 :=
  after_step 382 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a382u9) s36a382u15

theorem s36a382u4 : After 36 382 4 31 :=
  after_step 382 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a382u4) s36a382u9

theorem s36a382u0 : After 36 382 0 35 :=
  after_step 382 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a382u0) s36a382u4

theorem row36a382n1 : Block 36 382 1 :=
  after_row 382 35 (by decide) s36a382u0

theorem row36a381n2 : Block 36 381 2 :=
  @merge 36 381 1 1 row36a381n1 row36a382n1

theorem row36a380n3 : Block 36 380 3 :=
  @merge 36 380 1 2 row36a380n1 row36a381n2

theorem s36a383u15 : After 36 383 15 20 :=
  after_end 383 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a383u15)

theorem s36a383u9 : After 36 383 9 26 :=
  after_step 383 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a383u9) s36a383u15

theorem s36a383u4 : After 36 383 4 31 :=
  after_step 383 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a383u4) s36a383u9

theorem s36a383u0 : After 36 383 0 35 :=
  after_step 383 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a383u0) s36a383u4

theorem row36a383n1 : Block 36 383 1 :=
  after_row 383 35 (by decide) s36a383u0

theorem s36a384u15 : After 36 384 15 20 :=
  after_end 384 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a384u15)

theorem s36a384u9 : After 36 384 9 26 :=
  after_step 384 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a384u9) s36a384u15

theorem s36a384u4 : After 36 384 4 31 :=
  after_step 384 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a384u4) s36a384u9

theorem s36a384u0 : After 36 384 0 35 :=
  after_step 384 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a384u0) s36a384u4

theorem row36a384n1 : Block 36 384 1 :=
  after_row 384 35 (by decide) s36a384u0

theorem s36a385u15 : After 36 385 15 20 :=
  after_end 385 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a385u15)

theorem s36a385u9 : After 36 385 9 26 :=
  after_step 385 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a385u9) s36a385u15

theorem s36a385u4 : After 36 385 4 31 :=
  after_step 385 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a385u4) s36a385u9

theorem s36a385u0 : After 36 385 0 35 :=
  after_step 385 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a385u0) s36a385u4

theorem row36a385n1 : Block 36 385 1 :=
  after_row 385 35 (by decide) s36a385u0

theorem row36a384n2 : Block 36 384 2 :=
  @merge 36 384 1 1 row36a384n1 row36a385n1

theorem row36a383n3 : Block 36 383 3 :=
  @merge 36 383 1 2 row36a383n1 row36a384n2

theorem row36a380n6 : Block 36 380 6 :=
  @merge 36 380 3 3 row36a380n3 row36a383n3

theorem row36a374n12 : Block 36 374 12 :=
  @merge 36 374 6 6 row36a374n6 row36a380n6

theorem row36a362n24 : Block 36 362 24 :=
  @merge 36 362 12 12 row36a362n12 row36a374n12

theorem s36a386u15 : After 36 386 15 20 :=
  after_end 386 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a386u15)

theorem s36a386u9 : After 36 386 9 26 :=
  after_step 386 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a386u9) s36a386u15

theorem s36a386u4 : After 36 386 4 31 :=
  after_step 386 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a386u4) s36a386u9

theorem s36a386u0 : After 36 386 0 35 :=
  after_step 386 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a386u0) s36a386u4

theorem row36a386n1 : Block 36 386 1 :=
  after_row 386 35 (by decide) s36a386u0

theorem s36a387u15 : After 36 387 15 20 :=
  after_end 387 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a387u15)

theorem s36a387u9 : After 36 387 9 26 :=
  after_step 387 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a387u9) s36a387u15

theorem s36a387u4 : After 36 387 4 31 :=
  after_step 387 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a387u4) s36a387u9

theorem s36a387u0 : After 36 387 0 35 :=
  after_step 387 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a387u0) s36a387u4

theorem row36a387n1 : Block 36 387 1 :=
  after_row 387 35 (by decide) s36a387u0

theorem s36a388u15 : After 36 388 15 20 :=
  after_end 388 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a388u15)

theorem s36a388u9 : After 36 388 9 26 :=
  after_step 388 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a388u9) s36a388u15

theorem s36a388u4 : After 36 388 4 31 :=
  after_step 388 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a388u4) s36a388u9

theorem s36a388u0 : After 36 388 0 35 :=
  after_step 388 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a388u0) s36a388u4

theorem row36a388n1 : Block 36 388 1 :=
  after_row 388 35 (by decide) s36a388u0

theorem row36a387n2 : Block 36 387 2 :=
  @merge 36 387 1 1 row36a387n1 row36a388n1

theorem row36a386n3 : Block 36 386 3 :=
  @merge 36 386 1 2 row36a386n1 row36a387n2

theorem s36a389u15 : After 36 389 15 20 :=
  after_end 389 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a389u15)

theorem s36a389u9 : After 36 389 9 26 :=
  after_step 389 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a389u9) s36a389u15

theorem s36a389u4 : After 36 389 4 31 :=
  after_step 389 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a389u4) s36a389u9

theorem s36a389u0 : After 36 389 0 35 :=
  after_step 389 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a389u0) s36a389u4

theorem row36a389n1 : Block 36 389 1 :=
  after_row 389 35 (by decide) s36a389u0

theorem s36a390u15 : After 36 390 15 20 :=
  after_end 390 15 20 (by decide) (by decide) (Light.liftFew Light.cs36a390u15)

theorem s36a390u9 : After 36 390 9 26 :=
  after_step 390 9 20 5 (by decide) (by decide) (Light.liftEarly Light.cs36a390u9) s36a390u15

theorem s36a390u4 : After 36 390 4 31 :=
  after_step 390 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a390u4) s36a390u9

theorem s36a390u0 : After 36 390 0 35 :=
  after_step 390 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a390u0) s36a390u4

theorem row36a390n1 : Block 36 390 1 :=
  after_row 390 35 (by decide) s36a390u0

theorem s36a391u21 : After 36 391 21 14 :=
  after_end 391 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a391u21)

theorem s36a391u14 : After 36 391 14 21 :=
  after_step 391 14 14 6 (by decide) (by decide) (Light.liftEarly Light.cs36a391u14) s36a391u21

theorem s36a391u9 : After 36 391 9 26 :=
  after_step 391 9 21 4 (by decide) (by decide) (Light.liftEarly Light.cs36a391u9) s36a391u14

theorem s36a391u4 : After 36 391 4 31 :=
  after_step 391 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a391u4) s36a391u9

theorem s36a391u0 : After 36 391 0 35 :=
  after_step 391 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a391u0) s36a391u4

theorem row36a391n1 : Block 36 391 1 :=
  after_row 391 35 (by decide) s36a391u0

theorem row36a390n2 : Block 36 390 2 :=
  @merge 36 390 1 1 row36a390n1 row36a391n1

theorem row36a389n3 : Block 36 389 3 :=
  @merge 36 389 1 2 row36a389n1 row36a390n2

theorem row36a386n6 : Block 36 386 6 :=
  @merge 36 386 3 3 row36a386n3 row36a389n3

theorem s36a392u21 : After 36 392 21 14 :=
  after_end 392 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a392u21)

theorem s36a392u14 : After 36 392 14 21 :=
  after_step 392 14 14 6 (by decide) (by decide) (Light.liftEarly Light.cs36a392u14) s36a392u21

theorem s36a392u9 : After 36 392 9 26 :=
  after_step 392 9 21 4 (by decide) (by decide) (Light.liftEarly Light.cs36a392u9) s36a392u14

theorem s36a392u4 : After 36 392 4 31 :=
  after_step 392 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a392u4) s36a392u9

theorem s36a392u0 : After 36 392 0 35 :=
  after_step 392 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a392u0) s36a392u4

theorem row36a392n1 : Block 36 392 1 :=
  after_row 392 35 (by decide) s36a392u0

theorem s36a393u21 : After 36 393 21 14 :=
  after_end 393 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a393u21)

theorem s36a393u14 : After 36 393 14 21 :=
  after_step 393 14 14 6 (by decide) (by decide) (Light.liftEarly Light.cs36a393u14) s36a393u21

theorem s36a393u9 : After 36 393 9 26 :=
  after_step 393 9 21 4 (by decide) (by decide) (Light.liftEarly Light.cs36a393u9) s36a393u14

theorem s36a393u4 : After 36 393 4 31 :=
  after_step 393 4 26 4 (by decide) (by decide) (Light.liftEarly Light.cs36a393u4) s36a393u9

theorem s36a393u0 : After 36 393 0 35 :=
  after_step 393 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a393u0) s36a393u4

theorem row36a393n1 : Block 36 393 1 :=
  after_row 393 35 (by decide) s36a393u0

theorem s36a394u20 : After 36 394 20 15 :=
  after_end 394 20 15 (by decide) (by decide) (Light.liftFew Light.cs36a394u20)

theorem s36a394u13 : After 36 394 13 22 :=
  after_step 394 13 15 6 (by decide) (by decide) (Light.liftEarly Light.cs36a394u13) s36a394u20

theorem s36a394u8 : After 36 394 8 27 :=
  after_step 394 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a394u8) s36a394u13

theorem s36a394u4 : After 36 394 4 31 :=
  after_step 394 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a394u4) s36a394u8

theorem s36a394u0 : After 36 394 0 35 :=
  after_step 394 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a394u0) s36a394u4

theorem row36a394n1 : Block 36 394 1 :=
  after_row 394 35 (by decide) s36a394u0

theorem row36a393n2 : Block 36 393 2 :=
  @merge 36 393 1 1 row36a393n1 row36a394n1

theorem row36a392n3 : Block 36 392 3 :=
  @merge 36 392 1 2 row36a392n1 row36a393n2

theorem s36a395u20 : After 36 395 20 15 :=
  after_end 395 20 15 (by decide) (by decide) (Light.liftFew Light.cs36a395u20)

theorem s36a395u13 : After 36 395 13 22 :=
  after_step 395 13 15 6 (by decide) (by decide) (Light.liftEarly Light.cs36a395u13) s36a395u20

theorem s36a395u8 : After 36 395 8 27 :=
  after_step 395 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a395u8) s36a395u13

theorem s36a395u4 : After 36 395 4 31 :=
  after_step 395 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a395u4) s36a395u8

theorem s36a395u0 : After 36 395 0 35 :=
  after_step 395 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a395u0) s36a395u4

theorem row36a395n1 : Block 36 395 1 :=
  after_row 395 35 (by decide) s36a395u0

theorem s36a396u19 : After 36 396 19 16 :=
  after_end 396 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a396u19)

theorem s36a396u13 : After 36 396 13 22 :=
  after_step 396 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a396u13) s36a396u19

theorem s36a396u8 : After 36 396 8 27 :=
  after_step 396 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a396u8) s36a396u13

theorem s36a396u4 : After 36 396 4 31 :=
  after_step 396 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a396u4) s36a396u8

theorem s36a396u0 : After 36 396 0 35 :=
  after_step 396 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a396u0) s36a396u4

theorem row36a396n1 : Block 36 396 1 :=
  after_row 396 35 (by decide) s36a396u0

theorem s36a397u19 : After 36 397 19 16 :=
  after_end 397 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a397u19)

theorem s36a397u13 : After 36 397 13 22 :=
  after_step 397 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a397u13) s36a397u19

theorem s36a397u8 : After 36 397 8 27 :=
  after_step 397 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a397u8) s36a397u13

theorem s36a397u4 : After 36 397 4 31 :=
  after_step 397 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a397u4) s36a397u8

theorem s36a397u0 : After 36 397 0 35 :=
  after_step 397 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a397u0) s36a397u4

theorem row36a397n1 : Block 36 397 1 :=
  after_row 397 35 (by decide) s36a397u0

theorem row36a396n2 : Block 36 396 2 :=
  @merge 36 396 1 1 row36a396n1 row36a397n1

theorem row36a395n3 : Block 36 395 3 :=
  @merge 36 395 1 2 row36a395n1 row36a396n2

theorem row36a392n6 : Block 36 392 6 :=
  @merge 36 392 3 3 row36a392n3 row36a395n3

theorem row36a386n12 : Block 36 386 12 :=
  @merge 36 386 6 6 row36a386n6 row36a392n6

theorem s36a398u19 : After 36 398 19 16 :=
  after_end 398 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a398u19)

theorem s36a398u13 : After 36 398 13 22 :=
  after_step 398 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a398u13) s36a398u19

theorem s36a398u8 : After 36 398 8 27 :=
  after_step 398 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a398u8) s36a398u13

theorem s36a398u4 : After 36 398 4 31 :=
  after_step 398 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a398u4) s36a398u8

theorem s36a398u0 : After 36 398 0 35 :=
  after_step 398 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a398u0) s36a398u4

theorem row36a398n1 : Block 36 398 1 :=
  after_row 398 35 (by decide) s36a398u0

theorem s36a399u19 : After 36 399 19 16 :=
  after_end 399 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a399u19)

theorem s36a399u13 : After 36 399 13 22 :=
  after_step 399 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a399u13) s36a399u19

theorem s36a399u8 : After 36 399 8 27 :=
  after_step 399 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a399u8) s36a399u13

theorem s36a399u4 : After 36 399 4 31 :=
  after_step 399 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a399u4) s36a399u8

theorem s36a399u0 : After 36 399 0 35 :=
  after_step 399 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a399u0) s36a399u4

theorem row36a399n1 : Block 36 399 1 :=
  after_row 399 35 (by decide) s36a399u0

theorem s36a400u19 : After 36 400 19 16 :=
  after_end 400 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a400u19)

theorem s36a400u13 : After 36 400 13 22 :=
  after_step 400 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a400u13) s36a400u19

theorem s36a400u8 : After 36 400 8 27 :=
  after_step 400 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a400u8) s36a400u13

theorem s36a400u4 : After 36 400 4 31 :=
  after_step 400 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a400u4) s36a400u8

theorem s36a400u0 : After 36 400 0 35 :=
  after_step 400 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a400u0) s36a400u4

theorem row36a400n1 : Block 36 400 1 :=
  after_row 400 35 (by decide) s36a400u0

theorem row36a399n2 : Block 36 399 2 :=
  @merge 36 399 1 1 row36a399n1 row36a400n1

theorem row36a398n3 : Block 36 398 3 :=
  @merge 36 398 1 2 row36a398n1 row36a399n2

theorem s36a401u19 : After 36 401 19 16 :=
  after_end 401 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a401u19)

theorem s36a401u13 : After 36 401 13 22 :=
  after_step 401 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a401u13) s36a401u19

theorem s36a401u8 : After 36 401 8 27 :=
  after_step 401 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a401u8) s36a401u13

theorem s36a401u4 : After 36 401 4 31 :=
  after_step 401 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a401u4) s36a401u8

theorem s36a401u0 : After 36 401 0 35 :=
  after_step 401 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a401u0) s36a401u4

theorem row36a401n1 : Block 36 401 1 :=
  after_row 401 35 (by decide) s36a401u0

theorem s36a402u19 : After 36 402 19 16 :=
  after_end 402 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a402u19)

theorem s36a402u13 : After 36 402 13 22 :=
  after_step 402 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a402u13) s36a402u19

theorem s36a402u8 : After 36 402 8 27 :=
  after_step 402 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a402u8) s36a402u13

theorem s36a402u4 : After 36 402 4 31 :=
  after_step 402 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a402u4) s36a402u8

theorem s36a402u0 : After 36 402 0 35 :=
  after_step 402 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a402u0) s36a402u4

theorem row36a402n1 : Block 36 402 1 :=
  after_row 402 35 (by decide) s36a402u0

theorem s36a403u19 : After 36 403 19 16 :=
  after_end 403 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a403u19)

theorem s36a403u13 : After 36 403 13 22 :=
  after_step 403 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a403u13) s36a403u19

theorem s36a403u8 : After 36 403 8 27 :=
  after_step 403 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a403u8) s36a403u13

theorem s36a403u4 : After 36 403 4 31 :=
  after_step 403 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a403u4) s36a403u8

theorem s36a403u0 : After 36 403 0 35 :=
  after_step 403 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a403u0) s36a403u4

theorem row36a403n1 : Block 36 403 1 :=
  after_row 403 35 (by decide) s36a403u0

theorem row36a402n2 : Block 36 402 2 :=
  @merge 36 402 1 1 row36a402n1 row36a403n1

theorem row36a401n3 : Block 36 401 3 :=
  @merge 36 401 1 2 row36a401n1 row36a402n2

theorem row36a398n6 : Block 36 398 6 :=
  @merge 36 398 3 3 row36a398n3 row36a401n3

theorem s36a404u19 : After 36 404 19 16 :=
  after_end 404 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a404u19)

theorem s36a404u13 : After 36 404 13 22 :=
  after_step 404 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a404u13) s36a404u19

theorem s36a404u8 : After 36 404 8 27 :=
  after_step 404 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a404u8) s36a404u13

theorem s36a404u4 : After 36 404 4 31 :=
  after_step 404 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a404u4) s36a404u8

theorem s36a404u0 : After 36 404 0 35 :=
  after_step 404 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a404u0) s36a404u4

theorem row36a404n1 : Block 36 404 1 :=
  after_row 404 35 (by decide) s36a404u0

theorem s36a405u19 : After 36 405 19 16 :=
  after_end 405 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a405u19)

theorem s36a405u13 : After 36 405 13 22 :=
  after_step 405 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a405u13) s36a405u19

theorem s36a405u8 : After 36 405 8 27 :=
  after_step 405 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a405u8) s36a405u13

theorem s36a405u4 : After 36 405 4 31 :=
  after_step 405 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a405u4) s36a405u8

theorem s36a405u0 : After 36 405 0 35 :=
  after_step 405 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a405u0) s36a405u4

theorem row36a405n1 : Block 36 405 1 :=
  after_row 405 35 (by decide) s36a405u0

theorem s36a406u19 : After 36 406 19 16 :=
  after_end 406 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a406u19)

theorem s36a406u13 : After 36 406 13 22 :=
  after_step 406 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a406u13) s36a406u19

theorem s36a406u8 : After 36 406 8 27 :=
  after_step 406 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a406u8) s36a406u13

theorem s36a406u4 : After 36 406 4 31 :=
  after_step 406 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a406u4) s36a406u8

theorem s36a406u0 : After 36 406 0 35 :=
  after_step 406 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a406u0) s36a406u4

theorem row36a406n1 : Block 36 406 1 :=
  after_row 406 35 (by decide) s36a406u0

theorem row36a405n2 : Block 36 405 2 :=
  @merge 36 405 1 1 row36a405n1 row36a406n1

theorem row36a404n3 : Block 36 404 3 :=
  @merge 36 404 1 2 row36a404n1 row36a405n2

theorem s36a407u19 : After 36 407 19 16 :=
  after_end 407 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a407u19)

theorem s36a407u13 : After 36 407 13 22 :=
  after_step 407 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a407u13) s36a407u19

theorem s36a407u8 : After 36 407 8 27 :=
  after_step 407 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a407u8) s36a407u13

theorem s36a407u4 : After 36 407 4 31 :=
  after_step 407 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a407u4) s36a407u8

theorem s36a407u0 : After 36 407 0 35 :=
  after_step 407 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a407u0) s36a407u4

theorem row36a407n1 : Block 36 407 1 :=
  after_row 407 35 (by decide) s36a407u0

theorem s36a408u19 : After 36 408 19 16 :=
  after_end 408 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a408u19)

theorem s36a408u13 : After 36 408 13 22 :=
  after_step 408 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a408u13) s36a408u19

theorem s36a408u8 : After 36 408 8 27 :=
  after_step 408 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a408u8) s36a408u13

theorem s36a408u4 : After 36 408 4 31 :=
  after_step 408 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a408u4) s36a408u8

theorem s36a408u0 : After 36 408 0 35 :=
  after_step 408 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a408u0) s36a408u4

theorem row36a408n1 : Block 36 408 1 :=
  after_row 408 35 (by decide) s36a408u0

theorem s36a409u19 : After 36 409 19 16 :=
  after_end 409 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a409u19)

theorem s36a409u13 : After 36 409 13 22 :=
  after_step 409 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a409u13) s36a409u19

theorem s36a409u8 : After 36 409 8 27 :=
  after_step 409 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a409u8) s36a409u13

theorem s36a409u4 : After 36 409 4 31 :=
  after_step 409 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a409u4) s36a409u8

theorem s36a409u0 : After 36 409 0 35 :=
  after_step 409 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a409u0) s36a409u4

theorem row36a409n1 : Block 36 409 1 :=
  after_row 409 35 (by decide) s36a409u0

theorem row36a408n2 : Block 36 408 2 :=
  @merge 36 408 1 1 row36a408n1 row36a409n1

theorem row36a407n3 : Block 36 407 3 :=
  @merge 36 407 1 2 row36a407n1 row36a408n2

theorem row36a404n6 : Block 36 404 6 :=
  @merge 36 404 3 3 row36a404n3 row36a407n3

theorem row36a398n12 : Block 36 398 12 :=
  @merge 36 398 6 6 row36a398n6 row36a404n6

theorem row36a386n24 : Block 36 386 24 :=
  @merge 36 386 12 12 row36a386n12 row36a398n12

theorem s36a410u19 : After 36 410 19 16 :=
  after_end 410 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a410u19)

theorem s36a410u13 : After 36 410 13 22 :=
  after_step 410 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a410u13) s36a410u19

theorem s36a410u8 : After 36 410 8 27 :=
  after_step 410 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a410u8) s36a410u13

theorem s36a410u4 : After 36 410 4 31 :=
  after_step 410 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a410u4) s36a410u8

theorem s36a410u0 : After 36 410 0 35 :=
  after_step 410 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a410u0) s36a410u4

theorem row36a410n1 : Block 36 410 1 :=
  after_row 410 35 (by decide) s36a410u0

theorem s36a411u19 : After 36 411 19 16 :=
  after_end 411 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a411u19)

theorem s36a411u13 : After 36 411 13 22 :=
  after_step 411 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a411u13) s36a411u19

theorem s36a411u8 : After 36 411 8 27 :=
  after_step 411 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a411u8) s36a411u13

theorem s36a411u4 : After 36 411 4 31 :=
  after_step 411 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a411u4) s36a411u8

theorem s36a411u0 : After 36 411 0 35 :=
  after_step 411 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a411u0) s36a411u4

theorem row36a411n1 : Block 36 411 1 :=
  after_row 411 35 (by decide) s36a411u0

theorem s36a412u19 : After 36 412 19 16 :=
  after_end 412 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a412u19)

theorem s36a412u13 : After 36 412 13 22 :=
  after_step 412 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a412u13) s36a412u19

theorem s36a412u8 : After 36 412 8 27 :=
  after_step 412 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a412u8) s36a412u13

theorem s36a412u4 : After 36 412 4 31 :=
  after_step 412 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a412u4) s36a412u8

theorem s36a412u0 : After 36 412 0 35 :=
  after_step 412 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a412u0) s36a412u4

theorem row36a412n1 : Block 36 412 1 :=
  after_row 412 35 (by decide) s36a412u0

theorem row36a411n2 : Block 36 411 2 :=
  @merge 36 411 1 1 row36a411n1 row36a412n1

theorem row36a410n3 : Block 36 410 3 :=
  @merge 36 410 1 2 row36a410n1 row36a411n2

theorem s36a413u19 : After 36 413 19 16 :=
  after_end 413 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a413u19)

theorem s36a413u13 : After 36 413 13 22 :=
  after_step 413 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a413u13) s36a413u19

theorem s36a413u8 : After 36 413 8 27 :=
  after_step 413 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a413u8) s36a413u13

theorem s36a413u4 : After 36 413 4 31 :=
  after_step 413 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a413u4) s36a413u8

theorem s36a413u0 : After 36 413 0 35 :=
  after_step 413 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a413u0) s36a413u4

theorem row36a413n1 : Block 36 413 1 :=
  after_row 413 35 (by decide) s36a413u0

theorem s36a414u19 : After 36 414 19 16 :=
  after_end 414 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a414u19)

theorem s36a414u13 : After 36 414 13 22 :=
  after_step 414 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a414u13) s36a414u19

theorem s36a414u8 : After 36 414 8 27 :=
  after_step 414 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a414u8) s36a414u13

theorem s36a414u4 : After 36 414 4 31 :=
  after_step 414 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a414u4) s36a414u8

theorem s36a414u0 : After 36 414 0 35 :=
  after_step 414 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a414u0) s36a414u4

theorem row36a414n1 : Block 36 414 1 :=
  after_row 414 35 (by decide) s36a414u0

theorem s36a415u19 : After 36 415 19 16 :=
  after_end 415 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a415u19)

theorem s36a415u13 : After 36 415 13 22 :=
  after_step 415 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a415u13) s36a415u19

theorem s36a415u8 : After 36 415 8 27 :=
  after_step 415 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a415u8) s36a415u13

theorem s36a415u4 : After 36 415 4 31 :=
  after_step 415 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a415u4) s36a415u8

theorem s36a415u0 : After 36 415 0 35 :=
  after_step 415 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a415u0) s36a415u4

theorem row36a415n1 : Block 36 415 1 :=
  after_row 415 35 (by decide) s36a415u0

theorem row36a414n2 : Block 36 414 2 :=
  @merge 36 414 1 1 row36a414n1 row36a415n1

theorem row36a413n3 : Block 36 413 3 :=
  @merge 36 413 1 2 row36a413n1 row36a414n2

theorem row36a410n6 : Block 36 410 6 :=
  @merge 36 410 3 3 row36a410n3 row36a413n3

theorem s36a416u19 : After 36 416 19 16 :=
  after_end 416 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a416u19)

theorem s36a416u13 : After 36 416 13 22 :=
  after_step 416 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a416u13) s36a416u19

theorem s36a416u8 : After 36 416 8 27 :=
  after_step 416 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a416u8) s36a416u13

theorem s36a416u4 : After 36 416 4 31 :=
  after_step 416 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a416u4) s36a416u8

theorem s36a416u0 : After 36 416 0 35 :=
  after_step 416 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a416u0) s36a416u4

theorem row36a416n1 : Block 36 416 1 :=
  after_row 416 35 (by decide) s36a416u0

theorem s36a417u19 : After 36 417 19 16 :=
  after_end 417 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a417u19)

theorem s36a417u13 : After 36 417 13 22 :=
  after_step 417 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a417u13) s36a417u19

theorem s36a417u8 : After 36 417 8 27 :=
  after_step 417 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a417u8) s36a417u13

theorem s36a417u4 : After 36 417 4 31 :=
  after_step 417 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a417u4) s36a417u8

theorem s36a417u0 : After 36 417 0 35 :=
  after_step 417 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a417u0) s36a417u4

theorem row36a417n1 : Block 36 417 1 :=
  after_row 417 35 (by decide) s36a417u0

theorem s36a418u19 : After 36 418 19 16 :=
  after_end 418 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a418u19)

theorem s36a418u13 : After 36 418 13 22 :=
  after_step 418 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a418u13) s36a418u19

theorem s36a418u8 : After 36 418 8 27 :=
  after_step 418 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a418u8) s36a418u13

theorem s36a418u4 : After 36 418 4 31 :=
  after_step 418 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a418u4) s36a418u8

theorem s36a418u0 : After 36 418 0 35 :=
  after_step 418 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a418u0) s36a418u4

theorem row36a418n1 : Block 36 418 1 :=
  after_row 418 35 (by decide) s36a418u0

theorem row36a417n2 : Block 36 417 2 :=
  @merge 36 417 1 1 row36a417n1 row36a418n1

theorem row36a416n3 : Block 36 416 3 :=
  @merge 36 416 1 2 row36a416n1 row36a417n2

theorem s36a419u19 : After 36 419 19 16 :=
  after_end 419 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a419u19)

theorem s36a419u13 : After 36 419 13 22 :=
  after_step 419 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a419u13) s36a419u19

theorem s36a419u8 : After 36 419 8 27 :=
  after_step 419 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a419u8) s36a419u13

theorem s36a419u4 : After 36 419 4 31 :=
  after_step 419 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a419u4) s36a419u8

theorem s36a419u0 : After 36 419 0 35 :=
  after_step 419 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a419u0) s36a419u4

theorem row36a419n1 : Block 36 419 1 :=
  after_row 419 35 (by decide) s36a419u0

theorem s36a420u19 : After 36 420 19 16 :=
  after_end 420 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a420u19)

theorem s36a420u13 : After 36 420 13 22 :=
  after_step 420 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a420u13) s36a420u19

theorem s36a420u8 : After 36 420 8 27 :=
  after_step 420 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a420u8) s36a420u13

theorem s36a420u4 : After 36 420 4 31 :=
  after_step 420 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a420u4) s36a420u8

theorem s36a420u0 : After 36 420 0 35 :=
  after_step 420 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a420u0) s36a420u4

theorem row36a420n1 : Block 36 420 1 :=
  after_row 420 35 (by decide) s36a420u0

theorem s36a421u19 : After 36 421 19 16 :=
  after_end 421 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a421u19)

theorem s36a421u13 : After 36 421 13 22 :=
  after_step 421 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a421u13) s36a421u19

theorem s36a421u8 : After 36 421 8 27 :=
  after_step 421 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a421u8) s36a421u13

theorem s36a421u4 : After 36 421 4 31 :=
  after_step 421 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a421u4) s36a421u8

theorem s36a421u0 : After 36 421 0 35 :=
  after_step 421 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a421u0) s36a421u4

theorem row36a421n1 : Block 36 421 1 :=
  after_row 421 35 (by decide) s36a421u0

theorem row36a420n2 : Block 36 420 2 :=
  @merge 36 420 1 1 row36a420n1 row36a421n1

theorem row36a419n3 : Block 36 419 3 :=
  @merge 36 419 1 2 row36a419n1 row36a420n2

theorem row36a416n6 : Block 36 416 6 :=
  @merge 36 416 3 3 row36a416n3 row36a419n3

theorem row36a410n12 : Block 36 410 12 :=
  @merge 36 410 6 6 row36a410n6 row36a416n6

theorem s36a422u19 : After 36 422 19 16 :=
  after_end 422 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a422u19)

theorem s36a422u13 : After 36 422 13 22 :=
  after_step 422 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a422u13) s36a422u19

theorem s36a422u8 : After 36 422 8 27 :=
  after_step 422 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a422u8) s36a422u13

theorem s36a422u4 : After 36 422 4 31 :=
  after_step 422 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a422u4) s36a422u8

theorem s36a422u0 : After 36 422 0 35 :=
  after_step 422 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a422u0) s36a422u4

theorem row36a422n1 : Block 36 422 1 :=
  after_row 422 35 (by decide) s36a422u0

theorem s36a423u19 : After 36 423 19 16 :=
  after_end 423 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a423u19)

theorem s36a423u13 : After 36 423 13 22 :=
  after_step 423 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a423u13) s36a423u19

theorem s36a423u8 : After 36 423 8 27 :=
  after_step 423 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a423u8) s36a423u13

theorem s36a423u4 : After 36 423 4 31 :=
  after_step 423 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a423u4) s36a423u8

theorem s36a423u0 : After 36 423 0 35 :=
  after_step 423 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a423u0) s36a423u4

theorem row36a423n1 : Block 36 423 1 :=
  after_row 423 35 (by decide) s36a423u0

theorem s36a424u19 : After 36 424 19 16 :=
  after_end 424 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a424u19)

theorem s36a424u13 : After 36 424 13 22 :=
  after_step 424 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a424u13) s36a424u19

theorem s36a424u8 : After 36 424 8 27 :=
  after_step 424 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a424u8) s36a424u13

theorem s36a424u4 : After 36 424 4 31 :=
  after_step 424 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a424u4) s36a424u8

theorem s36a424u0 : After 36 424 0 35 :=
  after_step 424 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a424u0) s36a424u4

theorem row36a424n1 : Block 36 424 1 :=
  after_row 424 35 (by decide) s36a424u0

theorem row36a423n2 : Block 36 423 2 :=
  @merge 36 423 1 1 row36a423n1 row36a424n1

theorem row36a422n3 : Block 36 422 3 :=
  @merge 36 422 1 2 row36a422n1 row36a423n2

theorem s36a425u19 : After 36 425 19 16 :=
  after_end 425 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a425u19)

theorem s36a425u13 : After 36 425 13 22 :=
  after_step 425 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a425u13) s36a425u19

theorem s36a425u8 : After 36 425 8 27 :=
  after_step 425 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a425u8) s36a425u13

theorem s36a425u4 : After 36 425 4 31 :=
  after_step 425 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a425u4) s36a425u8

theorem s36a425u0 : After 36 425 0 35 :=
  after_step 425 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a425u0) s36a425u4

theorem row36a425n1 : Block 36 425 1 :=
  after_row 425 35 (by decide) s36a425u0

theorem s36a426u19 : After 36 426 19 16 :=
  after_end 426 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a426u19)

theorem s36a426u13 : After 36 426 13 22 :=
  after_step 426 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a426u13) s36a426u19

theorem s36a426u8 : After 36 426 8 27 :=
  after_step 426 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a426u8) s36a426u13

theorem s36a426u4 : After 36 426 4 31 :=
  after_step 426 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a426u4) s36a426u8

theorem s36a426u0 : After 36 426 0 35 :=
  after_step 426 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a426u0) s36a426u4

theorem row36a426n1 : Block 36 426 1 :=
  after_row 426 35 (by decide) s36a426u0

theorem s36a427u19 : After 36 427 19 16 :=
  after_end 427 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a427u19)

theorem s36a427u13 : After 36 427 13 22 :=
  after_step 427 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a427u13) s36a427u19

theorem s36a427u8 : After 36 427 8 27 :=
  after_step 427 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a427u8) s36a427u13

theorem s36a427u4 : After 36 427 4 31 :=
  after_step 427 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a427u4) s36a427u8

theorem s36a427u0 : After 36 427 0 35 :=
  after_step 427 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a427u0) s36a427u4

theorem row36a427n1 : Block 36 427 1 :=
  after_row 427 35 (by decide) s36a427u0

theorem row36a426n2 : Block 36 426 2 :=
  @merge 36 426 1 1 row36a426n1 row36a427n1

theorem row36a425n3 : Block 36 425 3 :=
  @merge 36 425 1 2 row36a425n1 row36a426n2

theorem row36a422n6 : Block 36 422 6 :=
  @merge 36 422 3 3 row36a422n3 row36a425n3

theorem s36a428u19 : After 36 428 19 16 :=
  after_end 428 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a428u19)

theorem s36a428u13 : After 36 428 13 22 :=
  after_step 428 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a428u13) s36a428u19

theorem s36a428u8 : After 36 428 8 27 :=
  after_step 428 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a428u8) s36a428u13

theorem s36a428u4 : After 36 428 4 31 :=
  after_step 428 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a428u4) s36a428u8

theorem s36a428u0 : After 36 428 0 35 :=
  after_step 428 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a428u0) s36a428u4

theorem row36a428n1 : Block 36 428 1 :=
  after_row 428 35 (by decide) s36a428u0

theorem s36a429u19 : After 36 429 19 16 :=
  after_end 429 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a429u19)

theorem s36a429u13 : After 36 429 13 22 :=
  after_step 429 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a429u13) s36a429u19

theorem s36a429u8 : After 36 429 8 27 :=
  after_step 429 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a429u8) s36a429u13

theorem s36a429u4 : After 36 429 4 31 :=
  after_step 429 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a429u4) s36a429u8

theorem s36a429u0 : After 36 429 0 35 :=
  after_step 429 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a429u0) s36a429u4

theorem row36a429n1 : Block 36 429 1 :=
  after_row 429 35 (by decide) s36a429u0

theorem s36a430u19 : After 36 430 19 16 :=
  after_end 430 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a430u19)

theorem s36a430u13 : After 36 430 13 22 :=
  after_step 430 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a430u13) s36a430u19

theorem s36a430u8 : After 36 430 8 27 :=
  after_step 430 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a430u8) s36a430u13

theorem s36a430u4 : After 36 430 4 31 :=
  after_step 430 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a430u4) s36a430u8

theorem s36a430u0 : After 36 430 0 35 :=
  after_step 430 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a430u0) s36a430u4

theorem row36a430n1 : Block 36 430 1 :=
  after_row 430 35 (by decide) s36a430u0

theorem row36a429n2 : Block 36 429 2 :=
  @merge 36 429 1 1 row36a429n1 row36a430n1

theorem row36a428n3 : Block 36 428 3 :=
  @merge 36 428 1 2 row36a428n1 row36a429n2

theorem s36a431u19 : After 36 431 19 16 :=
  after_end 431 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a431u19)

theorem s36a431u13 : After 36 431 13 22 :=
  after_step 431 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a431u13) s36a431u19

theorem s36a431u8 : After 36 431 8 27 :=
  after_step 431 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a431u8) s36a431u13

theorem s36a431u4 : After 36 431 4 31 :=
  after_step 431 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a431u4) s36a431u8

theorem s36a431u0 : After 36 431 0 35 :=
  after_step 431 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a431u0) s36a431u4

theorem row36a431n1 : Block 36 431 1 :=
  after_row 431 35 (by decide) s36a431u0

theorem s36a432u19 : After 36 432 19 16 :=
  after_end 432 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a432u19)

theorem s36a432u13 : After 36 432 13 22 :=
  after_step 432 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a432u13) s36a432u19

theorem s36a432u8 : After 36 432 8 27 :=
  after_step 432 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a432u8) s36a432u13

theorem s36a432u4 : After 36 432 4 31 :=
  after_step 432 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a432u4) s36a432u8

theorem s36a432u0 : After 36 432 0 35 :=
  after_step 432 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a432u0) s36a432u4

theorem row36a432n1 : Block 36 432 1 :=
  after_row 432 35 (by decide) s36a432u0

theorem s36a433u19 : After 36 433 19 16 :=
  after_end 433 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a433u19)

theorem s36a433u13 : After 36 433 13 22 :=
  after_step 433 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a433u13) s36a433u19

theorem s36a433u8 : After 36 433 8 27 :=
  after_step 433 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a433u8) s36a433u13

theorem s36a433u4 : After 36 433 4 31 :=
  after_step 433 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a433u4) s36a433u8

theorem s36a433u0 : After 36 433 0 35 :=
  after_step 433 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a433u0) s36a433u4

theorem row36a433n1 : Block 36 433 1 :=
  after_row 433 35 (by decide) s36a433u0

theorem row36a432n2 : Block 36 432 2 :=
  @merge 36 432 1 1 row36a432n1 row36a433n1

theorem row36a431n3 : Block 36 431 3 :=
  @merge 36 431 1 2 row36a431n1 row36a432n2

theorem row36a428n6 : Block 36 428 6 :=
  @merge 36 428 3 3 row36a428n3 row36a431n3

theorem row36a422n12 : Block 36 422 12 :=
  @merge 36 422 6 6 row36a422n6 row36a428n6

theorem row36a410n24 : Block 36 410 24 :=
  @merge 36 410 12 12 row36a410n12 row36a422n12

theorem s36a434u19 : After 36 434 19 16 :=
  after_end 434 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a434u19)

theorem s36a434u13 : After 36 434 13 22 :=
  after_step 434 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a434u13) s36a434u19

theorem s36a434u8 : After 36 434 8 27 :=
  after_step 434 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a434u8) s36a434u13

theorem s36a434u4 : After 36 434 4 31 :=
  after_step 434 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a434u4) s36a434u8

theorem s36a434u0 : After 36 434 0 35 :=
  after_step 434 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a434u0) s36a434u4

theorem row36a434n1 : Block 36 434 1 :=
  after_row 434 35 (by decide) s36a434u0

theorem s36a435u19 : After 36 435 19 16 :=
  after_end 435 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a435u19)

theorem s36a435u13 : After 36 435 13 22 :=
  after_step 435 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a435u13) s36a435u19

theorem s36a435u8 : After 36 435 8 27 :=
  after_step 435 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a435u8) s36a435u13

theorem s36a435u4 : After 36 435 4 31 :=
  after_step 435 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a435u4) s36a435u8

theorem s36a435u0 : After 36 435 0 35 :=
  after_step 435 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a435u0) s36a435u4

theorem row36a435n1 : Block 36 435 1 :=
  after_row 435 35 (by decide) s36a435u0

theorem s36a436u19 : After 36 436 19 16 :=
  after_end 436 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a436u19)

theorem s36a436u13 : After 36 436 13 22 :=
  after_step 436 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a436u13) s36a436u19

theorem s36a436u8 : After 36 436 8 27 :=
  after_step 436 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a436u8) s36a436u13

theorem s36a436u4 : After 36 436 4 31 :=
  after_step 436 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a436u4) s36a436u8

theorem s36a436u0 : After 36 436 0 35 :=
  after_step 436 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a436u0) s36a436u4

theorem row36a436n1 : Block 36 436 1 :=
  after_row 436 35 (by decide) s36a436u0

theorem row36a435n2 : Block 36 435 2 :=
  @merge 36 435 1 1 row36a435n1 row36a436n1

theorem row36a434n3 : Block 36 434 3 :=
  @merge 36 434 1 2 row36a434n1 row36a435n2

theorem s36a437u19 : After 36 437 19 16 :=
  after_end 437 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a437u19)

theorem s36a437u13 : After 36 437 13 22 :=
  after_step 437 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a437u13) s36a437u19

theorem s36a437u8 : After 36 437 8 27 :=
  after_step 437 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a437u8) s36a437u13

theorem s36a437u4 : After 36 437 4 31 :=
  after_step 437 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a437u4) s36a437u8

theorem s36a437u0 : After 36 437 0 35 :=
  after_step 437 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a437u0) s36a437u4

theorem row36a437n1 : Block 36 437 1 :=
  after_row 437 35 (by decide) s36a437u0

theorem s36a438u19 : After 36 438 19 16 :=
  after_end 438 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a438u19)

theorem s36a438u13 : After 36 438 13 22 :=
  after_step 438 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a438u13) s36a438u19

theorem s36a438u8 : After 36 438 8 27 :=
  after_step 438 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a438u8) s36a438u13

theorem s36a438u4 : After 36 438 4 31 :=
  after_step 438 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a438u4) s36a438u8

theorem s36a438u0 : After 36 438 0 35 :=
  after_step 438 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a438u0) s36a438u4

theorem row36a438n1 : Block 36 438 1 :=
  after_row 438 35 (by decide) s36a438u0

theorem s36a439u19 : After 36 439 19 16 :=
  after_end 439 19 16 (by decide) (by decide) (Light.liftFew Light.cs36a439u19)

theorem s36a439u13 : After 36 439 13 22 :=
  after_step 439 13 16 5 (by decide) (by decide) (Light.liftEarly Light.cs36a439u13) s36a439u19

theorem s36a439u8 : After 36 439 8 27 :=
  after_step 439 8 22 4 (by decide) (by decide) (Light.liftEarly Light.cs36a439u8) s36a439u13

theorem s36a439u4 : After 36 439 4 31 :=
  after_step 439 4 27 3 (by decide) (by decide) (Light.liftEarly Light.cs36a439u4) s36a439u8

theorem s36a439u0 : After 36 439 0 35 :=
  after_step 439 0 31 3 (by decide) (by decide) (Light.liftEarly Light.cs36a439u0) s36a439u4

theorem row36a439n1 : Block 36 439 1 :=
  after_row 439 35 (by decide) s36a439u0

theorem row36a438n2 : Block 36 438 2 :=
  @merge 36 438 1 1 row36a438n1 row36a439n1

theorem row36a437n3 : Block 36 437 3 :=
  @merge 36 437 1 2 row36a437n1 row36a438n2

theorem row36a434n6 : Block 36 434 6 :=
  @merge 36 434 3 3 row36a434n3 row36a437n3

theorem s36a440u16 : After 36 440 16 19 :=
  after_end 440 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a440u16)

theorem s36a440u11 : After 36 440 11 24 :=
  after_step 440 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a440u11) s36a440u16

theorem s36a440u7 : After 36 440 7 28 :=
  after_step 440 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a440u7) s36a440u11

theorem s36a440u3 : After 36 440 3 32 :=
  after_step 440 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a440u3) s36a440u7

theorem s36a440u0 : After 36 440 0 35 :=
  after_step 440 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a440u0) s36a440u3

theorem row36a440n1 : Block 36 440 1 :=
  after_row 440 35 (by decide) s36a440u0

theorem s36a441u16 : After 36 441 16 19 :=
  after_end 441 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a441u16)

theorem s36a441u11 : After 36 441 11 24 :=
  after_step 441 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a441u11) s36a441u16

theorem s36a441u7 : After 36 441 7 28 :=
  after_step 441 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a441u7) s36a441u11

theorem s36a441u3 : After 36 441 3 32 :=
  after_step 441 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a441u3) s36a441u7

theorem s36a441u0 : After 36 441 0 35 :=
  after_step 441 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a441u0) s36a441u3

theorem row36a441n1 : Block 36 441 1 :=
  after_row 441 35 (by decide) s36a441u0

theorem s36a442u16 : After 36 442 16 19 :=
  after_end 442 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a442u16)

theorem s36a442u11 : After 36 442 11 24 :=
  after_step 442 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a442u11) s36a442u16

theorem s36a442u7 : After 36 442 7 28 :=
  after_step 442 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a442u7) s36a442u11

theorem s36a442u3 : After 36 442 3 32 :=
  after_step 442 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a442u3) s36a442u7

theorem s36a442u0 : After 36 442 0 35 :=
  after_step 442 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a442u0) s36a442u3

theorem row36a442n1 : Block 36 442 1 :=
  after_row 442 35 (by decide) s36a442u0

theorem row36a441n2 : Block 36 441 2 :=
  @merge 36 441 1 1 row36a441n1 row36a442n1

theorem row36a440n3 : Block 36 440 3 :=
  @merge 36 440 1 2 row36a440n1 row36a441n2

theorem s36a443u16 : After 36 443 16 19 :=
  after_end 443 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a443u16)

theorem s36a443u11 : After 36 443 11 24 :=
  after_step 443 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a443u11) s36a443u16

theorem s36a443u7 : After 36 443 7 28 :=
  after_step 443 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a443u7) s36a443u11

theorem s36a443u3 : After 36 443 3 32 :=
  after_step 443 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a443u3) s36a443u7

theorem s36a443u0 : After 36 443 0 35 :=
  after_step 443 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a443u0) s36a443u3

theorem row36a443n1 : Block 36 443 1 :=
  after_row 443 35 (by decide) s36a443u0

theorem s36a444u16 : After 36 444 16 19 :=
  after_end 444 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a444u16)

theorem s36a444u11 : After 36 444 11 24 :=
  after_step 444 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a444u11) s36a444u16

theorem s36a444u7 : After 36 444 7 28 :=
  after_step 444 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a444u7) s36a444u11

theorem s36a444u3 : After 36 444 3 32 :=
  after_step 444 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a444u3) s36a444u7

theorem s36a444u0 : After 36 444 0 35 :=
  after_step 444 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a444u0) s36a444u3

theorem row36a444n1 : Block 36 444 1 :=
  after_row 444 35 (by decide) s36a444u0

theorem s36a445u16 : After 36 445 16 19 :=
  after_end 445 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a445u16)

theorem s36a445u11 : After 36 445 11 24 :=
  after_step 445 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a445u11) s36a445u16

theorem s36a445u7 : After 36 445 7 28 :=
  after_step 445 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a445u7) s36a445u11

theorem s36a445u3 : After 36 445 3 32 :=
  after_step 445 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a445u3) s36a445u7

theorem s36a445u0 : After 36 445 0 35 :=
  after_step 445 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a445u0) s36a445u3

theorem row36a445n1 : Block 36 445 1 :=
  after_row 445 35 (by decide) s36a445u0

theorem row36a444n2 : Block 36 444 2 :=
  @merge 36 444 1 1 row36a444n1 row36a445n1

theorem row36a443n3 : Block 36 443 3 :=
  @merge 36 443 1 2 row36a443n1 row36a444n2

theorem row36a440n6 : Block 36 440 6 :=
  @merge 36 440 3 3 row36a440n3 row36a443n3

theorem row36a434n12 : Block 36 434 12 :=
  @merge 36 434 6 6 row36a434n6 row36a440n6

theorem s36a446u16 : After 36 446 16 19 :=
  after_end 446 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a446u16)

theorem s36a446u11 : After 36 446 11 24 :=
  after_step 446 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a446u11) s36a446u16

theorem s36a446u7 : After 36 446 7 28 :=
  after_step 446 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a446u7) s36a446u11

theorem s36a446u3 : After 36 446 3 32 :=
  after_step 446 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a446u3) s36a446u7

theorem s36a446u0 : After 36 446 0 35 :=
  after_step 446 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a446u0) s36a446u3

theorem row36a446n1 : Block 36 446 1 :=
  after_row 446 35 (by decide) s36a446u0

theorem s36a447u16 : After 36 447 16 19 :=
  after_end 447 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a447u16)

theorem s36a447u11 : After 36 447 11 24 :=
  after_step 447 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a447u11) s36a447u16

theorem s36a447u7 : After 36 447 7 28 :=
  after_step 447 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a447u7) s36a447u11

theorem s36a447u3 : After 36 447 3 32 :=
  after_step 447 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a447u3) s36a447u7

theorem s36a447u0 : After 36 447 0 35 :=
  after_step 447 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a447u0) s36a447u3

theorem row36a447n1 : Block 36 447 1 :=
  after_row 447 35 (by decide) s36a447u0

theorem s36a448u16 : After 36 448 16 19 :=
  after_end 448 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a448u16)

theorem s36a448u11 : After 36 448 11 24 :=
  after_step 448 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a448u11) s36a448u16

theorem s36a448u7 : After 36 448 7 28 :=
  after_step 448 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a448u7) s36a448u11

theorem s36a448u3 : After 36 448 3 32 :=
  after_step 448 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a448u3) s36a448u7

theorem s36a448u0 : After 36 448 0 35 :=
  after_step 448 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a448u0) s36a448u3

theorem row36a448n1 : Block 36 448 1 :=
  after_row 448 35 (by decide) s36a448u0

theorem row36a447n2 : Block 36 447 2 :=
  @merge 36 447 1 1 row36a447n1 row36a448n1

theorem row36a446n3 : Block 36 446 3 :=
  @merge 36 446 1 2 row36a446n1 row36a447n2

theorem s36a449u16 : After 36 449 16 19 :=
  after_end 449 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a449u16)

theorem s36a449u11 : After 36 449 11 24 :=
  after_step 449 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a449u11) s36a449u16

theorem s36a449u7 : After 36 449 7 28 :=
  after_step 449 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a449u7) s36a449u11

theorem s36a449u3 : After 36 449 3 32 :=
  after_step 449 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a449u3) s36a449u7

theorem s36a449u0 : After 36 449 0 35 :=
  after_step 449 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a449u0) s36a449u3

theorem row36a449n1 : Block 36 449 1 :=
  after_row 449 35 (by decide) s36a449u0

theorem s36a450u16 : After 36 450 16 19 :=
  after_end 450 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a450u16)

theorem s36a450u11 : After 36 450 11 24 :=
  after_step 450 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a450u11) s36a450u16

theorem s36a450u7 : After 36 450 7 28 :=
  after_step 450 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a450u7) s36a450u11

theorem s36a450u3 : After 36 450 3 32 :=
  after_step 450 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a450u3) s36a450u7

theorem s36a450u0 : After 36 450 0 35 :=
  after_step 450 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a450u0) s36a450u3

theorem row36a450n1 : Block 36 450 1 :=
  after_row 450 35 (by decide) s36a450u0

theorem s36a451u16 : After 36 451 16 19 :=
  after_end 451 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a451u16)

theorem s36a451u11 : After 36 451 11 24 :=
  after_step 451 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a451u11) s36a451u16

theorem s36a451u7 : After 36 451 7 28 :=
  after_step 451 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a451u7) s36a451u11

theorem s36a451u3 : After 36 451 3 32 :=
  after_step 451 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a451u3) s36a451u7

theorem s36a451u0 : After 36 451 0 35 :=
  after_step 451 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a451u0) s36a451u3

theorem row36a451n1 : Block 36 451 1 :=
  after_row 451 35 (by decide) s36a451u0

theorem row36a450n2 : Block 36 450 2 :=
  @merge 36 450 1 1 row36a450n1 row36a451n1

theorem row36a449n3 : Block 36 449 3 :=
  @merge 36 449 1 2 row36a449n1 row36a450n2

theorem row36a446n6 : Block 36 446 6 :=
  @merge 36 446 3 3 row36a446n3 row36a449n3

theorem s36a452u16 : After 36 452 16 19 :=
  after_end 452 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a452u16)

theorem s36a452u11 : After 36 452 11 24 :=
  after_step 452 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a452u11) s36a452u16

theorem s36a452u7 : After 36 452 7 28 :=
  after_step 452 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a452u7) s36a452u11

theorem s36a452u3 : After 36 452 3 32 :=
  after_step 452 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a452u3) s36a452u7

theorem s36a452u0 : After 36 452 0 35 :=
  after_step 452 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a452u0) s36a452u3

theorem row36a452n1 : Block 36 452 1 :=
  after_row 452 35 (by decide) s36a452u0

theorem s36a453u16 : After 36 453 16 19 :=
  after_end 453 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a453u16)

theorem s36a453u11 : After 36 453 11 24 :=
  after_step 453 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a453u11) s36a453u16

theorem s36a453u7 : After 36 453 7 28 :=
  after_step 453 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a453u7) s36a453u11

theorem s36a453u3 : After 36 453 3 32 :=
  after_step 453 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a453u3) s36a453u7

theorem s36a453u0 : After 36 453 0 35 :=
  after_step 453 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a453u0) s36a453u3

theorem row36a453n1 : Block 36 453 1 :=
  after_row 453 35 (by decide) s36a453u0

theorem s36a454u16 : After 36 454 16 19 :=
  after_end 454 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a454u16)

theorem s36a454u11 : After 36 454 11 24 :=
  after_step 454 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a454u11) s36a454u16

theorem s36a454u7 : After 36 454 7 28 :=
  after_step 454 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a454u7) s36a454u11

theorem s36a454u3 : After 36 454 3 32 :=
  after_step 454 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a454u3) s36a454u7

theorem s36a454u0 : After 36 454 0 35 :=
  after_step 454 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a454u0) s36a454u3

theorem row36a454n1 : Block 36 454 1 :=
  after_row 454 35 (by decide) s36a454u0

theorem row36a453n2 : Block 36 453 2 :=
  @merge 36 453 1 1 row36a453n1 row36a454n1

theorem row36a452n3 : Block 36 452 3 :=
  @merge 36 452 1 2 row36a452n1 row36a453n2

theorem s36a455u16 : After 36 455 16 19 :=
  after_end 455 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a455u16)

theorem s36a455u11 : After 36 455 11 24 :=
  after_step 455 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a455u11) s36a455u16

theorem s36a455u7 : After 36 455 7 28 :=
  after_step 455 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a455u7) s36a455u11

theorem s36a455u3 : After 36 455 3 32 :=
  after_step 455 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a455u3) s36a455u7

theorem s36a455u0 : After 36 455 0 35 :=
  after_step 455 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a455u0) s36a455u3

theorem row36a455n1 : Block 36 455 1 :=
  after_row 455 35 (by decide) s36a455u0

theorem s36a456u16 : After 36 456 16 19 :=
  after_end 456 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a456u16)

theorem s36a456u11 : After 36 456 11 24 :=
  after_step 456 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a456u11) s36a456u16

theorem s36a456u7 : After 36 456 7 28 :=
  after_step 456 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a456u7) s36a456u11

theorem s36a456u3 : After 36 456 3 32 :=
  after_step 456 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a456u3) s36a456u7

theorem s36a456u0 : After 36 456 0 35 :=
  after_step 456 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a456u0) s36a456u3

theorem row36a456n1 : Block 36 456 1 :=
  after_row 456 35 (by decide) s36a456u0

theorem s36a457u16 : After 36 457 16 19 :=
  after_end 457 16 19 (by decide) (by decide) (Light.liftFew Light.cs36a457u16)

theorem s36a457u11 : After 36 457 11 24 :=
  after_step 457 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a457u11) s36a457u16

theorem s36a457u7 : After 36 457 7 28 :=
  after_step 457 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a457u7) s36a457u11

theorem s36a457u3 : After 36 457 3 32 :=
  after_step 457 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a457u3) s36a457u7

theorem s36a457u0 : After 36 457 0 35 :=
  after_step 457 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a457u0) s36a457u3

theorem row36a457n1 : Block 36 457 1 :=
  after_row 457 35 (by decide) s36a457u0

theorem row36a456n2 : Block 36 456 2 :=
  @merge 36 456 1 1 row36a456n1 row36a457n1

theorem row36a455n3 : Block 36 455 3 :=
  @merge 36 455 1 2 row36a455n1 row36a456n2

theorem row36a452n6 : Block 36 452 6 :=
  @merge 36 452 3 3 row36a452n3 row36a455n3

theorem row36a446n12 : Block 36 446 12 :=
  @merge 36 446 6 6 row36a446n6 row36a452n6

theorem row36a434n24 : Block 36 434 24 :=
  @merge 36 434 12 12 row36a434n12 row36a446n12

theorem s36a458u23 : After 36 458 23 12 :=
  after_end 458 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a458u23)

theorem s36a458u16 : After 36 458 16 19 :=
  after_step 458 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a458u16) s36a458u23

theorem s36a458u11 : After 36 458 11 24 :=
  after_step 458 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a458u11) s36a458u16

theorem s36a458u7 : After 36 458 7 28 :=
  after_step 458 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a458u7) s36a458u11

theorem s36a458u3 : After 36 458 3 32 :=
  after_step 458 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a458u3) s36a458u7

theorem s36a458u0 : After 36 458 0 35 :=
  after_step 458 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a458u0) s36a458u3

theorem row36a458n1 : Block 36 458 1 :=
  after_row 458 35 (by decide) s36a458u0

theorem s36a459u23 : After 36 459 23 12 :=
  after_end 459 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a459u23)

theorem s36a459u16 : After 36 459 16 19 :=
  after_step 459 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a459u16) s36a459u23

theorem s36a459u11 : After 36 459 11 24 :=
  after_step 459 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a459u11) s36a459u16

theorem s36a459u7 : After 36 459 7 28 :=
  after_step 459 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a459u7) s36a459u11

theorem s36a459u3 : After 36 459 3 32 :=
  after_step 459 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a459u3) s36a459u7

theorem s36a459u0 : After 36 459 0 35 :=
  after_step 459 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a459u0) s36a459u3

theorem row36a459n1 : Block 36 459 1 :=
  after_row 459 35 (by decide) s36a459u0

theorem s36a460u23 : After 36 460 23 12 :=
  after_end 460 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a460u23)

theorem s36a460u16 : After 36 460 16 19 :=
  after_step 460 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a460u16) s36a460u23

theorem s36a460u11 : After 36 460 11 24 :=
  after_step 460 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a460u11) s36a460u16

theorem s36a460u7 : After 36 460 7 28 :=
  after_step 460 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a460u7) s36a460u11

theorem s36a460u3 : After 36 460 3 32 :=
  after_step 460 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a460u3) s36a460u7

theorem s36a460u0 : After 36 460 0 35 :=
  after_step 460 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a460u0) s36a460u3

theorem row36a460n1 : Block 36 460 1 :=
  after_row 460 35 (by decide) s36a460u0

theorem row36a459n2 : Block 36 459 2 :=
  @merge 36 459 1 1 row36a459n1 row36a460n1

theorem row36a458n3 : Block 36 458 3 :=
  @merge 36 458 1 2 row36a458n1 row36a459n2

theorem s36a461u23 : After 36 461 23 12 :=
  after_end 461 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a461u23)

theorem s36a461u16 : After 36 461 16 19 :=
  after_step 461 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a461u16) s36a461u23

theorem s36a461u11 : After 36 461 11 24 :=
  after_step 461 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a461u11) s36a461u16

theorem s36a461u7 : After 36 461 7 28 :=
  after_step 461 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a461u7) s36a461u11

theorem s36a461u3 : After 36 461 3 32 :=
  after_step 461 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a461u3) s36a461u7

theorem s36a461u0 : After 36 461 0 35 :=
  after_step 461 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a461u0) s36a461u3

theorem row36a461n1 : Block 36 461 1 :=
  after_row 461 35 (by decide) s36a461u0

theorem s36a462u23 : After 36 462 23 12 :=
  after_end 462 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a462u23)

theorem s36a462u16 : After 36 462 16 19 :=
  after_step 462 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a462u16) s36a462u23

theorem s36a462u11 : After 36 462 11 24 :=
  after_step 462 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a462u11) s36a462u16

theorem s36a462u7 : After 36 462 7 28 :=
  after_step 462 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a462u7) s36a462u11

theorem s36a462u3 : After 36 462 3 32 :=
  after_step 462 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a462u3) s36a462u7

theorem s36a462u0 : After 36 462 0 35 :=
  after_step 462 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a462u0) s36a462u3

theorem row36a462n1 : Block 36 462 1 :=
  after_row 462 35 (by decide) s36a462u0

theorem s36a463u23 : After 36 463 23 12 :=
  after_end 463 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a463u23)

theorem s36a463u16 : After 36 463 16 19 :=
  after_step 463 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a463u16) s36a463u23

theorem s36a463u11 : After 36 463 11 24 :=
  after_step 463 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a463u11) s36a463u16

theorem s36a463u7 : After 36 463 7 28 :=
  after_step 463 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a463u7) s36a463u11

theorem s36a463u3 : After 36 463 3 32 :=
  after_step 463 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a463u3) s36a463u7

theorem s36a463u0 : After 36 463 0 35 :=
  after_step 463 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a463u0) s36a463u3

theorem row36a463n1 : Block 36 463 1 :=
  after_row 463 35 (by decide) s36a463u0

theorem row36a462n2 : Block 36 462 2 :=
  @merge 36 462 1 1 row36a462n1 row36a463n1

theorem row36a461n3 : Block 36 461 3 :=
  @merge 36 461 1 2 row36a461n1 row36a462n2

theorem row36a458n6 : Block 36 458 6 :=
  @merge 36 458 3 3 row36a458n3 row36a461n3

theorem s36a464u23 : After 36 464 23 12 :=
  after_end 464 23 12 (by decide) (by decide) (Light.liftFew Light.cs36a464u23)

theorem s36a464u16 : After 36 464 16 19 :=
  after_step 464 16 12 6 (by decide) (by decide) (Light.liftEarly Light.cs36a464u16) s36a464u23

theorem s36a464u11 : After 36 464 11 24 :=
  after_step 464 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a464u11) s36a464u16

theorem s36a464u7 : After 36 464 7 28 :=
  after_step 464 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a464u7) s36a464u11

theorem s36a464u3 : After 36 464 3 32 :=
  after_step 464 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a464u3) s36a464u7

theorem s36a464u0 : After 36 464 0 35 :=
  after_step 464 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a464u0) s36a464u3

theorem row36a464n1 : Block 36 464 1 :=
  after_row 464 35 (by decide) s36a464u0

theorem s36a465u22 : After 36 465 22 13 :=
  after_end 465 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a465u22)

theorem s36a465u16 : After 36 465 16 19 :=
  after_step 465 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a465u16) s36a465u22

theorem s36a465u11 : After 36 465 11 24 :=
  after_step 465 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a465u11) s36a465u16

theorem s36a465u7 : After 36 465 7 28 :=
  after_step 465 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a465u7) s36a465u11

theorem s36a465u3 : After 36 465 3 32 :=
  after_step 465 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a465u3) s36a465u7

theorem s36a465u0 : After 36 465 0 35 :=
  after_step 465 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a465u0) s36a465u3

theorem row36a465n1 : Block 36 465 1 :=
  after_row 465 35 (by decide) s36a465u0

theorem s36a466u22 : After 36 466 22 13 :=
  after_end 466 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a466u22)

theorem s36a466u16 : After 36 466 16 19 :=
  after_step 466 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a466u16) s36a466u22

theorem s36a466u11 : After 36 466 11 24 :=
  after_step 466 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a466u11) s36a466u16

theorem s36a466u7 : After 36 466 7 28 :=
  after_step 466 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a466u7) s36a466u11

theorem s36a466u3 : After 36 466 3 32 :=
  after_step 466 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a466u3) s36a466u7

theorem s36a466u0 : After 36 466 0 35 :=
  after_step 466 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a466u0) s36a466u3

theorem row36a466n1 : Block 36 466 1 :=
  after_row 466 35 (by decide) s36a466u0

theorem row36a465n2 : Block 36 465 2 :=
  @merge 36 465 1 1 row36a465n1 row36a466n1

theorem row36a464n3 : Block 36 464 3 :=
  @merge 36 464 1 2 row36a464n1 row36a465n2

theorem s36a467u22 : After 36 467 22 13 :=
  after_end 467 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a467u22)

theorem s36a467u16 : After 36 467 16 19 :=
  after_step 467 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a467u16) s36a467u22

theorem s36a467u11 : After 36 467 11 24 :=
  after_step 467 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a467u11) s36a467u16

theorem s36a467u7 : After 36 467 7 28 :=
  after_step 467 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a467u7) s36a467u11

theorem s36a467u3 : After 36 467 3 32 :=
  after_step 467 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a467u3) s36a467u7

theorem s36a467u0 : After 36 467 0 35 :=
  after_step 467 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a467u0) s36a467u3

theorem row36a467n1 : Block 36 467 1 :=
  after_row 467 35 (by decide) s36a467u0

theorem s36a468u22 : After 36 468 22 13 :=
  after_end 468 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a468u22)

theorem s36a468u16 : After 36 468 16 19 :=
  after_step 468 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a468u16) s36a468u22

theorem s36a468u11 : After 36 468 11 24 :=
  after_step 468 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a468u11) s36a468u16

theorem s36a468u7 : After 36 468 7 28 :=
  after_step 468 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a468u7) s36a468u11

theorem s36a468u3 : After 36 468 3 32 :=
  after_step 468 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a468u3) s36a468u7

theorem s36a468u0 : After 36 468 0 35 :=
  after_step 468 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a468u0) s36a468u3

theorem row36a468n1 : Block 36 468 1 :=
  after_row 468 35 (by decide) s36a468u0

theorem s36a469u22 : After 36 469 22 13 :=
  after_end 469 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a469u22)

theorem s36a469u16 : After 36 469 16 19 :=
  after_step 469 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a469u16) s36a469u22

theorem s36a469u11 : After 36 469 11 24 :=
  after_step 469 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a469u11) s36a469u16

theorem s36a469u7 : After 36 469 7 28 :=
  after_step 469 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a469u7) s36a469u11

theorem s36a469u3 : After 36 469 3 32 :=
  after_step 469 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a469u3) s36a469u7

theorem s36a469u0 : After 36 469 0 35 :=
  after_step 469 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a469u0) s36a469u3

theorem row36a469n1 : Block 36 469 1 :=
  after_row 469 35 (by decide) s36a469u0

theorem row36a468n2 : Block 36 468 2 :=
  @merge 36 468 1 1 row36a468n1 row36a469n1

theorem row36a467n3 : Block 36 467 3 :=
  @merge 36 467 1 2 row36a467n1 row36a468n2

theorem row36a464n6 : Block 36 464 6 :=
  @merge 36 464 3 3 row36a464n3 row36a467n3

theorem row36a458n12 : Block 36 458 12 :=
  @merge 36 458 6 6 row36a458n6 row36a464n6

theorem s36a470u22 : After 36 470 22 13 :=
  after_end 470 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a470u22)

theorem s36a470u16 : After 36 470 16 19 :=
  after_step 470 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a470u16) s36a470u22

theorem s36a470u11 : After 36 470 11 24 :=
  after_step 470 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a470u11) s36a470u16

theorem s36a470u7 : After 36 470 7 28 :=
  after_step 470 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a470u7) s36a470u11

theorem s36a470u3 : After 36 470 3 32 :=
  after_step 470 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a470u3) s36a470u7

theorem s36a470u0 : After 36 470 0 35 :=
  after_step 470 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a470u0) s36a470u3

theorem row36a470n1 : Block 36 470 1 :=
  after_row 470 35 (by decide) s36a470u0

theorem s36a471u22 : After 36 471 22 13 :=
  after_end 471 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a471u22)

theorem s36a471u16 : After 36 471 16 19 :=
  after_step 471 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a471u16) s36a471u22

theorem s36a471u11 : After 36 471 11 24 :=
  after_step 471 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a471u11) s36a471u16

theorem s36a471u7 : After 36 471 7 28 :=
  after_step 471 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a471u7) s36a471u11

theorem s36a471u3 : After 36 471 3 32 :=
  after_step 471 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a471u3) s36a471u7

theorem s36a471u0 : After 36 471 0 35 :=
  after_step 471 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a471u0) s36a471u3

theorem row36a471n1 : Block 36 471 1 :=
  after_row 471 35 (by decide) s36a471u0

theorem s36a472u22 : After 36 472 22 13 :=
  after_end 472 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a472u22)

theorem s36a472u16 : After 36 472 16 19 :=
  after_step 472 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a472u16) s36a472u22

theorem s36a472u11 : After 36 472 11 24 :=
  after_step 472 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a472u11) s36a472u16

theorem s36a472u7 : After 36 472 7 28 :=
  after_step 472 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a472u7) s36a472u11

theorem s36a472u3 : After 36 472 3 32 :=
  after_step 472 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a472u3) s36a472u7

theorem s36a472u0 : After 36 472 0 35 :=
  after_step 472 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a472u0) s36a472u3

theorem row36a472n1 : Block 36 472 1 :=
  after_row 472 35 (by decide) s36a472u0

theorem row36a471n2 : Block 36 471 2 :=
  @merge 36 471 1 1 row36a471n1 row36a472n1

theorem row36a470n3 : Block 36 470 3 :=
  @merge 36 470 1 2 row36a470n1 row36a471n2

theorem s36a473u22 : After 36 473 22 13 :=
  after_end 473 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a473u22)

theorem s36a473u16 : After 36 473 16 19 :=
  after_step 473 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a473u16) s36a473u22

theorem s36a473u11 : After 36 473 11 24 :=
  after_step 473 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a473u11) s36a473u16

theorem s36a473u7 : After 36 473 7 28 :=
  after_step 473 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a473u7) s36a473u11

theorem s36a473u3 : After 36 473 3 32 :=
  after_step 473 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a473u3) s36a473u7

theorem s36a473u0 : After 36 473 0 35 :=
  after_step 473 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a473u0) s36a473u3

theorem row36a473n1 : Block 36 473 1 :=
  after_row 473 35 (by decide) s36a473u0

theorem s36a474u22 : After 36 474 22 13 :=
  after_end 474 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a474u22)

theorem s36a474u16 : After 36 474 16 19 :=
  after_step 474 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a474u16) s36a474u22

theorem s36a474u11 : After 36 474 11 24 :=
  after_step 474 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a474u11) s36a474u16

theorem s36a474u7 : After 36 474 7 28 :=
  after_step 474 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a474u7) s36a474u11

theorem s36a474u3 : After 36 474 3 32 :=
  after_step 474 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a474u3) s36a474u7

theorem s36a474u0 : After 36 474 0 35 :=
  after_step 474 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a474u0) s36a474u3

theorem row36a474n1 : Block 36 474 1 :=
  after_row 474 35 (by decide) s36a474u0

theorem s36a475u22 : After 36 475 22 13 :=
  after_end 475 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a475u22)

theorem s36a475u16 : After 36 475 16 19 :=
  after_step 475 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a475u16) s36a475u22

theorem s36a475u11 : After 36 475 11 24 :=
  after_step 475 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a475u11) s36a475u16

theorem s36a475u7 : After 36 475 7 28 :=
  after_step 475 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a475u7) s36a475u11

theorem s36a475u3 : After 36 475 3 32 :=
  after_step 475 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a475u3) s36a475u7

theorem s36a475u0 : After 36 475 0 35 :=
  after_step 475 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a475u0) s36a475u3

theorem row36a475n1 : Block 36 475 1 :=
  after_row 475 35 (by decide) s36a475u0

theorem row36a474n2 : Block 36 474 2 :=
  @merge 36 474 1 1 row36a474n1 row36a475n1

theorem row36a473n3 : Block 36 473 3 :=
  @merge 36 473 1 2 row36a473n1 row36a474n2

theorem row36a470n6 : Block 36 470 6 :=
  @merge 36 470 3 3 row36a470n3 row36a473n3

theorem s36a476u22 : After 36 476 22 13 :=
  after_end 476 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a476u22)

theorem s36a476u16 : After 36 476 16 19 :=
  after_step 476 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a476u16) s36a476u22

theorem s36a476u11 : After 36 476 11 24 :=
  after_step 476 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a476u11) s36a476u16

theorem s36a476u7 : After 36 476 7 28 :=
  after_step 476 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a476u7) s36a476u11

theorem s36a476u3 : After 36 476 3 32 :=
  after_step 476 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a476u3) s36a476u7

theorem s36a476u0 : After 36 476 0 35 :=
  after_step 476 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a476u0) s36a476u3

theorem row36a476n1 : Block 36 476 1 :=
  after_row 476 35 (by decide) s36a476u0

theorem s36a477u22 : After 36 477 22 13 :=
  after_end 477 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a477u22)

theorem s36a477u16 : After 36 477 16 19 :=
  after_step 477 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a477u16) s36a477u22

theorem s36a477u11 : After 36 477 11 24 :=
  after_step 477 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a477u11) s36a477u16

theorem s36a477u7 : After 36 477 7 28 :=
  after_step 477 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a477u7) s36a477u11

theorem s36a477u3 : After 36 477 3 32 :=
  after_step 477 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a477u3) s36a477u7

theorem s36a477u0 : After 36 477 0 35 :=
  after_step 477 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a477u0) s36a477u3

theorem row36a477n1 : Block 36 477 1 :=
  after_row 477 35 (by decide) s36a477u0

theorem s36a478u22 : After 36 478 22 13 :=
  after_end 478 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a478u22)

theorem s36a478u16 : After 36 478 16 19 :=
  after_step 478 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a478u16) s36a478u22

theorem s36a478u11 : After 36 478 11 24 :=
  after_step 478 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a478u11) s36a478u16

theorem s36a478u7 : After 36 478 7 28 :=
  after_step 478 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a478u7) s36a478u11

theorem s36a478u3 : After 36 478 3 32 :=
  after_step 478 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a478u3) s36a478u7

theorem s36a478u0 : After 36 478 0 35 :=
  after_step 478 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a478u0) s36a478u3

theorem row36a478n1 : Block 36 478 1 :=
  after_row 478 35 (by decide) s36a478u0

theorem row36a477n2 : Block 36 477 2 :=
  @merge 36 477 1 1 row36a477n1 row36a478n1

theorem row36a476n3 : Block 36 476 3 :=
  @merge 36 476 1 2 row36a476n1 row36a477n2

theorem s36a479u22 : After 36 479 22 13 :=
  after_end 479 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a479u22)

theorem s36a479u16 : After 36 479 16 19 :=
  after_step 479 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a479u16) s36a479u22

theorem s36a479u11 : After 36 479 11 24 :=
  after_step 479 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a479u11) s36a479u16

theorem s36a479u7 : After 36 479 7 28 :=
  after_step 479 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a479u7) s36a479u11

theorem s36a479u3 : After 36 479 3 32 :=
  after_step 479 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a479u3) s36a479u7

theorem s36a479u0 : After 36 479 0 35 :=
  after_step 479 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a479u0) s36a479u3

theorem row36a479n1 : Block 36 479 1 :=
  after_row 479 35 (by decide) s36a479u0

theorem s36a480u22 : After 36 480 22 13 :=
  after_end 480 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a480u22)

theorem s36a480u16 : After 36 480 16 19 :=
  after_step 480 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a480u16) s36a480u22

theorem s36a480u11 : After 36 480 11 24 :=
  after_step 480 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a480u11) s36a480u16

theorem s36a480u7 : After 36 480 7 28 :=
  after_step 480 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a480u7) s36a480u11

theorem s36a480u3 : After 36 480 3 32 :=
  after_step 480 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a480u3) s36a480u7

theorem s36a480u0 : After 36 480 0 35 :=
  after_step 480 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a480u0) s36a480u3

theorem row36a480n1 : Block 36 480 1 :=
  after_row 480 35 (by decide) s36a480u0

theorem s36a481u22 : After 36 481 22 13 :=
  after_end 481 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a481u22)

theorem s36a481u16 : After 36 481 16 19 :=
  after_step 481 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a481u16) s36a481u22

theorem s36a481u11 : After 36 481 11 24 :=
  after_step 481 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a481u11) s36a481u16

theorem s36a481u7 : After 36 481 7 28 :=
  after_step 481 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a481u7) s36a481u11

theorem s36a481u3 : After 36 481 3 32 :=
  after_step 481 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a481u3) s36a481u7

theorem s36a481u0 : After 36 481 0 35 :=
  after_step 481 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a481u0) s36a481u3

theorem row36a481n1 : Block 36 481 1 :=
  after_row 481 35 (by decide) s36a481u0

theorem row36a480n2 : Block 36 480 2 :=
  @merge 36 480 1 1 row36a480n1 row36a481n1

theorem row36a479n3 : Block 36 479 3 :=
  @merge 36 479 1 2 row36a479n1 row36a480n2

theorem row36a476n6 : Block 36 476 6 :=
  @merge 36 476 3 3 row36a476n3 row36a479n3

theorem row36a470n12 : Block 36 470 12 :=
  @merge 36 470 6 6 row36a470n6 row36a476n6

theorem row36a458n24 : Block 36 458 24 :=
  @merge 36 458 12 12 row36a458n12 row36a470n12

theorem s36a482u22 : After 36 482 22 13 :=
  after_end 482 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a482u22)

theorem s36a482u16 : After 36 482 16 19 :=
  after_step 482 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a482u16) s36a482u22

theorem s36a482u11 : After 36 482 11 24 :=
  after_step 482 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a482u11) s36a482u16

theorem s36a482u7 : After 36 482 7 28 :=
  after_step 482 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a482u7) s36a482u11

theorem s36a482u3 : After 36 482 3 32 :=
  after_step 482 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a482u3) s36a482u7

theorem s36a482u0 : After 36 482 0 35 :=
  after_step 482 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a482u0) s36a482u3

theorem row36a482n1 : Block 36 482 1 :=
  after_row 482 35 (by decide) s36a482u0

theorem s36a483u22 : After 36 483 22 13 :=
  after_end 483 22 13 (by decide) (by decide) (Light.liftFew Light.cs36a483u22)

theorem s36a483u16 : After 36 483 16 19 :=
  after_step 483 16 13 5 (by decide) (by decide) (Light.liftEarly Light.cs36a483u16) s36a483u22

theorem s36a483u11 : After 36 483 11 24 :=
  after_step 483 11 19 4 (by decide) (by decide) (Light.liftEarly Light.cs36a483u11) s36a483u16

theorem s36a483u7 : After 36 483 7 28 :=
  after_step 483 7 24 3 (by decide) (by decide) (Light.liftEarly Light.cs36a483u7) s36a483u11

theorem s36a483u3 : After 36 483 3 32 :=
  after_step 483 3 28 3 (by decide) (by decide) (Light.liftEarly Light.cs36a483u3) s36a483u7

theorem s36a483u0 : After 36 483 0 35 :=
  after_step 483 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a483u0) s36a483u3

theorem row36a483n1 : Block 36 483 1 :=
  after_row 483 35 (by decide) s36a483u0

theorem row36a482n2 : Block 36 482 2 :=
  @merge 36 482 1 1 row36a482n1 row36a483n1

theorem s36a484u21 : After 36 484 21 14 :=
  after_end 484 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a484u21)

theorem s36a484u15 : After 36 484 15 20 :=
  after_step 484 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a484u15) s36a484u21

theorem s36a484u10 : After 36 484 10 25 :=
  after_step 484 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a484u10) s36a484u15

theorem s36a484u6 : After 36 484 6 29 :=
  after_step 484 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a484u6) s36a484u10

theorem s36a484u3 : After 36 484 3 32 :=
  after_step 484 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a484u3) s36a484u6

theorem s36a484u0 : After 36 484 0 35 :=
  after_step 484 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a484u0) s36a484u3

theorem row36a484n1 : Block 36 484 1 :=
  after_row 484 35 (by decide) s36a484u0

theorem s36a485u21 : After 36 485 21 14 :=
  after_end 485 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a485u21)

theorem s36a485u15 : After 36 485 15 20 :=
  after_step 485 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a485u15) s36a485u21

theorem s36a485u10 : After 36 485 10 25 :=
  after_step 485 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a485u10) s36a485u15

theorem s36a485u6 : After 36 485 6 29 :=
  after_step 485 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a485u6) s36a485u10

theorem s36a485u3 : After 36 485 3 32 :=
  after_step 485 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a485u3) s36a485u6

theorem s36a485u0 : After 36 485 0 35 :=
  after_step 485 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a485u0) s36a485u3

theorem row36a485n1 : Block 36 485 1 :=
  after_row 485 35 (by decide) s36a485u0

theorem row36a484n2 : Block 36 484 2 :=
  @merge 36 484 1 1 row36a484n1 row36a485n1

theorem row36a482n4 : Block 36 482 4 :=
  @merge 36 482 2 2 row36a482n2 row36a484n2

theorem s36a486u21 : After 36 486 21 14 :=
  after_end 486 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a486u21)

theorem s36a486u15 : After 36 486 15 20 :=
  after_step 486 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a486u15) s36a486u21

theorem s36a486u10 : After 36 486 10 25 :=
  after_step 486 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a486u10) s36a486u15

theorem s36a486u6 : After 36 486 6 29 :=
  after_step 486 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a486u6) s36a486u10

theorem s36a486u3 : After 36 486 3 32 :=
  after_step 486 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a486u3) s36a486u6

theorem s36a486u0 : After 36 486 0 35 :=
  after_step 486 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a486u0) s36a486u3

theorem row36a486n1 : Block 36 486 1 :=
  after_row 486 35 (by decide) s36a486u0

theorem s36a487u21 : After 36 487 21 14 :=
  after_end 487 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a487u21)

theorem s36a487u15 : After 36 487 15 20 :=
  after_step 487 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a487u15) s36a487u21

theorem s36a487u10 : After 36 487 10 25 :=
  after_step 487 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a487u10) s36a487u15

theorem s36a487u6 : After 36 487 6 29 :=
  after_step 487 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a487u6) s36a487u10

theorem s36a487u3 : After 36 487 3 32 :=
  after_step 487 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a487u3) s36a487u6

theorem s36a487u0 : After 36 487 0 35 :=
  after_step 487 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a487u0) s36a487u3

theorem row36a487n1 : Block 36 487 1 :=
  after_row 487 35 (by decide) s36a487u0

theorem row36a486n2 : Block 36 486 2 :=
  @merge 36 486 1 1 row36a486n1 row36a487n1

theorem s36a488u21 : After 36 488 21 14 :=
  after_end 488 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a488u21)

theorem s36a488u15 : After 36 488 15 20 :=
  after_step 488 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a488u15) s36a488u21

theorem s36a488u10 : After 36 488 10 25 :=
  after_step 488 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a488u10) s36a488u15

theorem s36a488u6 : After 36 488 6 29 :=
  after_step 488 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a488u6) s36a488u10

theorem s36a488u3 : After 36 488 3 32 :=
  after_step 488 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a488u3) s36a488u6

theorem s36a488u0 : After 36 488 0 35 :=
  after_step 488 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a488u0) s36a488u3

theorem row36a488n1 : Block 36 488 1 :=
  after_row 488 35 (by decide) s36a488u0

theorem s36a489u21 : After 36 489 21 14 :=
  after_end 489 21 14 (by decide) (by decide) (Light.liftFew Light.cs36a489u21)

theorem s36a489u15 : After 36 489 15 20 :=
  after_step 489 15 14 5 (by decide) (by decide) (Light.liftEarly Light.cs36a489u15) s36a489u21

theorem s36a489u10 : After 36 489 10 25 :=
  after_step 489 10 20 4 (by decide) (by decide) (Light.liftEarly Light.cs36a489u10) s36a489u15

theorem s36a489u6 : After 36 489 6 29 :=
  after_step 489 6 25 3 (by decide) (by decide) (Light.liftEarly Light.cs36a489u6) s36a489u10

theorem s36a489u3 : After 36 489 3 32 :=
  after_step 489 3 29 2 (by decide) (by decide) (Light.liftEarly Light.cs36a489u3) s36a489u6

theorem s36a489u0 : After 36 489 0 35 :=
  after_step 489 0 32 2 (by decide) (by decide) (Light.liftEarly Light.cs36a489u0) s36a489u3

theorem row36a489n1 : Block 36 489 1 :=
  after_row 489 35 (by decide) s36a489u0

theorem row36a488n2 : Block 36 488 2 :=
  @merge 36 488 1 1 row36a488n1 row36a489n1

theorem row36a486n4 : Block 36 486 4 :=
  @merge 36 486 2 2 row36a486n2 row36a488n2

theorem row36a482n8 : Block 36 482 8 :=
  @merge 36 482 4 4 row36a482n4 row36a486n4

theorem row36a74n48 : Block 36 74 48 :=
  @merge 36 74 24 24 row36a74n24 row36a98n24

theorem row36a122n48 : Block 36 122 48 :=
  @merge 36 122 24 24 row36a122n24 row36a146n24

theorem row36a74n96 : Block 36 74 96 :=
  @merge 36 74 48 48 row36a74n48 row36a122n48

theorem row36a170n48 : Block 36 170 48 :=
  @merge 36 170 24 24 row36a170n24 row36a194n24

theorem row36a242n48 : Block 36 242 48 :=
  @merge 36 242 24 24 row36a242n24 row36a266n24

theorem row36a218n72 : Block 36 218 72 :=
  @merge 36 218 24 48 row36a218n24 row36a242n48

theorem row36a170n120 : Block 36 170 120 :=
  @merge 36 170 48 72 row36a170n48 row36a218n72

theorem row36a74n216 : Block 36 74 216 :=
  @merge 36 74 96 120 row36a74n96 row36a170n120

theorem row36a290n48 : Block 36 290 48 :=
  @merge 36 290 24 24 row36a290n24 row36a314n24

theorem row36a362n48 : Block 36 362 48 :=
  @merge 36 362 24 24 row36a362n24 row36a386n24

theorem row36a338n72 : Block 36 338 72 :=
  @merge 36 338 24 48 row36a338n24 row36a362n48

theorem row36a290n120 : Block 36 290 120 :=
  @merge 36 290 48 72 row36a290n48 row36a338n72

theorem row36a410n48 : Block 36 410 48 :=
  @merge 36 410 24 24 row36a410n24 row36a434n24

theorem row36a482n23 : Block 36 482 23 :=
  @merge 36 482 8 15 row36a482n8 row36a490n15

theorem row36a458n47 : Block 36 458 47 :=
  @merge 36 458 24 23 row36a458n24 row36a482n23

theorem row36a410n95 : Block 36 410 95 :=
  @merge 36 410 48 47 row36a410n48 row36a458n47

theorem row36a290n215 : Block 36 290 215 :=
  @merge 36 290 120 95 row36a290n120 row36a410n95

theorem row36a74n431 : Block 36 74 431 :=
  @merge 36 74 216 215 row36a74n216 row36a290n215

end PathPeriods.SearchBatch
