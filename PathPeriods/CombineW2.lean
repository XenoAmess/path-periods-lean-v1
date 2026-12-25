module

public import PathPeriods.LightProof
public import PathPeriods.JoinM17A36N36
public import PathPeriods.DataM17A72N97
public import PathPeriods.DataM17A169N70
public import PathPeriods.DataM18A38N90
public import PathPeriods.DataM18A128N90
public import PathPeriods.DataM18A218N35
public import PathPeriods.DataM19A40N90
public import PathPeriods.DataM19A130N90
public import PathPeriods.DataM19A220N47
public import PathPeriods.DataM20A42N90
public import PathPeriods.DataM20A132N90
public import PathPeriods.DataM20A222N59

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s17a72u0 : After 17 72 0 16 :=
  after_end 72 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a72u0)

theorem row17a72n1 : Block 17 72 1 :=
  after_row 72 16 (by decide) s17a72u0

theorem s17a73u0 : After 17 73 0 16 :=
  after_end 73 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a73u0)

theorem row17a73n1 : Block 17 73 1 :=
  after_row 73 16 (by decide) s17a73u0

theorem s17a74u0 : After 17 74 0 16 :=
  after_end 74 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a74u0)

theorem row17a74n1 : Block 17 74 1 :=
  after_row 74 16 (by decide) s17a74u0

theorem row17a73n2 : Block 17 73 2 :=
  @merge 17 73 1 1 row17a73n1 row17a74n1

theorem row17a72n3 : Block 17 72 3 :=
  @merge 17 72 1 2 row17a72n1 row17a73n2

theorem s17a75u0 : After 17 75 0 16 :=
  after_end 75 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a75u0)

theorem row17a75n1 : Block 17 75 1 :=
  after_row 75 16 (by decide) s17a75u0

theorem s17a76u0 : After 17 76 0 16 :=
  after_end 76 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a76u0)

theorem row17a76n1 : Block 17 76 1 :=
  after_row 76 16 (by decide) s17a76u0

theorem s17a77u0 : After 17 77 0 16 :=
  after_end 77 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a77u0)

theorem row17a77n1 : Block 17 77 1 :=
  after_row 77 16 (by decide) s17a77u0

theorem row17a76n2 : Block 17 76 2 :=
  @merge 17 76 1 1 row17a76n1 row17a77n1

theorem row17a75n3 : Block 17 75 3 :=
  @merge 17 75 1 2 row17a75n1 row17a76n2

theorem row17a72n6 : Block 17 72 6 :=
  @merge 17 72 3 3 row17a72n3 row17a75n3

theorem s17a78u0 : After 17 78 0 16 :=
  after_end 78 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a78u0)

theorem row17a78n1 : Block 17 78 1 :=
  after_row 78 16 (by decide) s17a78u0

theorem s17a79u0 : After 17 79 0 16 :=
  after_end 79 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a79u0)

theorem row17a79n1 : Block 17 79 1 :=
  after_row 79 16 (by decide) s17a79u0

theorem s17a80u0 : After 17 80 0 16 :=
  after_end 80 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a80u0)

theorem row17a80n1 : Block 17 80 1 :=
  after_row 80 16 (by decide) s17a80u0

theorem row17a79n2 : Block 17 79 2 :=
  @merge 17 79 1 1 row17a79n1 row17a80n1

theorem row17a78n3 : Block 17 78 3 :=
  @merge 17 78 1 2 row17a78n1 row17a79n2

theorem s17a81u0 : After 17 81 0 16 :=
  after_end 81 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a81u0)

theorem row17a81n1 : Block 17 81 1 :=
  after_row 81 16 (by decide) s17a81u0

theorem s17a82u0 : After 17 82 0 16 :=
  after_end 82 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a82u0)

theorem row17a82n1 : Block 17 82 1 :=
  after_row 82 16 (by decide) s17a82u0

theorem s17a83u0 : After 17 83 0 16 :=
  after_end 83 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a83u0)

theorem row17a83n1 : Block 17 83 1 :=
  after_row 83 16 (by decide) s17a83u0

theorem row17a82n2 : Block 17 82 2 :=
  @merge 17 82 1 1 row17a82n1 row17a83n1

theorem row17a81n3 : Block 17 81 3 :=
  @merge 17 81 1 2 row17a81n1 row17a82n2

theorem row17a78n6 : Block 17 78 6 :=
  @merge 17 78 3 3 row17a78n3 row17a81n3

theorem row17a72n12 : Block 17 72 12 :=
  @merge 17 72 6 6 row17a72n6 row17a78n6

theorem s17a84u0 : After 17 84 0 16 :=
  after_end 84 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a84u0)

theorem row17a84n1 : Block 17 84 1 :=
  after_row 84 16 (by decide) s17a84u0

theorem s17a85u0 : After 17 85 0 16 :=
  after_end 85 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a85u0)

theorem row17a85n1 : Block 17 85 1 :=
  after_row 85 16 (by decide) s17a85u0

theorem s17a86u0 : After 17 86 0 16 :=
  after_end 86 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a86u0)

theorem row17a86n1 : Block 17 86 1 :=
  after_row 86 16 (by decide) s17a86u0

theorem row17a85n2 : Block 17 85 2 :=
  @merge 17 85 1 1 row17a85n1 row17a86n1

theorem row17a84n3 : Block 17 84 3 :=
  @merge 17 84 1 2 row17a84n1 row17a85n2

theorem s17a87u0 : After 17 87 0 16 :=
  after_end 87 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a87u0)

theorem row17a87n1 : Block 17 87 1 :=
  after_row 87 16 (by decide) s17a87u0

theorem s17a88u0 : After 17 88 0 16 :=
  after_end 88 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a88u0)

theorem row17a88n1 : Block 17 88 1 :=
  after_row 88 16 (by decide) s17a88u0

theorem s17a89u0 : After 17 89 0 16 :=
  after_end 89 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a89u0)

theorem row17a89n1 : Block 17 89 1 :=
  after_row 89 16 (by decide) s17a89u0

theorem row17a88n2 : Block 17 88 2 :=
  @merge 17 88 1 1 row17a88n1 row17a89n1

theorem row17a87n3 : Block 17 87 3 :=
  @merge 17 87 1 2 row17a87n1 row17a88n2

theorem row17a84n6 : Block 17 84 6 :=
  @merge 17 84 3 3 row17a84n3 row17a87n3

theorem s17a90u0 : After 17 90 0 16 :=
  after_end 90 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a90u0)

theorem row17a90n1 : Block 17 90 1 :=
  after_row 90 16 (by decide) s17a90u0

theorem s17a91u0 : After 17 91 0 16 :=
  after_end 91 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a91u0)

theorem row17a91n1 : Block 17 91 1 :=
  after_row 91 16 (by decide) s17a91u0

theorem s17a92u0 : After 17 92 0 16 :=
  after_end 92 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a92u0)

theorem row17a92n1 : Block 17 92 1 :=
  after_row 92 16 (by decide) s17a92u0

theorem row17a91n2 : Block 17 91 2 :=
  @merge 17 91 1 1 row17a91n1 row17a92n1

theorem row17a90n3 : Block 17 90 3 :=
  @merge 17 90 1 2 row17a90n1 row17a91n2

theorem s17a93u0 : After 17 93 0 16 :=
  after_end 93 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a93u0)

theorem row17a93n1 : Block 17 93 1 :=
  after_row 93 16 (by decide) s17a93u0

theorem s17a94u0 : After 17 94 0 16 :=
  after_end 94 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a94u0)

theorem row17a94n1 : Block 17 94 1 :=
  after_row 94 16 (by decide) s17a94u0

theorem s17a95u0 : After 17 95 0 16 :=
  after_end 95 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a95u0)

theorem row17a95n1 : Block 17 95 1 :=
  after_row 95 16 (by decide) s17a95u0

theorem row17a94n2 : Block 17 94 2 :=
  @merge 17 94 1 1 row17a94n1 row17a95n1

theorem row17a93n3 : Block 17 93 3 :=
  @merge 17 93 1 2 row17a93n1 row17a94n2

theorem row17a90n6 : Block 17 90 6 :=
  @merge 17 90 3 3 row17a90n3 row17a93n3

theorem row17a84n12 : Block 17 84 12 :=
  @merge 17 84 6 6 row17a84n6 row17a90n6

theorem row17a72n24 : Block 17 72 24 :=
  @merge 17 72 12 12 row17a72n12 row17a84n12

theorem s17a96u0 : After 17 96 0 16 :=
  after_end 96 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a96u0)

theorem row17a96n1 : Block 17 96 1 :=
  after_row 96 16 (by decide) s17a96u0

theorem s17a97u0 : After 17 97 0 16 :=
  after_end 97 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a97u0)

theorem row17a97n1 : Block 17 97 1 :=
  after_row 97 16 (by decide) s17a97u0

theorem s17a98u0 : After 17 98 0 16 :=
  after_end 98 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a98u0)

theorem row17a98n1 : Block 17 98 1 :=
  after_row 98 16 (by decide) s17a98u0

theorem row17a97n2 : Block 17 97 2 :=
  @merge 17 97 1 1 row17a97n1 row17a98n1

theorem row17a96n3 : Block 17 96 3 :=
  @merge 17 96 1 2 row17a96n1 row17a97n2

theorem s17a99u0 : After 17 99 0 16 :=
  after_end 99 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a99u0)

theorem row17a99n1 : Block 17 99 1 :=
  after_row 99 16 (by decide) s17a99u0

theorem s17a100u0 : After 17 100 0 16 :=
  after_end 100 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a100u0)

theorem row17a100n1 : Block 17 100 1 :=
  after_row 100 16 (by decide) s17a100u0

theorem s17a101u0 : After 17 101 0 16 :=
  after_end 101 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a101u0)

theorem row17a101n1 : Block 17 101 1 :=
  after_row 101 16 (by decide) s17a101u0

theorem row17a100n2 : Block 17 100 2 :=
  @merge 17 100 1 1 row17a100n1 row17a101n1

theorem row17a99n3 : Block 17 99 3 :=
  @merge 17 99 1 2 row17a99n1 row17a100n2

theorem row17a96n6 : Block 17 96 6 :=
  @merge 17 96 3 3 row17a96n3 row17a99n3

theorem s17a102u0 : After 17 102 0 16 :=
  after_end 102 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a102u0)

theorem row17a102n1 : Block 17 102 1 :=
  after_row 102 16 (by decide) s17a102u0

theorem s17a103u0 : After 17 103 0 16 :=
  after_end 103 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a103u0)

theorem row17a103n1 : Block 17 103 1 :=
  after_row 103 16 (by decide) s17a103u0

theorem s17a104u0 : After 17 104 0 16 :=
  after_end 104 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a104u0)

theorem row17a104n1 : Block 17 104 1 :=
  after_row 104 16 (by decide) s17a104u0

theorem row17a103n2 : Block 17 103 2 :=
  @merge 17 103 1 1 row17a103n1 row17a104n1

theorem row17a102n3 : Block 17 102 3 :=
  @merge 17 102 1 2 row17a102n1 row17a103n2

theorem s17a105u0 : After 17 105 0 16 :=
  after_end 105 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a105u0)

theorem row17a105n1 : Block 17 105 1 :=
  after_row 105 16 (by decide) s17a105u0

theorem s17a106u0 : After 17 106 0 16 :=
  after_end 106 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a106u0)

theorem row17a106n1 : Block 17 106 1 :=
  after_row 106 16 (by decide) s17a106u0

theorem s17a107u0 : After 17 107 0 16 :=
  after_end 107 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a107u0)

theorem row17a107n1 : Block 17 107 1 :=
  after_row 107 16 (by decide) s17a107u0

theorem row17a106n2 : Block 17 106 2 :=
  @merge 17 106 1 1 row17a106n1 row17a107n1

theorem row17a105n3 : Block 17 105 3 :=
  @merge 17 105 1 2 row17a105n1 row17a106n2

theorem row17a102n6 : Block 17 102 6 :=
  @merge 17 102 3 3 row17a102n3 row17a105n3

theorem row17a96n12 : Block 17 96 12 :=
  @merge 17 96 6 6 row17a96n6 row17a102n6

theorem s17a108u0 : After 17 108 0 16 :=
  after_end 108 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a108u0)

theorem row17a108n1 : Block 17 108 1 :=
  after_row 108 16 (by decide) s17a108u0

theorem s17a109u0 : After 17 109 0 16 :=
  after_end 109 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a109u0)

theorem row17a109n1 : Block 17 109 1 :=
  after_row 109 16 (by decide) s17a109u0

theorem s17a110u0 : After 17 110 0 16 :=
  after_end 110 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a110u0)

theorem row17a110n1 : Block 17 110 1 :=
  after_row 110 16 (by decide) s17a110u0

theorem row17a109n2 : Block 17 109 2 :=
  @merge 17 109 1 1 row17a109n1 row17a110n1

theorem row17a108n3 : Block 17 108 3 :=
  @merge 17 108 1 2 row17a108n1 row17a109n2

theorem s17a111u0 : After 17 111 0 16 :=
  after_end 111 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a111u0)

theorem row17a111n1 : Block 17 111 1 :=
  after_row 111 16 (by decide) s17a111u0

theorem s17a112u0 : After 17 112 0 16 :=
  after_end 112 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a112u0)

theorem row17a112n1 : Block 17 112 1 :=
  after_row 112 16 (by decide) s17a112u0

theorem s17a113u0 : After 17 113 0 16 :=
  after_end 113 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a113u0)

theorem row17a113n1 : Block 17 113 1 :=
  after_row 113 16 (by decide) s17a113u0

theorem row17a112n2 : Block 17 112 2 :=
  @merge 17 112 1 1 row17a112n1 row17a113n1

theorem row17a111n3 : Block 17 111 3 :=
  @merge 17 111 1 2 row17a111n1 row17a112n2

theorem row17a108n6 : Block 17 108 6 :=
  @merge 17 108 3 3 row17a108n3 row17a111n3

theorem s17a114u0 : After 17 114 0 16 :=
  after_end 114 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a114u0)

theorem row17a114n1 : Block 17 114 1 :=
  after_row 114 16 (by decide) s17a114u0

theorem s17a115u0 : After 17 115 0 16 :=
  after_end 115 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a115u0)

theorem row17a115n1 : Block 17 115 1 :=
  after_row 115 16 (by decide) s17a115u0

theorem s17a116u0 : After 17 116 0 16 :=
  after_end 116 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a116u0)

theorem row17a116n1 : Block 17 116 1 :=
  after_row 116 16 (by decide) s17a116u0

theorem row17a115n2 : Block 17 115 2 :=
  @merge 17 115 1 1 row17a115n1 row17a116n1

theorem row17a114n3 : Block 17 114 3 :=
  @merge 17 114 1 2 row17a114n1 row17a115n2

theorem s17a117u0 : After 17 117 0 16 :=
  after_end 117 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a117u0)

theorem row17a117n1 : Block 17 117 1 :=
  after_row 117 16 (by decide) s17a117u0

theorem s17a118u0 : After 17 118 0 16 :=
  after_end 118 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a118u0)

theorem row17a118n1 : Block 17 118 1 :=
  after_row 118 16 (by decide) s17a118u0

theorem s17a119u0 : After 17 119 0 16 :=
  after_end 119 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a119u0)

theorem row17a119n1 : Block 17 119 1 :=
  after_row 119 16 (by decide) s17a119u0

theorem row17a118n2 : Block 17 118 2 :=
  @merge 17 118 1 1 row17a118n1 row17a119n1

theorem row17a117n3 : Block 17 117 3 :=
  @merge 17 117 1 2 row17a117n1 row17a118n2

theorem row17a114n6 : Block 17 114 6 :=
  @merge 17 114 3 3 row17a114n3 row17a117n3

theorem row17a108n12 : Block 17 108 12 :=
  @merge 17 108 6 6 row17a108n6 row17a114n6

theorem row17a96n24 : Block 17 96 24 :=
  @merge 17 96 12 12 row17a96n12 row17a108n12

theorem row17a72n48 : Block 17 72 48 :=
  @merge 17 72 24 24 row17a72n24 row17a96n24

theorem s17a120u0 : After 17 120 0 16 :=
  after_end 120 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a120u0)

theorem row17a120n1 : Block 17 120 1 :=
  after_row 120 16 (by decide) s17a120u0

theorem s17a121u0 : After 17 121 0 16 :=
  after_end 121 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a121u0)

theorem row17a121n1 : Block 17 121 1 :=
  after_row 121 16 (by decide) s17a121u0

theorem s17a122u0 : After 17 122 0 16 :=
  after_end 122 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a122u0)

theorem row17a122n1 : Block 17 122 1 :=
  after_row 122 16 (by decide) s17a122u0

theorem row17a121n2 : Block 17 121 2 :=
  @merge 17 121 1 1 row17a121n1 row17a122n1

theorem row17a120n3 : Block 17 120 3 :=
  @merge 17 120 1 2 row17a120n1 row17a121n2

theorem s17a123u0 : After 17 123 0 16 :=
  after_end 123 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a123u0)

theorem row17a123n1 : Block 17 123 1 :=
  after_row 123 16 (by decide) s17a123u0

theorem s17a124u0 : After 17 124 0 16 :=
  after_end 124 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a124u0)

theorem row17a124n1 : Block 17 124 1 :=
  after_row 124 16 (by decide) s17a124u0

theorem s17a125u0 : After 17 125 0 16 :=
  after_end 125 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a125u0)

theorem row17a125n1 : Block 17 125 1 :=
  after_row 125 16 (by decide) s17a125u0

theorem row17a124n2 : Block 17 124 2 :=
  @merge 17 124 1 1 row17a124n1 row17a125n1

theorem row17a123n3 : Block 17 123 3 :=
  @merge 17 123 1 2 row17a123n1 row17a124n2

theorem row17a120n6 : Block 17 120 6 :=
  @merge 17 120 3 3 row17a120n3 row17a123n3

theorem s17a126u0 : After 17 126 0 16 :=
  after_end 126 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a126u0)

theorem row17a126n1 : Block 17 126 1 :=
  after_row 126 16 (by decide) s17a126u0

theorem s17a127u0 : After 17 127 0 16 :=
  after_end 127 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a127u0)

theorem row17a127n1 : Block 17 127 1 :=
  after_row 127 16 (by decide) s17a127u0

theorem s17a128u0 : After 17 128 0 16 :=
  after_end 128 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a128u0)

theorem row17a128n1 : Block 17 128 1 :=
  after_row 128 16 (by decide) s17a128u0

theorem row17a127n2 : Block 17 127 2 :=
  @merge 17 127 1 1 row17a127n1 row17a128n1

theorem row17a126n3 : Block 17 126 3 :=
  @merge 17 126 1 2 row17a126n1 row17a127n2

theorem s17a129u0 : After 17 129 0 16 :=
  after_end 129 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a129u0)

theorem row17a129n1 : Block 17 129 1 :=
  after_row 129 16 (by decide) s17a129u0

theorem s17a130u0 : After 17 130 0 16 :=
  after_end 130 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a130u0)

theorem row17a130n1 : Block 17 130 1 :=
  after_row 130 16 (by decide) s17a130u0

theorem s17a131u0 : After 17 131 0 16 :=
  after_end 131 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a131u0)

theorem row17a131n1 : Block 17 131 1 :=
  after_row 131 16 (by decide) s17a131u0

theorem row17a130n2 : Block 17 130 2 :=
  @merge 17 130 1 1 row17a130n1 row17a131n1

theorem row17a129n3 : Block 17 129 3 :=
  @merge 17 129 1 2 row17a129n1 row17a130n2

theorem row17a126n6 : Block 17 126 6 :=
  @merge 17 126 3 3 row17a126n3 row17a129n3

theorem row17a120n12 : Block 17 120 12 :=
  @merge 17 120 6 6 row17a120n6 row17a126n6

theorem s17a132u0 : After 17 132 0 16 :=
  after_end 132 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a132u0)

theorem row17a132n1 : Block 17 132 1 :=
  after_row 132 16 (by decide) s17a132u0

theorem s17a133u0 : After 17 133 0 16 :=
  after_end 133 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a133u0)

theorem row17a133n1 : Block 17 133 1 :=
  after_row 133 16 (by decide) s17a133u0

theorem s17a134u0 : After 17 134 0 16 :=
  after_end 134 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a134u0)

theorem row17a134n1 : Block 17 134 1 :=
  after_row 134 16 (by decide) s17a134u0

theorem row17a133n2 : Block 17 133 2 :=
  @merge 17 133 1 1 row17a133n1 row17a134n1

theorem row17a132n3 : Block 17 132 3 :=
  @merge 17 132 1 2 row17a132n1 row17a133n2

theorem s17a135u0 : After 17 135 0 16 :=
  after_end 135 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a135u0)

theorem row17a135n1 : Block 17 135 1 :=
  after_row 135 16 (by decide) s17a135u0

theorem s17a136u0 : After 17 136 0 16 :=
  after_end 136 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a136u0)

theorem row17a136n1 : Block 17 136 1 :=
  after_row 136 16 (by decide) s17a136u0

theorem s17a137u0 : After 17 137 0 16 :=
  after_end 137 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a137u0)

theorem row17a137n1 : Block 17 137 1 :=
  after_row 137 16 (by decide) s17a137u0

theorem row17a136n2 : Block 17 136 2 :=
  @merge 17 136 1 1 row17a136n1 row17a137n1

theorem row17a135n3 : Block 17 135 3 :=
  @merge 17 135 1 2 row17a135n1 row17a136n2

theorem row17a132n6 : Block 17 132 6 :=
  @merge 17 132 3 3 row17a132n3 row17a135n3

theorem s17a138u0 : After 17 138 0 16 :=
  after_end 138 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a138u0)

theorem row17a138n1 : Block 17 138 1 :=
  after_row 138 16 (by decide) s17a138u0

theorem s17a139u0 : After 17 139 0 16 :=
  after_end 139 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a139u0)

theorem row17a139n1 : Block 17 139 1 :=
  after_row 139 16 (by decide) s17a139u0

theorem s17a140u0 : After 17 140 0 16 :=
  after_end 140 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a140u0)

theorem row17a140n1 : Block 17 140 1 :=
  after_row 140 16 (by decide) s17a140u0

theorem row17a139n2 : Block 17 139 2 :=
  @merge 17 139 1 1 row17a139n1 row17a140n1

theorem row17a138n3 : Block 17 138 3 :=
  @merge 17 138 1 2 row17a138n1 row17a139n2

theorem s17a141u0 : After 17 141 0 16 :=
  after_end 141 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a141u0)

theorem row17a141n1 : Block 17 141 1 :=
  after_row 141 16 (by decide) s17a141u0

theorem s17a142u0 : After 17 142 0 16 :=
  after_end 142 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a142u0)

theorem row17a142n1 : Block 17 142 1 :=
  after_row 142 16 (by decide) s17a142u0

theorem s17a143u0 : After 17 143 0 16 :=
  after_end 143 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a143u0)

theorem row17a143n1 : Block 17 143 1 :=
  after_row 143 16 (by decide) s17a143u0

theorem row17a142n2 : Block 17 142 2 :=
  @merge 17 142 1 1 row17a142n1 row17a143n1

theorem row17a141n3 : Block 17 141 3 :=
  @merge 17 141 1 2 row17a141n1 row17a142n2

theorem row17a138n6 : Block 17 138 6 :=
  @merge 17 138 3 3 row17a138n3 row17a141n3

theorem row17a132n12 : Block 17 132 12 :=
  @merge 17 132 6 6 row17a132n6 row17a138n6

theorem row17a120n24 : Block 17 120 24 :=
  @merge 17 120 12 12 row17a120n12 row17a132n12

theorem s17a144u0 : After 17 144 0 16 :=
  after_end 144 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a144u0)

theorem row17a144n1 : Block 17 144 1 :=
  after_row 144 16 (by decide) s17a144u0

theorem s17a145u0 : After 17 145 0 16 :=
  after_end 145 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a145u0)

theorem row17a145n1 : Block 17 145 1 :=
  after_row 145 16 (by decide) s17a145u0

theorem s17a146u0 : After 17 146 0 16 :=
  after_end 146 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a146u0)

theorem row17a146n1 : Block 17 146 1 :=
  after_row 146 16 (by decide) s17a146u0

theorem row17a145n2 : Block 17 145 2 :=
  @merge 17 145 1 1 row17a145n1 row17a146n1

theorem row17a144n3 : Block 17 144 3 :=
  @merge 17 144 1 2 row17a144n1 row17a145n2

theorem s17a147u0 : After 17 147 0 16 :=
  after_end 147 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a147u0)

theorem row17a147n1 : Block 17 147 1 :=
  after_row 147 16 (by decide) s17a147u0

theorem s17a148u0 : After 17 148 0 16 :=
  after_end 148 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a148u0)

theorem row17a148n1 : Block 17 148 1 :=
  after_row 148 16 (by decide) s17a148u0

theorem s17a149u0 : After 17 149 0 16 :=
  after_end 149 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a149u0)

theorem row17a149n1 : Block 17 149 1 :=
  after_row 149 16 (by decide) s17a149u0

theorem row17a148n2 : Block 17 148 2 :=
  @merge 17 148 1 1 row17a148n1 row17a149n1

theorem row17a147n3 : Block 17 147 3 :=
  @merge 17 147 1 2 row17a147n1 row17a148n2

theorem row17a144n6 : Block 17 144 6 :=
  @merge 17 144 3 3 row17a144n3 row17a147n3

theorem s17a150u0 : After 17 150 0 16 :=
  after_end 150 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a150u0)

theorem row17a150n1 : Block 17 150 1 :=
  after_row 150 16 (by decide) s17a150u0

theorem s17a151u0 : After 17 151 0 16 :=
  after_end 151 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a151u0)

theorem row17a151n1 : Block 17 151 1 :=
  after_row 151 16 (by decide) s17a151u0

theorem s17a152u0 : After 17 152 0 16 :=
  after_end 152 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a152u0)

theorem row17a152n1 : Block 17 152 1 :=
  after_row 152 16 (by decide) s17a152u0

theorem row17a151n2 : Block 17 151 2 :=
  @merge 17 151 1 1 row17a151n1 row17a152n1

theorem row17a150n3 : Block 17 150 3 :=
  @merge 17 150 1 2 row17a150n1 row17a151n2

theorem s17a153u0 : After 17 153 0 16 :=
  after_end 153 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a153u0)

theorem row17a153n1 : Block 17 153 1 :=
  after_row 153 16 (by decide) s17a153u0

theorem s17a154u0 : After 17 154 0 16 :=
  after_end 154 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a154u0)

theorem row17a154n1 : Block 17 154 1 :=
  after_row 154 16 (by decide) s17a154u0

theorem s17a155u0 : After 17 155 0 16 :=
  after_end 155 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a155u0)

theorem row17a155n1 : Block 17 155 1 :=
  after_row 155 16 (by decide) s17a155u0

theorem row17a154n2 : Block 17 154 2 :=
  @merge 17 154 1 1 row17a154n1 row17a155n1

theorem row17a153n3 : Block 17 153 3 :=
  @merge 17 153 1 2 row17a153n1 row17a154n2

theorem row17a150n6 : Block 17 150 6 :=
  @merge 17 150 3 3 row17a150n3 row17a153n3

theorem row17a144n12 : Block 17 144 12 :=
  @merge 17 144 6 6 row17a144n6 row17a150n6

theorem s17a156u0 : After 17 156 0 16 :=
  after_end 156 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a156u0)

theorem row17a156n1 : Block 17 156 1 :=
  after_row 156 16 (by decide) s17a156u0

theorem s17a157u0 : After 17 157 0 16 :=
  after_end 157 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a157u0)

theorem row17a157n1 : Block 17 157 1 :=
  after_row 157 16 (by decide) s17a157u0

theorem s17a158u0 : After 17 158 0 16 :=
  after_end 158 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a158u0)

theorem row17a158n1 : Block 17 158 1 :=
  after_row 158 16 (by decide) s17a158u0

theorem row17a157n2 : Block 17 157 2 :=
  @merge 17 157 1 1 row17a157n1 row17a158n1

theorem row17a156n3 : Block 17 156 3 :=
  @merge 17 156 1 2 row17a156n1 row17a157n2

theorem s17a159u0 : After 17 159 0 16 :=
  after_end 159 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a159u0)

theorem row17a159n1 : Block 17 159 1 :=
  after_row 159 16 (by decide) s17a159u0

theorem s17a160u0 : After 17 160 0 16 :=
  after_end 160 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a160u0)

theorem row17a160n1 : Block 17 160 1 :=
  after_row 160 16 (by decide) s17a160u0

theorem s17a161u0 : After 17 161 0 16 :=
  after_end 161 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a161u0)

theorem row17a161n1 : Block 17 161 1 :=
  after_row 161 16 (by decide) s17a161u0

theorem row17a160n2 : Block 17 160 2 :=
  @merge 17 160 1 1 row17a160n1 row17a161n1

theorem row17a159n3 : Block 17 159 3 :=
  @merge 17 159 1 2 row17a159n1 row17a160n2

theorem row17a156n6 : Block 17 156 6 :=
  @merge 17 156 3 3 row17a156n3 row17a159n3

theorem s17a162u0 : After 17 162 0 16 :=
  after_end 162 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a162u0)

theorem row17a162n1 : Block 17 162 1 :=
  after_row 162 16 (by decide) s17a162u0

theorem s17a163u0 : After 17 163 0 16 :=
  after_end 163 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a163u0)

theorem row17a163n1 : Block 17 163 1 :=
  after_row 163 16 (by decide) s17a163u0

theorem s17a164u0 : After 17 164 0 16 :=
  after_end 164 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a164u0)

theorem row17a164n1 : Block 17 164 1 :=
  after_row 164 16 (by decide) s17a164u0

theorem row17a163n2 : Block 17 163 2 :=
  @merge 17 163 1 1 row17a163n1 row17a164n1

theorem row17a162n3 : Block 17 162 3 :=
  @merge 17 162 1 2 row17a162n1 row17a163n2

theorem s17a165u0 : After 17 165 0 16 :=
  after_end 165 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a165u0)

theorem row17a165n1 : Block 17 165 1 :=
  after_row 165 16 (by decide) s17a165u0

theorem s17a166u0 : After 17 166 0 16 :=
  after_end 166 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a166u0)

theorem row17a166n1 : Block 17 166 1 :=
  after_row 166 16 (by decide) s17a166u0

theorem row17a165n2 : Block 17 165 2 :=
  @merge 17 165 1 1 row17a165n1 row17a166n1

theorem s17a167u0 : After 17 167 0 16 :=
  after_end 167 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a167u0)

theorem row17a167n1 : Block 17 167 1 :=
  after_row 167 16 (by decide) s17a167u0

theorem s17a168u0 : After 17 168 0 16 :=
  after_end 168 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a168u0)

theorem row17a168n1 : Block 17 168 1 :=
  after_row 168 16 (by decide) s17a168u0

theorem row17a167n2 : Block 17 167 2 :=
  @merge 17 167 1 1 row17a167n1 row17a168n1

theorem row17a165n4 : Block 17 165 4 :=
  @merge 17 165 2 2 row17a165n2 row17a167n2

theorem row17a162n7 : Block 17 162 7 :=
  @merge 17 162 3 4 row17a162n3 row17a165n4

theorem row17a156n13 : Block 17 156 13 :=
  @merge 17 156 6 7 row17a156n6 row17a162n7

theorem row17a144n25 : Block 17 144 25 :=
  @merge 17 144 12 13 row17a144n12 row17a156n13

theorem row17a120n49 : Block 17 120 49 :=
  @merge 17 120 24 25 row17a120n24 row17a144n25

theorem row17a72n97 : Block 17 72 97 :=
  @merge 17 72 48 49 row17a72n48 row17a120n49

theorem s17a169u0 : After 17 169 0 16 :=
  after_end 169 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a169u0)

theorem row17a169n1 : Block 17 169 1 :=
  after_row 169 16 (by decide) s17a169u0

theorem s17a170u0 : After 17 170 0 16 :=
  after_end 170 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a170u0)

theorem row17a170n1 : Block 17 170 1 :=
  after_row 170 16 (by decide) s17a170u0

theorem row17a169n2 : Block 17 169 2 :=
  @merge 17 169 1 1 row17a169n1 row17a170n1

theorem s17a171u0 : After 17 171 0 16 :=
  after_end 171 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a171u0)

theorem row17a171n1 : Block 17 171 1 :=
  after_row 171 16 (by decide) s17a171u0

theorem s17a172u0 : After 17 172 0 16 :=
  after_end 172 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a172u0)

theorem row17a172n1 : Block 17 172 1 :=
  after_row 172 16 (by decide) s17a172u0

theorem row17a171n2 : Block 17 171 2 :=
  @merge 17 171 1 1 row17a171n1 row17a172n1

theorem row17a169n4 : Block 17 169 4 :=
  @merge 17 169 2 2 row17a169n2 row17a171n2

theorem s17a173u0 : After 17 173 0 16 :=
  after_end 173 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a173u0)

theorem row17a173n1 : Block 17 173 1 :=
  after_row 173 16 (by decide) s17a173u0

theorem s17a174u0 : After 17 174 0 16 :=
  after_end 174 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a174u0)

theorem row17a174n1 : Block 17 174 1 :=
  after_row 174 16 (by decide) s17a174u0

theorem row17a173n2 : Block 17 173 2 :=
  @merge 17 173 1 1 row17a173n1 row17a174n1

theorem s17a175u0 : After 17 175 0 16 :=
  after_end 175 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a175u0)

theorem row17a175n1 : Block 17 175 1 :=
  after_row 175 16 (by decide) s17a175u0

theorem s17a176u0 : After 17 176 0 16 :=
  after_end 176 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a176u0)

theorem row17a176n1 : Block 17 176 1 :=
  after_row 176 16 (by decide) s17a176u0

theorem row17a175n2 : Block 17 175 2 :=
  @merge 17 175 1 1 row17a175n1 row17a176n1

theorem row17a173n4 : Block 17 173 4 :=
  @merge 17 173 2 2 row17a173n2 row17a175n2

theorem row17a169n8 : Block 17 169 8 :=
  @merge 17 169 4 4 row17a169n4 row17a173n4

theorem s17a177u0 : After 17 177 0 16 :=
  after_end 177 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a177u0)

theorem row17a177n1 : Block 17 177 1 :=
  after_row 177 16 (by decide) s17a177u0

theorem s17a178u0 : After 17 178 0 16 :=
  after_end 178 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a178u0)

theorem row17a178n1 : Block 17 178 1 :=
  after_row 178 16 (by decide) s17a178u0

theorem row17a177n2 : Block 17 177 2 :=
  @merge 17 177 1 1 row17a177n1 row17a178n1

theorem s17a179u0 : After 17 179 0 16 :=
  after_end 179 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a179u0)

theorem row17a179n1 : Block 17 179 1 :=
  after_row 179 16 (by decide) s17a179u0

theorem s17a180u0 : After 17 180 0 16 :=
  after_end 180 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a180u0)

theorem row17a180n1 : Block 17 180 1 :=
  after_row 180 16 (by decide) s17a180u0

theorem row17a179n2 : Block 17 179 2 :=
  @merge 17 179 1 1 row17a179n1 row17a180n1

theorem row17a177n4 : Block 17 177 4 :=
  @merge 17 177 2 2 row17a177n2 row17a179n2

theorem s17a181u0 : After 17 181 0 16 :=
  after_end 181 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a181u0)

theorem row17a181n1 : Block 17 181 1 :=
  after_row 181 16 (by decide) s17a181u0

theorem s17a182u0 : After 17 182 0 16 :=
  after_end 182 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a182u0)

theorem row17a182n1 : Block 17 182 1 :=
  after_row 182 16 (by decide) s17a182u0

theorem row17a181n2 : Block 17 181 2 :=
  @merge 17 181 1 1 row17a181n1 row17a182n1

theorem s17a183u0 : After 17 183 0 16 :=
  after_end 183 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a183u0)

theorem row17a183n1 : Block 17 183 1 :=
  after_row 183 16 (by decide) s17a183u0

theorem s17a184u0 : After 17 184 0 16 :=
  after_end 184 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a184u0)

theorem row17a184n1 : Block 17 184 1 :=
  after_row 184 16 (by decide) s17a184u0

theorem s17a185u0 : After 17 185 0 16 :=
  after_end 185 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a185u0)

theorem row17a185n1 : Block 17 185 1 :=
  after_row 185 16 (by decide) s17a185u0

theorem row17a184n2 : Block 17 184 2 :=
  @merge 17 184 1 1 row17a184n1 row17a185n1

theorem row17a183n3 : Block 17 183 3 :=
  @merge 17 183 1 2 row17a183n1 row17a184n2

theorem row17a181n5 : Block 17 181 5 :=
  @merge 17 181 2 3 row17a181n2 row17a183n3

theorem row17a177n9 : Block 17 177 9 :=
  @merge 17 177 4 5 row17a177n4 row17a181n5

theorem row17a169n17 : Block 17 169 17 :=
  @merge 17 169 8 9 row17a169n8 row17a177n9

theorem s17a186u0 : After 17 186 0 16 :=
  after_end 186 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a186u0)

theorem row17a186n1 : Block 17 186 1 :=
  after_row 186 16 (by decide) s17a186u0

theorem s17a187u0 : After 17 187 0 16 :=
  after_end 187 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a187u0)

theorem row17a187n1 : Block 17 187 1 :=
  after_row 187 16 (by decide) s17a187u0

theorem row17a186n2 : Block 17 186 2 :=
  @merge 17 186 1 1 row17a186n1 row17a187n1

theorem s17a188u0 : After 17 188 0 16 :=
  after_end 188 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a188u0)

theorem row17a188n1 : Block 17 188 1 :=
  after_row 188 16 (by decide) s17a188u0

theorem s17a189u0 : After 17 189 0 16 :=
  after_end 189 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a189u0)

theorem row17a189n1 : Block 17 189 1 :=
  after_row 189 16 (by decide) s17a189u0

theorem row17a188n2 : Block 17 188 2 :=
  @merge 17 188 1 1 row17a188n1 row17a189n1

theorem row17a186n4 : Block 17 186 4 :=
  @merge 17 186 2 2 row17a186n2 row17a188n2

theorem s17a190u0 : After 17 190 0 16 :=
  after_end 190 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a190u0)

theorem row17a190n1 : Block 17 190 1 :=
  after_row 190 16 (by decide) s17a190u0

theorem s17a191u0 : After 17 191 0 16 :=
  after_end 191 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a191u0)

theorem row17a191n1 : Block 17 191 1 :=
  after_row 191 16 (by decide) s17a191u0

theorem row17a190n2 : Block 17 190 2 :=
  @merge 17 190 1 1 row17a190n1 row17a191n1

theorem s17a192u0 : After 17 192 0 16 :=
  after_end 192 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a192u0)

theorem row17a192n1 : Block 17 192 1 :=
  after_row 192 16 (by decide) s17a192u0

theorem s17a193u0 : After 17 193 0 16 :=
  after_end 193 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a193u0)

theorem row17a193n1 : Block 17 193 1 :=
  after_row 193 16 (by decide) s17a193u0

theorem s17a194u0 : After 17 194 0 16 :=
  after_end 194 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a194u0)

theorem row17a194n1 : Block 17 194 1 :=
  after_row 194 16 (by decide) s17a194u0

theorem row17a193n2 : Block 17 193 2 :=
  @merge 17 193 1 1 row17a193n1 row17a194n1

theorem row17a192n3 : Block 17 192 3 :=
  @merge 17 192 1 2 row17a192n1 row17a193n2

theorem row17a190n5 : Block 17 190 5 :=
  @merge 17 190 2 3 row17a190n2 row17a192n3

theorem row17a186n9 : Block 17 186 9 :=
  @merge 17 186 4 5 row17a186n4 row17a190n5

theorem s17a195u0 : After 17 195 0 16 :=
  after_end 195 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a195u0)

theorem row17a195n1 : Block 17 195 1 :=
  after_row 195 16 (by decide) s17a195u0

theorem s17a196u0 : After 17 196 0 16 :=
  after_end 196 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a196u0)

theorem row17a196n1 : Block 17 196 1 :=
  after_row 196 16 (by decide) s17a196u0

theorem row17a195n2 : Block 17 195 2 :=
  @merge 17 195 1 1 row17a195n1 row17a196n1

theorem s17a197u0 : After 17 197 0 16 :=
  after_end 197 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a197u0)

theorem row17a197n1 : Block 17 197 1 :=
  after_row 197 16 (by decide) s17a197u0

theorem s17a198u0 : After 17 198 0 16 :=
  after_end 198 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a198u0)

theorem row17a198n1 : Block 17 198 1 :=
  after_row 198 16 (by decide) s17a198u0

theorem row17a197n2 : Block 17 197 2 :=
  @merge 17 197 1 1 row17a197n1 row17a198n1

theorem row17a195n4 : Block 17 195 4 :=
  @merge 17 195 2 2 row17a195n2 row17a197n2

theorem s17a199u0 : After 17 199 0 16 :=
  after_end 199 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a199u0)

theorem row17a199n1 : Block 17 199 1 :=
  after_row 199 16 (by decide) s17a199u0

theorem s17a200u0 : After 17 200 0 16 :=
  after_end 200 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a200u0)

theorem row17a200n1 : Block 17 200 1 :=
  after_row 200 16 (by decide) s17a200u0

theorem row17a199n2 : Block 17 199 2 :=
  @merge 17 199 1 1 row17a199n1 row17a200n1

theorem s17a201u0 : After 17 201 0 16 :=
  after_end 201 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a201u0)

theorem row17a201n1 : Block 17 201 1 :=
  after_row 201 16 (by decide) s17a201u0

theorem s17a202u0 : After 17 202 0 16 :=
  after_end 202 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a202u0)

theorem row17a202n1 : Block 17 202 1 :=
  after_row 202 16 (by decide) s17a202u0

theorem s17a203u0 : After 17 203 0 16 :=
  after_end 203 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a203u0)

theorem row17a203n1 : Block 17 203 1 :=
  after_row 203 16 (by decide) s17a203u0

theorem row17a202n2 : Block 17 202 2 :=
  @merge 17 202 1 1 row17a202n1 row17a203n1

theorem row17a201n3 : Block 17 201 3 :=
  @merge 17 201 1 2 row17a201n1 row17a202n2

theorem row17a199n5 : Block 17 199 5 :=
  @merge 17 199 2 3 row17a199n2 row17a201n3

theorem row17a195n9 : Block 17 195 9 :=
  @merge 17 195 4 5 row17a195n4 row17a199n5

theorem row17a186n18 : Block 17 186 18 :=
  @merge 17 186 9 9 row17a186n9 row17a195n9

theorem row17a169n35 : Block 17 169 35 :=
  @merge 17 169 17 18 row17a169n17 row17a186n18

theorem s17a204u0 : After 17 204 0 16 :=
  after_end 204 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a204u0)

theorem row17a204n1 : Block 17 204 1 :=
  after_row 204 16 (by decide) s17a204u0

theorem s17a205u0 : After 17 205 0 16 :=
  after_end 205 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a205u0)

theorem row17a205n1 : Block 17 205 1 :=
  after_row 205 16 (by decide) s17a205u0

theorem row17a204n2 : Block 17 204 2 :=
  @merge 17 204 1 1 row17a204n1 row17a205n1

theorem s17a206u0 : After 17 206 0 16 :=
  after_end 206 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a206u0)

theorem row17a206n1 : Block 17 206 1 :=
  after_row 206 16 (by decide) s17a206u0

theorem s17a207u0 : After 17 207 0 16 :=
  after_end 207 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a207u0)

theorem row17a207n1 : Block 17 207 1 :=
  after_row 207 16 (by decide) s17a207u0

theorem row17a206n2 : Block 17 206 2 :=
  @merge 17 206 1 1 row17a206n1 row17a207n1

theorem row17a204n4 : Block 17 204 4 :=
  @merge 17 204 2 2 row17a204n2 row17a206n2

theorem s17a208u0 : After 17 208 0 16 :=
  after_end 208 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a208u0)

theorem row17a208n1 : Block 17 208 1 :=
  after_row 208 16 (by decide) s17a208u0

theorem s17a209u0 : After 17 209 0 16 :=
  after_end 209 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a209u0)

theorem row17a209n1 : Block 17 209 1 :=
  after_row 209 16 (by decide) s17a209u0

theorem row17a208n2 : Block 17 208 2 :=
  @merge 17 208 1 1 row17a208n1 row17a209n1

theorem s17a210u0 : After 17 210 0 16 :=
  after_end 210 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a210u0)

theorem row17a210n1 : Block 17 210 1 :=
  after_row 210 16 (by decide) s17a210u0

theorem s17a211u0 : After 17 211 0 16 :=
  after_end 211 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a211u0)

theorem row17a211n1 : Block 17 211 1 :=
  after_row 211 16 (by decide) s17a211u0

theorem row17a210n2 : Block 17 210 2 :=
  @merge 17 210 1 1 row17a210n1 row17a211n1

theorem row17a208n4 : Block 17 208 4 :=
  @merge 17 208 2 2 row17a208n2 row17a210n2

theorem row17a204n8 : Block 17 204 8 :=
  @merge 17 204 4 4 row17a204n4 row17a208n4

theorem s17a212u0 : After 17 212 0 16 :=
  after_end 212 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a212u0)

theorem row17a212n1 : Block 17 212 1 :=
  after_row 212 16 (by decide) s17a212u0

theorem s17a213u0 : After 17 213 0 16 :=
  after_end 213 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a213u0)

theorem row17a213n1 : Block 17 213 1 :=
  after_row 213 16 (by decide) s17a213u0

theorem row17a212n2 : Block 17 212 2 :=
  @merge 17 212 1 1 row17a212n1 row17a213n1

theorem s17a214u0 : After 17 214 0 16 :=
  after_end 214 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a214u0)

theorem row17a214n1 : Block 17 214 1 :=
  after_row 214 16 (by decide) s17a214u0

theorem s17a215u0 : After 17 215 0 16 :=
  after_end 215 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a215u0)

theorem row17a215n1 : Block 17 215 1 :=
  after_row 215 16 (by decide) s17a215u0

theorem row17a214n2 : Block 17 214 2 :=
  @merge 17 214 1 1 row17a214n1 row17a215n1

theorem row17a212n4 : Block 17 212 4 :=
  @merge 17 212 2 2 row17a212n2 row17a214n2

theorem s17a216u0 : After 17 216 0 16 :=
  after_end 216 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a216u0)

theorem row17a216n1 : Block 17 216 1 :=
  after_row 216 16 (by decide) s17a216u0

theorem s17a217u0 : After 17 217 0 16 :=
  after_end 217 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a217u0)

theorem row17a217n1 : Block 17 217 1 :=
  after_row 217 16 (by decide) s17a217u0

theorem row17a216n2 : Block 17 216 2 :=
  @merge 17 216 1 1 row17a216n1 row17a217n1

theorem s17a218u0 : After 17 218 0 16 :=
  after_end 218 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a218u0)

theorem row17a218n1 : Block 17 218 1 :=
  after_row 218 16 (by decide) s17a218u0

theorem s17a219u0 : After 17 219 0 16 :=
  after_end 219 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a219u0)

theorem row17a219n1 : Block 17 219 1 :=
  after_row 219 16 (by decide) s17a219u0

theorem s17a220u0 : After 17 220 0 16 :=
  after_end 220 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a220u0)

theorem row17a220n1 : Block 17 220 1 :=
  after_row 220 16 (by decide) s17a220u0

theorem row17a219n2 : Block 17 219 2 :=
  @merge 17 219 1 1 row17a219n1 row17a220n1

theorem row17a218n3 : Block 17 218 3 :=
  @merge 17 218 1 2 row17a218n1 row17a219n2

theorem row17a216n5 : Block 17 216 5 :=
  @merge 17 216 2 3 row17a216n2 row17a218n3

theorem row17a212n9 : Block 17 212 9 :=
  @merge 17 212 4 5 row17a212n4 row17a216n5

theorem row17a204n17 : Block 17 204 17 :=
  @merge 17 204 8 9 row17a204n8 row17a212n9

theorem s17a221u0 : After 17 221 0 16 :=
  after_end 221 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a221u0)

theorem row17a221n1 : Block 17 221 1 :=
  after_row 221 16 (by decide) s17a221u0

theorem s17a222u0 : After 17 222 0 16 :=
  after_end 222 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a222u0)

theorem row17a222n1 : Block 17 222 1 :=
  after_row 222 16 (by decide) s17a222u0

theorem row17a221n2 : Block 17 221 2 :=
  @merge 17 221 1 1 row17a221n1 row17a222n1

theorem s17a223u0 : After 17 223 0 16 :=
  after_end 223 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a223u0)

theorem row17a223n1 : Block 17 223 1 :=
  after_row 223 16 (by decide) s17a223u0

theorem s17a224u0 : After 17 224 0 16 :=
  after_end 224 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a224u0)

theorem row17a224n1 : Block 17 224 1 :=
  after_row 224 16 (by decide) s17a224u0

theorem row17a223n2 : Block 17 223 2 :=
  @merge 17 223 1 1 row17a223n1 row17a224n1

theorem row17a221n4 : Block 17 221 4 :=
  @merge 17 221 2 2 row17a221n2 row17a223n2

theorem s17a225u0 : After 17 225 0 16 :=
  after_end 225 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a225u0)

theorem row17a225n1 : Block 17 225 1 :=
  after_row 225 16 (by decide) s17a225u0

theorem s17a226u0 : After 17 226 0 16 :=
  after_end 226 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a226u0)

theorem row17a226n1 : Block 17 226 1 :=
  after_row 226 16 (by decide) s17a226u0

theorem row17a225n2 : Block 17 225 2 :=
  @merge 17 225 1 1 row17a225n1 row17a226n1

theorem s17a227u0 : After 17 227 0 16 :=
  after_end 227 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a227u0)

theorem row17a227n1 : Block 17 227 1 :=
  after_row 227 16 (by decide) s17a227u0

theorem s17a228u0 : After 17 228 0 16 :=
  after_end 228 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a228u0)

theorem row17a228n1 : Block 17 228 1 :=
  after_row 228 16 (by decide) s17a228u0

theorem s17a229u0 : After 17 229 0 16 :=
  after_end 229 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a229u0)

theorem row17a229n1 : Block 17 229 1 :=
  after_row 229 16 (by decide) s17a229u0

theorem row17a228n2 : Block 17 228 2 :=
  @merge 17 228 1 1 row17a228n1 row17a229n1

theorem row17a227n3 : Block 17 227 3 :=
  @merge 17 227 1 2 row17a227n1 row17a228n2

theorem row17a225n5 : Block 17 225 5 :=
  @merge 17 225 2 3 row17a225n2 row17a227n3

theorem row17a221n9 : Block 17 221 9 :=
  @merge 17 221 4 5 row17a221n4 row17a225n5

theorem s17a230u0 : After 17 230 0 16 :=
  after_end 230 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a230u0)

theorem row17a230n1 : Block 17 230 1 :=
  after_row 230 16 (by decide) s17a230u0

theorem s17a231u0 : After 17 231 0 16 :=
  after_end 231 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a231u0)

theorem row17a231n1 : Block 17 231 1 :=
  after_row 231 16 (by decide) s17a231u0

theorem row17a230n2 : Block 17 230 2 :=
  @merge 17 230 1 1 row17a230n1 row17a231n1

theorem s17a232u0 : After 17 232 0 16 :=
  after_end 232 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a232u0)

theorem row17a232n1 : Block 17 232 1 :=
  after_row 232 16 (by decide) s17a232u0

theorem s17a233u0 : After 17 233 0 16 :=
  after_end 233 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a233u0)

theorem row17a233n1 : Block 17 233 1 :=
  after_row 233 16 (by decide) s17a233u0

theorem row17a232n2 : Block 17 232 2 :=
  @merge 17 232 1 1 row17a232n1 row17a233n1

theorem row17a230n4 : Block 17 230 4 :=
  @merge 17 230 2 2 row17a230n2 row17a232n2

theorem s17a234u0 : After 17 234 0 16 :=
  after_end 234 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a234u0)

theorem row17a234n1 : Block 17 234 1 :=
  after_row 234 16 (by decide) s17a234u0

theorem s17a235u0 : After 17 235 0 16 :=
  after_end 235 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a235u0)

theorem row17a235n1 : Block 17 235 1 :=
  after_row 235 16 (by decide) s17a235u0

theorem row17a234n2 : Block 17 234 2 :=
  @merge 17 234 1 1 row17a234n1 row17a235n1

theorem s17a236u0 : After 17 236 0 16 :=
  after_end 236 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a236u0)

theorem row17a236n1 : Block 17 236 1 :=
  after_row 236 16 (by decide) s17a236u0

theorem s17a237u0 : After 17 237 0 16 :=
  after_end 237 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a237u0)

theorem row17a237n1 : Block 17 237 1 :=
  after_row 237 16 (by decide) s17a237u0

theorem s17a238u0 : After 17 238 0 16 :=
  after_end 238 0 16 (by decide) (by decide) (Light.liftFew Light.cs17a238u0)

theorem row17a238n1 : Block 17 238 1 :=
  after_row 238 16 (by decide) s17a238u0

theorem row17a237n2 : Block 17 237 2 :=
  @merge 17 237 1 1 row17a237n1 row17a238n1

theorem row17a236n3 : Block 17 236 3 :=
  @merge 17 236 1 2 row17a236n1 row17a237n2

theorem row17a234n5 : Block 17 234 5 :=
  @merge 17 234 2 3 row17a234n2 row17a236n3

theorem row17a230n9 : Block 17 230 9 :=
  @merge 17 230 4 5 row17a230n4 row17a234n5

theorem row17a221n18 : Block 17 221 18 :=
  @merge 17 221 9 9 row17a221n9 row17a230n9

theorem row17a204n35 : Block 17 204 35 :=
  @merge 17 204 17 18 row17a204n17 row17a221n18

theorem row17a169n70 : Block 17 169 70 :=
  @merge 17 169 35 35 row17a169n35 row17a204n35

theorem row17a72n167 : Block 17 72 167 :=
  @merge 17 72 97 70 row17a72n97 row17a169n70

theorem row17a36n203 : Block 17 36 203 :=
  @merge 17 36 36 167 row17a36n36 row17a72n167

theorem s18a38u0 : After 18 38 0 17 :=
  after_end 38 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a38u0)

theorem row18a38n1 : Block 18 38 1 :=
  after_row 38 17 (by decide) s18a38u0

theorem s18a39u0 : After 18 39 0 17 :=
  after_end 39 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a39u0)

theorem row18a39n1 : Block 18 39 1 :=
  after_row 39 17 (by decide) s18a39u0

theorem row18a38n2 : Block 18 38 2 :=
  @merge 18 38 1 1 row18a38n1 row18a39n1

theorem s18a40u0 : After 18 40 0 17 :=
  after_end 40 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a40u0)

theorem row18a40n1 : Block 18 40 1 :=
  after_row 40 17 (by decide) s18a40u0

theorem s18a41u0 : After 18 41 0 17 :=
  after_end 41 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a41u0)

theorem row18a41n1 : Block 18 41 1 :=
  after_row 41 17 (by decide) s18a41u0

theorem s18a42u0 : After 18 42 0 17 :=
  after_end 42 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a42u0)

theorem row18a42n1 : Block 18 42 1 :=
  after_row 42 17 (by decide) s18a42u0

theorem row18a41n2 : Block 18 41 2 :=
  @merge 18 41 1 1 row18a41n1 row18a42n1

theorem row18a40n3 : Block 18 40 3 :=
  @merge 18 40 1 2 row18a40n1 row18a41n2

theorem row18a38n5 : Block 18 38 5 :=
  @merge 18 38 2 3 row18a38n2 row18a40n3

theorem s18a43u0 : After 18 43 0 17 :=
  after_end 43 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a43u0)

theorem row18a43n1 : Block 18 43 1 :=
  after_row 43 17 (by decide) s18a43u0

theorem s18a44u0 : After 18 44 0 17 :=
  after_end 44 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a44u0)

theorem row18a44n1 : Block 18 44 1 :=
  after_row 44 17 (by decide) s18a44u0

theorem s18a45u0 : After 18 45 0 17 :=
  after_end 45 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a45u0)

theorem row18a45n1 : Block 18 45 1 :=
  after_row 45 17 (by decide) s18a45u0

theorem row18a44n2 : Block 18 44 2 :=
  @merge 18 44 1 1 row18a44n1 row18a45n1

theorem row18a43n3 : Block 18 43 3 :=
  @merge 18 43 1 2 row18a43n1 row18a44n2

theorem s18a46u0 : After 18 46 0 17 :=
  after_end 46 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a46u0)

theorem row18a46n1 : Block 18 46 1 :=
  after_row 46 17 (by decide) s18a46u0

theorem s18a47u0 : After 18 47 0 17 :=
  after_end 47 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a47u0)

theorem row18a47n1 : Block 18 47 1 :=
  after_row 47 17 (by decide) s18a47u0

theorem s18a48u0 : After 18 48 0 17 :=
  after_end 48 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a48u0)

theorem row18a48n1 : Block 18 48 1 :=
  after_row 48 17 (by decide) s18a48u0

theorem row18a47n2 : Block 18 47 2 :=
  @merge 18 47 1 1 row18a47n1 row18a48n1

theorem row18a46n3 : Block 18 46 3 :=
  @merge 18 46 1 2 row18a46n1 row18a47n2

theorem row18a43n6 : Block 18 43 6 :=
  @merge 18 43 3 3 row18a43n3 row18a46n3

theorem row18a38n11 : Block 18 38 11 :=
  @merge 18 38 5 6 row18a38n5 row18a43n6

theorem s18a49u0 : After 18 49 0 17 :=
  after_end 49 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a49u0)

theorem row18a49n1 : Block 18 49 1 :=
  after_row 49 17 (by decide) s18a49u0

theorem s18a50u0 : After 18 50 0 17 :=
  after_end 50 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a50u0)

theorem row18a50n1 : Block 18 50 1 :=
  after_row 50 17 (by decide) s18a50u0

theorem row18a49n2 : Block 18 49 2 :=
  @merge 18 49 1 1 row18a49n1 row18a50n1

theorem s18a51u0 : After 18 51 0 17 :=
  after_end 51 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a51u0)

theorem row18a51n1 : Block 18 51 1 :=
  after_row 51 17 (by decide) s18a51u0

theorem s18a52u0 : After 18 52 0 17 :=
  after_end 52 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a52u0)

theorem row18a52n1 : Block 18 52 1 :=
  after_row 52 17 (by decide) s18a52u0

theorem s18a53u0 : After 18 53 0 17 :=
  after_end 53 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a53u0)

theorem row18a53n1 : Block 18 53 1 :=
  after_row 53 17 (by decide) s18a53u0

theorem row18a52n2 : Block 18 52 2 :=
  @merge 18 52 1 1 row18a52n1 row18a53n1

theorem row18a51n3 : Block 18 51 3 :=
  @merge 18 51 1 2 row18a51n1 row18a52n2

theorem row18a49n5 : Block 18 49 5 :=
  @merge 18 49 2 3 row18a49n2 row18a51n3

theorem s18a54u0 : After 18 54 0 17 :=
  after_end 54 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a54u0)

theorem row18a54n1 : Block 18 54 1 :=
  after_row 54 17 (by decide) s18a54u0

theorem s18a55u0 : After 18 55 0 17 :=
  after_end 55 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a55u0)

theorem row18a55n1 : Block 18 55 1 :=
  after_row 55 17 (by decide) s18a55u0

theorem s18a56u0 : After 18 56 0 17 :=
  after_end 56 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a56u0)

theorem row18a56n1 : Block 18 56 1 :=
  after_row 56 17 (by decide) s18a56u0

theorem row18a55n2 : Block 18 55 2 :=
  @merge 18 55 1 1 row18a55n1 row18a56n1

theorem row18a54n3 : Block 18 54 3 :=
  @merge 18 54 1 2 row18a54n1 row18a55n2

theorem s18a57u0 : After 18 57 0 17 :=
  after_end 57 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a57u0)

theorem row18a57n1 : Block 18 57 1 :=
  after_row 57 17 (by decide) s18a57u0

theorem s18a58u0 : After 18 58 0 17 :=
  after_end 58 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a58u0)

theorem row18a58n1 : Block 18 58 1 :=
  after_row 58 17 (by decide) s18a58u0

theorem s18a59u0 : After 18 59 0 17 :=
  after_end 59 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a59u0)

theorem row18a59n1 : Block 18 59 1 :=
  after_row 59 17 (by decide) s18a59u0

theorem row18a58n2 : Block 18 58 2 :=
  @merge 18 58 1 1 row18a58n1 row18a59n1

theorem row18a57n3 : Block 18 57 3 :=
  @merge 18 57 1 2 row18a57n1 row18a58n2

theorem row18a54n6 : Block 18 54 6 :=
  @merge 18 54 3 3 row18a54n3 row18a57n3

theorem row18a49n11 : Block 18 49 11 :=
  @merge 18 49 5 6 row18a49n5 row18a54n6

theorem row18a38n22 : Block 18 38 22 :=
  @merge 18 38 11 11 row18a38n11 row18a49n11

theorem s18a60u0 : After 18 60 0 17 :=
  after_end 60 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a60u0)

theorem row18a60n1 : Block 18 60 1 :=
  after_row 60 17 (by decide) s18a60u0

theorem s18a61u0 : After 18 61 0 17 :=
  after_end 61 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a61u0)

theorem row18a61n1 : Block 18 61 1 :=
  after_row 61 17 (by decide) s18a61u0

theorem row18a60n2 : Block 18 60 2 :=
  @merge 18 60 1 1 row18a60n1 row18a61n1

theorem s18a62u0 : After 18 62 0 17 :=
  after_end 62 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a62u0)

theorem row18a62n1 : Block 18 62 1 :=
  after_row 62 17 (by decide) s18a62u0

theorem s18a63u0 : After 18 63 0 17 :=
  after_end 63 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a63u0)

theorem row18a63n1 : Block 18 63 1 :=
  after_row 63 17 (by decide) s18a63u0

theorem s18a64u0 : After 18 64 0 17 :=
  after_end 64 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a64u0)

theorem row18a64n1 : Block 18 64 1 :=
  after_row 64 17 (by decide) s18a64u0

theorem row18a63n2 : Block 18 63 2 :=
  @merge 18 63 1 1 row18a63n1 row18a64n1

theorem row18a62n3 : Block 18 62 3 :=
  @merge 18 62 1 2 row18a62n1 row18a63n2

theorem row18a60n5 : Block 18 60 5 :=
  @merge 18 60 2 3 row18a60n2 row18a62n3

theorem s18a65u0 : After 18 65 0 17 :=
  after_end 65 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a65u0)

theorem row18a65n1 : Block 18 65 1 :=
  after_row 65 17 (by decide) s18a65u0

theorem s18a66u0 : After 18 66 0 17 :=
  after_end 66 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a66u0)

theorem row18a66n1 : Block 18 66 1 :=
  after_row 66 17 (by decide) s18a66u0

theorem s18a67u0 : After 18 67 0 17 :=
  after_end 67 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a67u0)

theorem row18a67n1 : Block 18 67 1 :=
  after_row 67 17 (by decide) s18a67u0

theorem row18a66n2 : Block 18 66 2 :=
  @merge 18 66 1 1 row18a66n1 row18a67n1

theorem row18a65n3 : Block 18 65 3 :=
  @merge 18 65 1 2 row18a65n1 row18a66n2

theorem s18a68u0 : After 18 68 0 17 :=
  after_end 68 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a68u0)

theorem row18a68n1 : Block 18 68 1 :=
  after_row 68 17 (by decide) s18a68u0

theorem s18a69u0 : After 18 69 0 17 :=
  after_end 69 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a69u0)

theorem row18a69n1 : Block 18 69 1 :=
  after_row 69 17 (by decide) s18a69u0

theorem s18a70u0 : After 18 70 0 17 :=
  after_end 70 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a70u0)

theorem row18a70n1 : Block 18 70 1 :=
  after_row 70 17 (by decide) s18a70u0

theorem row18a69n2 : Block 18 69 2 :=
  @merge 18 69 1 1 row18a69n1 row18a70n1

theorem row18a68n3 : Block 18 68 3 :=
  @merge 18 68 1 2 row18a68n1 row18a69n2

theorem row18a65n6 : Block 18 65 6 :=
  @merge 18 65 3 3 row18a65n3 row18a68n3

theorem row18a60n11 : Block 18 60 11 :=
  @merge 18 60 5 6 row18a60n5 row18a65n6

theorem s18a71u0 : After 18 71 0 17 :=
  after_end 71 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a71u0)

theorem row18a71n1 : Block 18 71 1 :=
  after_row 71 17 (by decide) s18a71u0

theorem s18a72u0 : After 18 72 0 17 :=
  after_end 72 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a72u0)

theorem row18a72n1 : Block 18 72 1 :=
  after_row 72 17 (by decide) s18a72u0

theorem s18a73u0 : After 18 73 0 17 :=
  after_end 73 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a73u0)

theorem row18a73n1 : Block 18 73 1 :=
  after_row 73 17 (by decide) s18a73u0

theorem row18a72n2 : Block 18 72 2 :=
  @merge 18 72 1 1 row18a72n1 row18a73n1

theorem row18a71n3 : Block 18 71 3 :=
  @merge 18 71 1 2 row18a71n1 row18a72n2

theorem s18a74u0 : After 18 74 0 17 :=
  after_end 74 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a74u0)

theorem row18a74n1 : Block 18 74 1 :=
  after_row 74 17 (by decide) s18a74u0

theorem s18a75u0 : After 18 75 0 17 :=
  after_end 75 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a75u0)

theorem row18a75n1 : Block 18 75 1 :=
  after_row 75 17 (by decide) s18a75u0

theorem s18a76u0 : After 18 76 0 17 :=
  after_end 76 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a76u0)

theorem row18a76n1 : Block 18 76 1 :=
  after_row 76 17 (by decide) s18a76u0

theorem row18a75n2 : Block 18 75 2 :=
  @merge 18 75 1 1 row18a75n1 row18a76n1

theorem row18a74n3 : Block 18 74 3 :=
  @merge 18 74 1 2 row18a74n1 row18a75n2

theorem row18a71n6 : Block 18 71 6 :=
  @merge 18 71 3 3 row18a71n3 row18a74n3

theorem s18a77u0 : After 18 77 0 17 :=
  after_end 77 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a77u0)

theorem row18a77n1 : Block 18 77 1 :=
  after_row 77 17 (by decide) s18a77u0

theorem s18a78u0 : After 18 78 0 17 :=
  after_end 78 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a78u0)

theorem row18a78n1 : Block 18 78 1 :=
  after_row 78 17 (by decide) s18a78u0

theorem s18a79u0 : After 18 79 0 17 :=
  after_end 79 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a79u0)

theorem row18a79n1 : Block 18 79 1 :=
  after_row 79 17 (by decide) s18a79u0

theorem row18a78n2 : Block 18 78 2 :=
  @merge 18 78 1 1 row18a78n1 row18a79n1

theorem row18a77n3 : Block 18 77 3 :=
  @merge 18 77 1 2 row18a77n1 row18a78n2

theorem s18a80u0 : After 18 80 0 17 :=
  after_end 80 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a80u0)

theorem row18a80n1 : Block 18 80 1 :=
  after_row 80 17 (by decide) s18a80u0

theorem s18a81u0 : After 18 81 0 17 :=
  after_end 81 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a81u0)

theorem row18a81n1 : Block 18 81 1 :=
  after_row 81 17 (by decide) s18a81u0

theorem s18a82u0 : After 18 82 0 17 :=
  after_end 82 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a82u0)

theorem row18a82n1 : Block 18 82 1 :=
  after_row 82 17 (by decide) s18a82u0

theorem row18a81n2 : Block 18 81 2 :=
  @merge 18 81 1 1 row18a81n1 row18a82n1

theorem row18a80n3 : Block 18 80 3 :=
  @merge 18 80 1 2 row18a80n1 row18a81n2

theorem row18a77n6 : Block 18 77 6 :=
  @merge 18 77 3 3 row18a77n3 row18a80n3

theorem row18a71n12 : Block 18 71 12 :=
  @merge 18 71 6 6 row18a71n6 row18a77n6

theorem row18a60n23 : Block 18 60 23 :=
  @merge 18 60 11 12 row18a60n11 row18a71n12

theorem row18a38n45 : Block 18 38 45 :=
  @merge 18 38 22 23 row18a38n22 row18a60n23

theorem s18a83u0 : After 18 83 0 17 :=
  after_end 83 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a83u0)

theorem row18a83n1 : Block 18 83 1 :=
  after_row 83 17 (by decide) s18a83u0

theorem s18a84u0 : After 18 84 0 17 :=
  after_end 84 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a84u0)

theorem row18a84n1 : Block 18 84 1 :=
  after_row 84 17 (by decide) s18a84u0

theorem row18a83n2 : Block 18 83 2 :=
  @merge 18 83 1 1 row18a83n1 row18a84n1

theorem s18a85u0 : After 18 85 0 17 :=
  after_end 85 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a85u0)

theorem row18a85n1 : Block 18 85 1 :=
  after_row 85 17 (by decide) s18a85u0

theorem s18a86u0 : After 18 86 0 17 :=
  after_end 86 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a86u0)

theorem row18a86n1 : Block 18 86 1 :=
  after_row 86 17 (by decide) s18a86u0

theorem s18a87u0 : After 18 87 0 17 :=
  after_end 87 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a87u0)

theorem row18a87n1 : Block 18 87 1 :=
  after_row 87 17 (by decide) s18a87u0

theorem row18a86n2 : Block 18 86 2 :=
  @merge 18 86 1 1 row18a86n1 row18a87n1

theorem row18a85n3 : Block 18 85 3 :=
  @merge 18 85 1 2 row18a85n1 row18a86n2

theorem row18a83n5 : Block 18 83 5 :=
  @merge 18 83 2 3 row18a83n2 row18a85n3

theorem s18a88u0 : After 18 88 0 17 :=
  after_end 88 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a88u0)

theorem row18a88n1 : Block 18 88 1 :=
  after_row 88 17 (by decide) s18a88u0

theorem s18a89u0 : After 18 89 0 17 :=
  after_end 89 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a89u0)

theorem row18a89n1 : Block 18 89 1 :=
  after_row 89 17 (by decide) s18a89u0

theorem s18a90u0 : After 18 90 0 17 :=
  after_end 90 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a90u0)

theorem row18a90n1 : Block 18 90 1 :=
  after_row 90 17 (by decide) s18a90u0

theorem row18a89n2 : Block 18 89 2 :=
  @merge 18 89 1 1 row18a89n1 row18a90n1

theorem row18a88n3 : Block 18 88 3 :=
  @merge 18 88 1 2 row18a88n1 row18a89n2

theorem s18a91u0 : After 18 91 0 17 :=
  after_end 91 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a91u0)

theorem row18a91n1 : Block 18 91 1 :=
  after_row 91 17 (by decide) s18a91u0

theorem s18a92u0 : After 18 92 0 17 :=
  after_end 92 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a92u0)

theorem row18a92n1 : Block 18 92 1 :=
  after_row 92 17 (by decide) s18a92u0

theorem s18a93u0 : After 18 93 0 17 :=
  after_end 93 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a93u0)

theorem row18a93n1 : Block 18 93 1 :=
  after_row 93 17 (by decide) s18a93u0

theorem row18a92n2 : Block 18 92 2 :=
  @merge 18 92 1 1 row18a92n1 row18a93n1

theorem row18a91n3 : Block 18 91 3 :=
  @merge 18 91 1 2 row18a91n1 row18a92n2

theorem row18a88n6 : Block 18 88 6 :=
  @merge 18 88 3 3 row18a88n3 row18a91n3

theorem row18a83n11 : Block 18 83 11 :=
  @merge 18 83 5 6 row18a83n5 row18a88n6

theorem s18a94u0 : After 18 94 0 17 :=
  after_end 94 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a94u0)

theorem row18a94n1 : Block 18 94 1 :=
  after_row 94 17 (by decide) s18a94u0

theorem s18a95u0 : After 18 95 0 17 :=
  after_end 95 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a95u0)

theorem row18a95n1 : Block 18 95 1 :=
  after_row 95 17 (by decide) s18a95u0

theorem row18a94n2 : Block 18 94 2 :=
  @merge 18 94 1 1 row18a94n1 row18a95n1

theorem s18a96u0 : After 18 96 0 17 :=
  after_end 96 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a96u0)

theorem row18a96n1 : Block 18 96 1 :=
  after_row 96 17 (by decide) s18a96u0

theorem s18a97u0 : After 18 97 0 17 :=
  after_end 97 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a97u0)

theorem row18a97n1 : Block 18 97 1 :=
  after_row 97 17 (by decide) s18a97u0

theorem s18a98u0 : After 18 98 0 17 :=
  after_end 98 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a98u0)

theorem row18a98n1 : Block 18 98 1 :=
  after_row 98 17 (by decide) s18a98u0

theorem row18a97n2 : Block 18 97 2 :=
  @merge 18 97 1 1 row18a97n1 row18a98n1

theorem row18a96n3 : Block 18 96 3 :=
  @merge 18 96 1 2 row18a96n1 row18a97n2

theorem row18a94n5 : Block 18 94 5 :=
  @merge 18 94 2 3 row18a94n2 row18a96n3

theorem s18a99u0 : After 18 99 0 17 :=
  after_end 99 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a99u0)

theorem row18a99n1 : Block 18 99 1 :=
  after_row 99 17 (by decide) s18a99u0

theorem s18a100u0 : After 18 100 0 17 :=
  after_end 100 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a100u0)

theorem row18a100n1 : Block 18 100 1 :=
  after_row 100 17 (by decide) s18a100u0

theorem s18a101u0 : After 18 101 0 17 :=
  after_end 101 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a101u0)

theorem row18a101n1 : Block 18 101 1 :=
  after_row 101 17 (by decide) s18a101u0

theorem row18a100n2 : Block 18 100 2 :=
  @merge 18 100 1 1 row18a100n1 row18a101n1

theorem row18a99n3 : Block 18 99 3 :=
  @merge 18 99 1 2 row18a99n1 row18a100n2

theorem s18a102u0 : After 18 102 0 17 :=
  after_end 102 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a102u0)

theorem row18a102n1 : Block 18 102 1 :=
  after_row 102 17 (by decide) s18a102u0

theorem s18a103u0 : After 18 103 0 17 :=
  after_end 103 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a103u0)

theorem row18a103n1 : Block 18 103 1 :=
  after_row 103 17 (by decide) s18a103u0

theorem s18a104u0 : After 18 104 0 17 :=
  after_end 104 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a104u0)

theorem row18a104n1 : Block 18 104 1 :=
  after_row 104 17 (by decide) s18a104u0

theorem row18a103n2 : Block 18 103 2 :=
  @merge 18 103 1 1 row18a103n1 row18a104n1

theorem row18a102n3 : Block 18 102 3 :=
  @merge 18 102 1 2 row18a102n1 row18a103n2

theorem row18a99n6 : Block 18 99 6 :=
  @merge 18 99 3 3 row18a99n3 row18a102n3

theorem row18a94n11 : Block 18 94 11 :=
  @merge 18 94 5 6 row18a94n5 row18a99n6

theorem row18a83n22 : Block 18 83 22 :=
  @merge 18 83 11 11 row18a83n11 row18a94n11

theorem s18a105u0 : After 18 105 0 17 :=
  after_end 105 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a105u0)

theorem row18a105n1 : Block 18 105 1 :=
  after_row 105 17 (by decide) s18a105u0

theorem s18a106u0 : After 18 106 0 17 :=
  after_end 106 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a106u0)

theorem row18a106n1 : Block 18 106 1 :=
  after_row 106 17 (by decide) s18a106u0

theorem row18a105n2 : Block 18 105 2 :=
  @merge 18 105 1 1 row18a105n1 row18a106n1

theorem s18a107u0 : After 18 107 0 17 :=
  after_end 107 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a107u0)

theorem row18a107n1 : Block 18 107 1 :=
  after_row 107 17 (by decide) s18a107u0

theorem s18a108u0 : After 18 108 0 17 :=
  after_end 108 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a108u0)

theorem row18a108n1 : Block 18 108 1 :=
  after_row 108 17 (by decide) s18a108u0

theorem s18a109u0 : After 18 109 0 17 :=
  after_end 109 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a109u0)

theorem row18a109n1 : Block 18 109 1 :=
  after_row 109 17 (by decide) s18a109u0

theorem row18a108n2 : Block 18 108 2 :=
  @merge 18 108 1 1 row18a108n1 row18a109n1

theorem row18a107n3 : Block 18 107 3 :=
  @merge 18 107 1 2 row18a107n1 row18a108n2

theorem row18a105n5 : Block 18 105 5 :=
  @merge 18 105 2 3 row18a105n2 row18a107n3

theorem s18a110u0 : After 18 110 0 17 :=
  after_end 110 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a110u0)

theorem row18a110n1 : Block 18 110 1 :=
  after_row 110 17 (by decide) s18a110u0

theorem s18a111u0 : After 18 111 0 17 :=
  after_end 111 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a111u0)

theorem row18a111n1 : Block 18 111 1 :=
  after_row 111 17 (by decide) s18a111u0

theorem s18a112u0 : After 18 112 0 17 :=
  after_end 112 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a112u0)

theorem row18a112n1 : Block 18 112 1 :=
  after_row 112 17 (by decide) s18a112u0

theorem row18a111n2 : Block 18 111 2 :=
  @merge 18 111 1 1 row18a111n1 row18a112n1

theorem row18a110n3 : Block 18 110 3 :=
  @merge 18 110 1 2 row18a110n1 row18a111n2

theorem s18a113u0 : After 18 113 0 17 :=
  after_end 113 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a113u0)

theorem row18a113n1 : Block 18 113 1 :=
  after_row 113 17 (by decide) s18a113u0

theorem s18a114u0 : After 18 114 0 17 :=
  after_end 114 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a114u0)

theorem row18a114n1 : Block 18 114 1 :=
  after_row 114 17 (by decide) s18a114u0

theorem s18a115u0 : After 18 115 0 17 :=
  after_end 115 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a115u0)

theorem row18a115n1 : Block 18 115 1 :=
  after_row 115 17 (by decide) s18a115u0

theorem row18a114n2 : Block 18 114 2 :=
  @merge 18 114 1 1 row18a114n1 row18a115n1

theorem row18a113n3 : Block 18 113 3 :=
  @merge 18 113 1 2 row18a113n1 row18a114n2

theorem row18a110n6 : Block 18 110 6 :=
  @merge 18 110 3 3 row18a110n3 row18a113n3

theorem row18a105n11 : Block 18 105 11 :=
  @merge 18 105 5 6 row18a105n5 row18a110n6

theorem s18a116u0 : After 18 116 0 17 :=
  after_end 116 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a116u0)

theorem row18a116n1 : Block 18 116 1 :=
  after_row 116 17 (by decide) s18a116u0

theorem s18a117u0 : After 18 117 0 17 :=
  after_end 117 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a117u0)

theorem row18a117n1 : Block 18 117 1 :=
  after_row 117 17 (by decide) s18a117u0

theorem s18a118u0 : After 18 118 0 17 :=
  after_end 118 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a118u0)

theorem row18a118n1 : Block 18 118 1 :=
  after_row 118 17 (by decide) s18a118u0

theorem row18a117n2 : Block 18 117 2 :=
  @merge 18 117 1 1 row18a117n1 row18a118n1

theorem row18a116n3 : Block 18 116 3 :=
  @merge 18 116 1 2 row18a116n1 row18a117n2

theorem s18a119u0 : After 18 119 0 17 :=
  after_end 119 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a119u0)

theorem row18a119n1 : Block 18 119 1 :=
  after_row 119 17 (by decide) s18a119u0

theorem s18a120u0 : After 18 120 0 17 :=
  after_end 120 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a120u0)

theorem row18a120n1 : Block 18 120 1 :=
  after_row 120 17 (by decide) s18a120u0

theorem s18a121u0 : After 18 121 0 17 :=
  after_end 121 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a121u0)

theorem row18a121n1 : Block 18 121 1 :=
  after_row 121 17 (by decide) s18a121u0

theorem row18a120n2 : Block 18 120 2 :=
  @merge 18 120 1 1 row18a120n1 row18a121n1

theorem row18a119n3 : Block 18 119 3 :=
  @merge 18 119 1 2 row18a119n1 row18a120n2

theorem row18a116n6 : Block 18 116 6 :=
  @merge 18 116 3 3 row18a116n3 row18a119n3

theorem s18a122u0 : After 18 122 0 17 :=
  after_end 122 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a122u0)

theorem row18a122n1 : Block 18 122 1 :=
  after_row 122 17 (by decide) s18a122u0

theorem s18a123u0 : After 18 123 0 17 :=
  after_end 123 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a123u0)

theorem row18a123n1 : Block 18 123 1 :=
  after_row 123 17 (by decide) s18a123u0

theorem s18a124u0 : After 18 124 0 17 :=
  after_end 124 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a124u0)

theorem row18a124n1 : Block 18 124 1 :=
  after_row 124 17 (by decide) s18a124u0

theorem row18a123n2 : Block 18 123 2 :=
  @merge 18 123 1 1 row18a123n1 row18a124n1

theorem row18a122n3 : Block 18 122 3 :=
  @merge 18 122 1 2 row18a122n1 row18a123n2

theorem s18a125u0 : After 18 125 0 17 :=
  after_end 125 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a125u0)

theorem row18a125n1 : Block 18 125 1 :=
  after_row 125 17 (by decide) s18a125u0

theorem s18a126u0 : After 18 126 0 17 :=
  after_end 126 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a126u0)

theorem row18a126n1 : Block 18 126 1 :=
  after_row 126 17 (by decide) s18a126u0

theorem s18a127u0 : After 18 127 0 17 :=
  after_end 127 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a127u0)

theorem row18a127n1 : Block 18 127 1 :=
  after_row 127 17 (by decide) s18a127u0

theorem row18a126n2 : Block 18 126 2 :=
  @merge 18 126 1 1 row18a126n1 row18a127n1

theorem row18a125n3 : Block 18 125 3 :=
  @merge 18 125 1 2 row18a125n1 row18a126n2

theorem row18a122n6 : Block 18 122 6 :=
  @merge 18 122 3 3 row18a122n3 row18a125n3

theorem row18a116n12 : Block 18 116 12 :=
  @merge 18 116 6 6 row18a116n6 row18a122n6

theorem row18a105n23 : Block 18 105 23 :=
  @merge 18 105 11 12 row18a105n11 row18a116n12

theorem row18a83n45 : Block 18 83 45 :=
  @merge 18 83 22 23 row18a83n22 row18a105n23

theorem row18a38n90 : Block 18 38 90 :=
  @merge 18 38 45 45 row18a38n45 row18a83n45

theorem s18a128u0 : After 18 128 0 17 :=
  after_end 128 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a128u0)

theorem row18a128n1 : Block 18 128 1 :=
  after_row 128 17 (by decide) s18a128u0

theorem s18a129u0 : After 18 129 0 17 :=
  after_end 129 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a129u0)

theorem row18a129n1 : Block 18 129 1 :=
  after_row 129 17 (by decide) s18a129u0

theorem row18a128n2 : Block 18 128 2 :=
  @merge 18 128 1 1 row18a128n1 row18a129n1

theorem s18a130u0 : After 18 130 0 17 :=
  after_end 130 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a130u0)

theorem row18a130n1 : Block 18 130 1 :=
  after_row 130 17 (by decide) s18a130u0

theorem s18a131u0 : After 18 131 0 17 :=
  after_end 131 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a131u0)

theorem row18a131n1 : Block 18 131 1 :=
  after_row 131 17 (by decide) s18a131u0

theorem s18a132u0 : After 18 132 0 17 :=
  after_end 132 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a132u0)

theorem row18a132n1 : Block 18 132 1 :=
  after_row 132 17 (by decide) s18a132u0

theorem row18a131n2 : Block 18 131 2 :=
  @merge 18 131 1 1 row18a131n1 row18a132n1

theorem row18a130n3 : Block 18 130 3 :=
  @merge 18 130 1 2 row18a130n1 row18a131n2

theorem row18a128n5 : Block 18 128 5 :=
  @merge 18 128 2 3 row18a128n2 row18a130n3

theorem s18a133u0 : After 18 133 0 17 :=
  after_end 133 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a133u0)

theorem row18a133n1 : Block 18 133 1 :=
  after_row 133 17 (by decide) s18a133u0

theorem s18a134u0 : After 18 134 0 17 :=
  after_end 134 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a134u0)

theorem row18a134n1 : Block 18 134 1 :=
  after_row 134 17 (by decide) s18a134u0

theorem s18a135u0 : After 18 135 0 17 :=
  after_end 135 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a135u0)

theorem row18a135n1 : Block 18 135 1 :=
  after_row 135 17 (by decide) s18a135u0

theorem row18a134n2 : Block 18 134 2 :=
  @merge 18 134 1 1 row18a134n1 row18a135n1

theorem row18a133n3 : Block 18 133 3 :=
  @merge 18 133 1 2 row18a133n1 row18a134n2

theorem s18a136u0 : After 18 136 0 17 :=
  after_end 136 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a136u0)

theorem row18a136n1 : Block 18 136 1 :=
  after_row 136 17 (by decide) s18a136u0

theorem s18a137u0 : After 18 137 0 17 :=
  after_end 137 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a137u0)

theorem row18a137n1 : Block 18 137 1 :=
  after_row 137 17 (by decide) s18a137u0

theorem s18a138u0 : After 18 138 0 17 :=
  after_end 138 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a138u0)

theorem row18a138n1 : Block 18 138 1 :=
  after_row 138 17 (by decide) s18a138u0

theorem row18a137n2 : Block 18 137 2 :=
  @merge 18 137 1 1 row18a137n1 row18a138n1

theorem row18a136n3 : Block 18 136 3 :=
  @merge 18 136 1 2 row18a136n1 row18a137n2

theorem row18a133n6 : Block 18 133 6 :=
  @merge 18 133 3 3 row18a133n3 row18a136n3

theorem row18a128n11 : Block 18 128 11 :=
  @merge 18 128 5 6 row18a128n5 row18a133n6

theorem s18a139u0 : After 18 139 0 17 :=
  after_end 139 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a139u0)

theorem row18a139n1 : Block 18 139 1 :=
  after_row 139 17 (by decide) s18a139u0

theorem s18a140u0 : After 18 140 0 17 :=
  after_end 140 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a140u0)

theorem row18a140n1 : Block 18 140 1 :=
  after_row 140 17 (by decide) s18a140u0

theorem row18a139n2 : Block 18 139 2 :=
  @merge 18 139 1 1 row18a139n1 row18a140n1

theorem s18a141u0 : After 18 141 0 17 :=
  after_end 141 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a141u0)

theorem row18a141n1 : Block 18 141 1 :=
  after_row 141 17 (by decide) s18a141u0

theorem s18a142u0 : After 18 142 0 17 :=
  after_end 142 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a142u0)

theorem row18a142n1 : Block 18 142 1 :=
  after_row 142 17 (by decide) s18a142u0

theorem s18a143u0 : After 18 143 0 17 :=
  after_end 143 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a143u0)

theorem row18a143n1 : Block 18 143 1 :=
  after_row 143 17 (by decide) s18a143u0

theorem row18a142n2 : Block 18 142 2 :=
  @merge 18 142 1 1 row18a142n1 row18a143n1

theorem row18a141n3 : Block 18 141 3 :=
  @merge 18 141 1 2 row18a141n1 row18a142n2

theorem row18a139n5 : Block 18 139 5 :=
  @merge 18 139 2 3 row18a139n2 row18a141n3

theorem s18a144u0 : After 18 144 0 17 :=
  after_end 144 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a144u0)

theorem row18a144n1 : Block 18 144 1 :=
  after_row 144 17 (by decide) s18a144u0

theorem s18a145u0 : After 18 145 0 17 :=
  after_end 145 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a145u0)

theorem row18a145n1 : Block 18 145 1 :=
  after_row 145 17 (by decide) s18a145u0

theorem s18a146u0 : After 18 146 0 17 :=
  after_end 146 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a146u0)

theorem row18a146n1 : Block 18 146 1 :=
  after_row 146 17 (by decide) s18a146u0

theorem row18a145n2 : Block 18 145 2 :=
  @merge 18 145 1 1 row18a145n1 row18a146n1

theorem row18a144n3 : Block 18 144 3 :=
  @merge 18 144 1 2 row18a144n1 row18a145n2

theorem s18a147u0 : After 18 147 0 17 :=
  after_end 147 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a147u0)

theorem row18a147n1 : Block 18 147 1 :=
  after_row 147 17 (by decide) s18a147u0

theorem s18a148u0 : After 18 148 0 17 :=
  after_end 148 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a148u0)

theorem row18a148n1 : Block 18 148 1 :=
  after_row 148 17 (by decide) s18a148u0

theorem s18a149u0 : After 18 149 0 17 :=
  after_end 149 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a149u0)

theorem row18a149n1 : Block 18 149 1 :=
  after_row 149 17 (by decide) s18a149u0

theorem row18a148n2 : Block 18 148 2 :=
  @merge 18 148 1 1 row18a148n1 row18a149n1

theorem row18a147n3 : Block 18 147 3 :=
  @merge 18 147 1 2 row18a147n1 row18a148n2

theorem row18a144n6 : Block 18 144 6 :=
  @merge 18 144 3 3 row18a144n3 row18a147n3

theorem row18a139n11 : Block 18 139 11 :=
  @merge 18 139 5 6 row18a139n5 row18a144n6

theorem row18a128n22 : Block 18 128 22 :=
  @merge 18 128 11 11 row18a128n11 row18a139n11

theorem s18a150u0 : After 18 150 0 17 :=
  after_end 150 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a150u0)

theorem row18a150n1 : Block 18 150 1 :=
  after_row 150 17 (by decide) s18a150u0

theorem s18a151u0 : After 18 151 0 17 :=
  after_end 151 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a151u0)

theorem row18a151n1 : Block 18 151 1 :=
  after_row 151 17 (by decide) s18a151u0

theorem row18a150n2 : Block 18 150 2 :=
  @merge 18 150 1 1 row18a150n1 row18a151n1

theorem s18a152u0 : After 18 152 0 17 :=
  after_end 152 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a152u0)

theorem row18a152n1 : Block 18 152 1 :=
  after_row 152 17 (by decide) s18a152u0

theorem s18a153u0 : After 18 153 0 17 :=
  after_end 153 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a153u0)

theorem row18a153n1 : Block 18 153 1 :=
  after_row 153 17 (by decide) s18a153u0

theorem s18a154u0 : After 18 154 0 17 :=
  after_end 154 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a154u0)

theorem row18a154n1 : Block 18 154 1 :=
  after_row 154 17 (by decide) s18a154u0

theorem row18a153n2 : Block 18 153 2 :=
  @merge 18 153 1 1 row18a153n1 row18a154n1

theorem row18a152n3 : Block 18 152 3 :=
  @merge 18 152 1 2 row18a152n1 row18a153n2

theorem row18a150n5 : Block 18 150 5 :=
  @merge 18 150 2 3 row18a150n2 row18a152n3

theorem s18a155u0 : After 18 155 0 17 :=
  after_end 155 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a155u0)

theorem row18a155n1 : Block 18 155 1 :=
  after_row 155 17 (by decide) s18a155u0

theorem s18a156u0 : After 18 156 0 17 :=
  after_end 156 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a156u0)

theorem row18a156n1 : Block 18 156 1 :=
  after_row 156 17 (by decide) s18a156u0

theorem s18a157u0 : After 18 157 0 17 :=
  after_end 157 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a157u0)

theorem row18a157n1 : Block 18 157 1 :=
  after_row 157 17 (by decide) s18a157u0

theorem row18a156n2 : Block 18 156 2 :=
  @merge 18 156 1 1 row18a156n1 row18a157n1

theorem row18a155n3 : Block 18 155 3 :=
  @merge 18 155 1 2 row18a155n1 row18a156n2

theorem s18a158u0 : After 18 158 0 17 :=
  after_end 158 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a158u0)

theorem row18a158n1 : Block 18 158 1 :=
  after_row 158 17 (by decide) s18a158u0

theorem s18a159u0 : After 18 159 0 17 :=
  after_end 159 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a159u0)

theorem row18a159n1 : Block 18 159 1 :=
  after_row 159 17 (by decide) s18a159u0

theorem s18a160u0 : After 18 160 0 17 :=
  after_end 160 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a160u0)

theorem row18a160n1 : Block 18 160 1 :=
  after_row 160 17 (by decide) s18a160u0

theorem row18a159n2 : Block 18 159 2 :=
  @merge 18 159 1 1 row18a159n1 row18a160n1

theorem row18a158n3 : Block 18 158 3 :=
  @merge 18 158 1 2 row18a158n1 row18a159n2

theorem row18a155n6 : Block 18 155 6 :=
  @merge 18 155 3 3 row18a155n3 row18a158n3

theorem row18a150n11 : Block 18 150 11 :=
  @merge 18 150 5 6 row18a150n5 row18a155n6

theorem s18a161u0 : After 18 161 0 17 :=
  after_end 161 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a161u0)

theorem row18a161n1 : Block 18 161 1 :=
  after_row 161 17 (by decide) s18a161u0

theorem s18a162u0 : After 18 162 0 17 :=
  after_end 162 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a162u0)

theorem row18a162n1 : Block 18 162 1 :=
  after_row 162 17 (by decide) s18a162u0

theorem s18a163u0 : After 18 163 0 17 :=
  after_end 163 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a163u0)

theorem row18a163n1 : Block 18 163 1 :=
  after_row 163 17 (by decide) s18a163u0

theorem row18a162n2 : Block 18 162 2 :=
  @merge 18 162 1 1 row18a162n1 row18a163n1

theorem row18a161n3 : Block 18 161 3 :=
  @merge 18 161 1 2 row18a161n1 row18a162n2

theorem s18a164u0 : After 18 164 0 17 :=
  after_end 164 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a164u0)

theorem row18a164n1 : Block 18 164 1 :=
  after_row 164 17 (by decide) s18a164u0

theorem s18a165u0 : After 18 165 0 17 :=
  after_end 165 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a165u0)

theorem row18a165n1 : Block 18 165 1 :=
  after_row 165 17 (by decide) s18a165u0

theorem s18a166u0 : After 18 166 0 17 :=
  after_end 166 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a166u0)

theorem row18a166n1 : Block 18 166 1 :=
  after_row 166 17 (by decide) s18a166u0

theorem row18a165n2 : Block 18 165 2 :=
  @merge 18 165 1 1 row18a165n1 row18a166n1

theorem row18a164n3 : Block 18 164 3 :=
  @merge 18 164 1 2 row18a164n1 row18a165n2

theorem row18a161n6 : Block 18 161 6 :=
  @merge 18 161 3 3 row18a161n3 row18a164n3

theorem s18a167u0 : After 18 167 0 17 :=
  after_end 167 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a167u0)

theorem row18a167n1 : Block 18 167 1 :=
  after_row 167 17 (by decide) s18a167u0

theorem s18a168u0 : After 18 168 0 17 :=
  after_end 168 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a168u0)

theorem row18a168n1 : Block 18 168 1 :=
  after_row 168 17 (by decide) s18a168u0

theorem s18a169u0 : After 18 169 0 17 :=
  after_end 169 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a169u0)

theorem row18a169n1 : Block 18 169 1 :=
  after_row 169 17 (by decide) s18a169u0

theorem row18a168n2 : Block 18 168 2 :=
  @merge 18 168 1 1 row18a168n1 row18a169n1

theorem row18a167n3 : Block 18 167 3 :=
  @merge 18 167 1 2 row18a167n1 row18a168n2

theorem s18a170u0 : After 18 170 0 17 :=
  after_end 170 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a170u0)

theorem row18a170n1 : Block 18 170 1 :=
  after_row 170 17 (by decide) s18a170u0

theorem s18a171u0 : After 18 171 0 17 :=
  after_end 171 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a171u0)

theorem row18a171n1 : Block 18 171 1 :=
  after_row 171 17 (by decide) s18a171u0

theorem s18a172u0 : After 18 172 0 17 :=
  after_end 172 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a172u0)

theorem row18a172n1 : Block 18 172 1 :=
  after_row 172 17 (by decide) s18a172u0

theorem row18a171n2 : Block 18 171 2 :=
  @merge 18 171 1 1 row18a171n1 row18a172n1

theorem row18a170n3 : Block 18 170 3 :=
  @merge 18 170 1 2 row18a170n1 row18a171n2

theorem row18a167n6 : Block 18 167 6 :=
  @merge 18 167 3 3 row18a167n3 row18a170n3

theorem row18a161n12 : Block 18 161 12 :=
  @merge 18 161 6 6 row18a161n6 row18a167n6

theorem row18a150n23 : Block 18 150 23 :=
  @merge 18 150 11 12 row18a150n11 row18a161n12

theorem row18a128n45 : Block 18 128 45 :=
  @merge 18 128 22 23 row18a128n22 row18a150n23

theorem s18a173u0 : After 18 173 0 17 :=
  after_end 173 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a173u0)

theorem row18a173n1 : Block 18 173 1 :=
  after_row 173 17 (by decide) s18a173u0

theorem s18a174u0 : After 18 174 0 17 :=
  after_end 174 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a174u0)

theorem row18a174n1 : Block 18 174 1 :=
  after_row 174 17 (by decide) s18a174u0

theorem row18a173n2 : Block 18 173 2 :=
  @merge 18 173 1 1 row18a173n1 row18a174n1

theorem s18a175u0 : After 18 175 0 17 :=
  after_end 175 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a175u0)

theorem row18a175n1 : Block 18 175 1 :=
  after_row 175 17 (by decide) s18a175u0

theorem s18a176u0 : After 18 176 0 17 :=
  after_end 176 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a176u0)

theorem row18a176n1 : Block 18 176 1 :=
  after_row 176 17 (by decide) s18a176u0

theorem s18a177u0 : After 18 177 0 17 :=
  after_end 177 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a177u0)

theorem row18a177n1 : Block 18 177 1 :=
  after_row 177 17 (by decide) s18a177u0

theorem row18a176n2 : Block 18 176 2 :=
  @merge 18 176 1 1 row18a176n1 row18a177n1

theorem row18a175n3 : Block 18 175 3 :=
  @merge 18 175 1 2 row18a175n1 row18a176n2

theorem row18a173n5 : Block 18 173 5 :=
  @merge 18 173 2 3 row18a173n2 row18a175n3

theorem s18a178u0 : After 18 178 0 17 :=
  after_end 178 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a178u0)

theorem row18a178n1 : Block 18 178 1 :=
  after_row 178 17 (by decide) s18a178u0

theorem s18a179u0 : After 18 179 0 17 :=
  after_end 179 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a179u0)

theorem row18a179n1 : Block 18 179 1 :=
  after_row 179 17 (by decide) s18a179u0

theorem s18a180u0 : After 18 180 0 17 :=
  after_end 180 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a180u0)

theorem row18a180n1 : Block 18 180 1 :=
  after_row 180 17 (by decide) s18a180u0

theorem row18a179n2 : Block 18 179 2 :=
  @merge 18 179 1 1 row18a179n1 row18a180n1

theorem row18a178n3 : Block 18 178 3 :=
  @merge 18 178 1 2 row18a178n1 row18a179n2

theorem s18a181u0 : After 18 181 0 17 :=
  after_end 181 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a181u0)

theorem row18a181n1 : Block 18 181 1 :=
  after_row 181 17 (by decide) s18a181u0

theorem s18a182u0 : After 18 182 0 17 :=
  after_end 182 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a182u0)

theorem row18a182n1 : Block 18 182 1 :=
  after_row 182 17 (by decide) s18a182u0

theorem s18a183u0 : After 18 183 0 17 :=
  after_end 183 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a183u0)

theorem row18a183n1 : Block 18 183 1 :=
  after_row 183 17 (by decide) s18a183u0

theorem row18a182n2 : Block 18 182 2 :=
  @merge 18 182 1 1 row18a182n1 row18a183n1

theorem row18a181n3 : Block 18 181 3 :=
  @merge 18 181 1 2 row18a181n1 row18a182n2

theorem row18a178n6 : Block 18 178 6 :=
  @merge 18 178 3 3 row18a178n3 row18a181n3

theorem row18a173n11 : Block 18 173 11 :=
  @merge 18 173 5 6 row18a173n5 row18a178n6

theorem s18a184u0 : After 18 184 0 17 :=
  after_end 184 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a184u0)

theorem row18a184n1 : Block 18 184 1 :=
  after_row 184 17 (by decide) s18a184u0

theorem s18a185u0 : After 18 185 0 17 :=
  after_end 185 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a185u0)

theorem row18a185n1 : Block 18 185 1 :=
  after_row 185 17 (by decide) s18a185u0

theorem row18a184n2 : Block 18 184 2 :=
  @merge 18 184 1 1 row18a184n1 row18a185n1

theorem s18a186u0 : After 18 186 0 17 :=
  after_end 186 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a186u0)

theorem row18a186n1 : Block 18 186 1 :=
  after_row 186 17 (by decide) s18a186u0

theorem s18a187u0 : After 18 187 0 17 :=
  after_end 187 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a187u0)

theorem row18a187n1 : Block 18 187 1 :=
  after_row 187 17 (by decide) s18a187u0

theorem s18a188u0 : After 18 188 0 17 :=
  after_end 188 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a188u0)

theorem row18a188n1 : Block 18 188 1 :=
  after_row 188 17 (by decide) s18a188u0

theorem row18a187n2 : Block 18 187 2 :=
  @merge 18 187 1 1 row18a187n1 row18a188n1

theorem row18a186n3 : Block 18 186 3 :=
  @merge 18 186 1 2 row18a186n1 row18a187n2

theorem row18a184n5 : Block 18 184 5 :=
  @merge 18 184 2 3 row18a184n2 row18a186n3

theorem s18a189u0 : After 18 189 0 17 :=
  after_end 189 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a189u0)

theorem row18a189n1 : Block 18 189 1 :=
  after_row 189 17 (by decide) s18a189u0

theorem s18a190u0 : After 18 190 0 17 :=
  after_end 190 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a190u0)

theorem row18a190n1 : Block 18 190 1 :=
  after_row 190 17 (by decide) s18a190u0

theorem s18a191u0 : After 18 191 0 17 :=
  after_end 191 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a191u0)

theorem row18a191n1 : Block 18 191 1 :=
  after_row 191 17 (by decide) s18a191u0

theorem row18a190n2 : Block 18 190 2 :=
  @merge 18 190 1 1 row18a190n1 row18a191n1

theorem row18a189n3 : Block 18 189 3 :=
  @merge 18 189 1 2 row18a189n1 row18a190n2

theorem s18a192u0 : After 18 192 0 17 :=
  after_end 192 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a192u0)

theorem row18a192n1 : Block 18 192 1 :=
  after_row 192 17 (by decide) s18a192u0

theorem s18a193u0 : After 18 193 0 17 :=
  after_end 193 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a193u0)

theorem row18a193n1 : Block 18 193 1 :=
  after_row 193 17 (by decide) s18a193u0

theorem s18a194u0 : After 18 194 0 17 :=
  after_end 194 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a194u0)

theorem row18a194n1 : Block 18 194 1 :=
  after_row 194 17 (by decide) s18a194u0

theorem row18a193n2 : Block 18 193 2 :=
  @merge 18 193 1 1 row18a193n1 row18a194n1

theorem row18a192n3 : Block 18 192 3 :=
  @merge 18 192 1 2 row18a192n1 row18a193n2

theorem row18a189n6 : Block 18 189 6 :=
  @merge 18 189 3 3 row18a189n3 row18a192n3

theorem row18a184n11 : Block 18 184 11 :=
  @merge 18 184 5 6 row18a184n5 row18a189n6

theorem row18a173n22 : Block 18 173 22 :=
  @merge 18 173 11 11 row18a173n11 row18a184n11

theorem s18a195u0 : After 18 195 0 17 :=
  after_end 195 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a195u0)

theorem row18a195n1 : Block 18 195 1 :=
  after_row 195 17 (by decide) s18a195u0

theorem s18a196u0 : After 18 196 0 17 :=
  after_end 196 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a196u0)

theorem row18a196n1 : Block 18 196 1 :=
  after_row 196 17 (by decide) s18a196u0

theorem row18a195n2 : Block 18 195 2 :=
  @merge 18 195 1 1 row18a195n1 row18a196n1

theorem s18a197u0 : After 18 197 0 17 :=
  after_end 197 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a197u0)

theorem row18a197n1 : Block 18 197 1 :=
  after_row 197 17 (by decide) s18a197u0

theorem s18a198u0 : After 18 198 0 17 :=
  after_end 198 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a198u0)

theorem row18a198n1 : Block 18 198 1 :=
  after_row 198 17 (by decide) s18a198u0

theorem s18a199u0 : After 18 199 0 17 :=
  after_end 199 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a199u0)

theorem row18a199n1 : Block 18 199 1 :=
  after_row 199 17 (by decide) s18a199u0

theorem row18a198n2 : Block 18 198 2 :=
  @merge 18 198 1 1 row18a198n1 row18a199n1

theorem row18a197n3 : Block 18 197 3 :=
  @merge 18 197 1 2 row18a197n1 row18a198n2

theorem row18a195n5 : Block 18 195 5 :=
  @merge 18 195 2 3 row18a195n2 row18a197n3

theorem s18a200u0 : After 18 200 0 17 :=
  after_end 200 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a200u0)

theorem row18a200n1 : Block 18 200 1 :=
  after_row 200 17 (by decide) s18a200u0

theorem s18a201u0 : After 18 201 0 17 :=
  after_end 201 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a201u0)

theorem row18a201n1 : Block 18 201 1 :=
  after_row 201 17 (by decide) s18a201u0

theorem s18a202u0 : After 18 202 0 17 :=
  after_end 202 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a202u0)

theorem row18a202n1 : Block 18 202 1 :=
  after_row 202 17 (by decide) s18a202u0

theorem row18a201n2 : Block 18 201 2 :=
  @merge 18 201 1 1 row18a201n1 row18a202n1

theorem row18a200n3 : Block 18 200 3 :=
  @merge 18 200 1 2 row18a200n1 row18a201n2

theorem s18a203u0 : After 18 203 0 17 :=
  after_end 203 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a203u0)

theorem row18a203n1 : Block 18 203 1 :=
  after_row 203 17 (by decide) s18a203u0

theorem s18a204u0 : After 18 204 0 17 :=
  after_end 204 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a204u0)

theorem row18a204n1 : Block 18 204 1 :=
  after_row 204 17 (by decide) s18a204u0

theorem s18a205u0 : After 18 205 0 17 :=
  after_end 205 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a205u0)

theorem row18a205n1 : Block 18 205 1 :=
  after_row 205 17 (by decide) s18a205u0

theorem row18a204n2 : Block 18 204 2 :=
  @merge 18 204 1 1 row18a204n1 row18a205n1

theorem row18a203n3 : Block 18 203 3 :=
  @merge 18 203 1 2 row18a203n1 row18a204n2

theorem row18a200n6 : Block 18 200 6 :=
  @merge 18 200 3 3 row18a200n3 row18a203n3

theorem row18a195n11 : Block 18 195 11 :=
  @merge 18 195 5 6 row18a195n5 row18a200n6

theorem s18a206u0 : After 18 206 0 17 :=
  after_end 206 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a206u0)

theorem row18a206n1 : Block 18 206 1 :=
  after_row 206 17 (by decide) s18a206u0

theorem s18a207u0 : After 18 207 0 17 :=
  after_end 207 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a207u0)

theorem row18a207n1 : Block 18 207 1 :=
  after_row 207 17 (by decide) s18a207u0

theorem s18a208u0 : After 18 208 0 17 :=
  after_end 208 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a208u0)

theorem row18a208n1 : Block 18 208 1 :=
  after_row 208 17 (by decide) s18a208u0

theorem row18a207n2 : Block 18 207 2 :=
  @merge 18 207 1 1 row18a207n1 row18a208n1

theorem row18a206n3 : Block 18 206 3 :=
  @merge 18 206 1 2 row18a206n1 row18a207n2

theorem s18a209u0 : After 18 209 0 17 :=
  after_end 209 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a209u0)

theorem row18a209n1 : Block 18 209 1 :=
  after_row 209 17 (by decide) s18a209u0

theorem s18a210u0 : After 18 210 0 17 :=
  after_end 210 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a210u0)

theorem row18a210n1 : Block 18 210 1 :=
  after_row 210 17 (by decide) s18a210u0

theorem s18a211u0 : After 18 211 0 17 :=
  after_end 211 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a211u0)

theorem row18a211n1 : Block 18 211 1 :=
  after_row 211 17 (by decide) s18a211u0

theorem row18a210n2 : Block 18 210 2 :=
  @merge 18 210 1 1 row18a210n1 row18a211n1

theorem row18a209n3 : Block 18 209 3 :=
  @merge 18 209 1 2 row18a209n1 row18a210n2

theorem row18a206n6 : Block 18 206 6 :=
  @merge 18 206 3 3 row18a206n3 row18a209n3

theorem s18a212u0 : After 18 212 0 17 :=
  after_end 212 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a212u0)

theorem row18a212n1 : Block 18 212 1 :=
  after_row 212 17 (by decide) s18a212u0

theorem s18a213u0 : After 18 213 0 17 :=
  after_end 213 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a213u0)

theorem row18a213n1 : Block 18 213 1 :=
  after_row 213 17 (by decide) s18a213u0

theorem s18a214u0 : After 18 214 0 17 :=
  after_end 214 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a214u0)

theorem row18a214n1 : Block 18 214 1 :=
  after_row 214 17 (by decide) s18a214u0

theorem row18a213n2 : Block 18 213 2 :=
  @merge 18 213 1 1 row18a213n1 row18a214n1

theorem row18a212n3 : Block 18 212 3 :=
  @merge 18 212 1 2 row18a212n1 row18a213n2

theorem s18a215u0 : After 18 215 0 17 :=
  after_end 215 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a215u0)

theorem row18a215n1 : Block 18 215 1 :=
  after_row 215 17 (by decide) s18a215u0

theorem s18a216u0 : After 18 216 0 17 :=
  after_end 216 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a216u0)

theorem row18a216n1 : Block 18 216 1 :=
  after_row 216 17 (by decide) s18a216u0

theorem s18a217u0 : After 18 217 0 17 :=
  after_end 217 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a217u0)

theorem row18a217n1 : Block 18 217 1 :=
  after_row 217 17 (by decide) s18a217u0

theorem row18a216n2 : Block 18 216 2 :=
  @merge 18 216 1 1 row18a216n1 row18a217n1

theorem row18a215n3 : Block 18 215 3 :=
  @merge 18 215 1 2 row18a215n1 row18a216n2

theorem row18a212n6 : Block 18 212 6 :=
  @merge 18 212 3 3 row18a212n3 row18a215n3

theorem row18a206n12 : Block 18 206 12 :=
  @merge 18 206 6 6 row18a206n6 row18a212n6

theorem row18a195n23 : Block 18 195 23 :=
  @merge 18 195 11 12 row18a195n11 row18a206n12

theorem row18a173n45 : Block 18 173 45 :=
  @merge 18 173 22 23 row18a173n22 row18a195n23

theorem row18a128n90 : Block 18 128 90 :=
  @merge 18 128 45 45 row18a128n45 row18a173n45

theorem s18a218u0 : After 18 218 0 17 :=
  after_end 218 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a218u0)

theorem row18a218n1 : Block 18 218 1 :=
  after_row 218 17 (by decide) s18a218u0

theorem s18a219u0 : After 18 219 0 17 :=
  after_end 219 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a219u0)

theorem row18a219n1 : Block 18 219 1 :=
  after_row 219 17 (by decide) s18a219u0

theorem row18a218n2 : Block 18 218 2 :=
  @merge 18 218 1 1 row18a218n1 row18a219n1

theorem s18a220u0 : After 18 220 0 17 :=
  after_end 220 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a220u0)

theorem row18a220n1 : Block 18 220 1 :=
  after_row 220 17 (by decide) s18a220u0

theorem s18a221u0 : After 18 221 0 17 :=
  after_end 221 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a221u0)

theorem row18a221n1 : Block 18 221 1 :=
  after_row 221 17 (by decide) s18a221u0

theorem row18a220n2 : Block 18 220 2 :=
  @merge 18 220 1 1 row18a220n1 row18a221n1

theorem row18a218n4 : Block 18 218 4 :=
  @merge 18 218 2 2 row18a218n2 row18a220n2

theorem s18a222u0 : After 18 222 0 17 :=
  after_end 222 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a222u0)

theorem row18a222n1 : Block 18 222 1 :=
  after_row 222 17 (by decide) s18a222u0

theorem s18a223u0 : After 18 223 0 17 :=
  after_end 223 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a223u0)

theorem row18a223n1 : Block 18 223 1 :=
  after_row 223 17 (by decide) s18a223u0

theorem row18a222n2 : Block 18 222 2 :=
  @merge 18 222 1 1 row18a222n1 row18a223n1

theorem s18a224u0 : After 18 224 0 17 :=
  after_end 224 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a224u0)

theorem row18a224n1 : Block 18 224 1 :=
  after_row 224 17 (by decide) s18a224u0

theorem s18a225u0 : After 18 225 0 17 :=
  after_end 225 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a225u0)

theorem row18a225n1 : Block 18 225 1 :=
  after_row 225 17 (by decide) s18a225u0

theorem row18a224n2 : Block 18 224 2 :=
  @merge 18 224 1 1 row18a224n1 row18a225n1

theorem row18a222n4 : Block 18 222 4 :=
  @merge 18 222 2 2 row18a222n2 row18a224n2

theorem row18a218n8 : Block 18 218 8 :=
  @merge 18 218 4 4 row18a218n4 row18a222n4

theorem s18a226u0 : After 18 226 0 17 :=
  after_end 226 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a226u0)

theorem row18a226n1 : Block 18 226 1 :=
  after_row 226 17 (by decide) s18a226u0

theorem s18a227u0 : After 18 227 0 17 :=
  after_end 227 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a227u0)

theorem row18a227n1 : Block 18 227 1 :=
  after_row 227 17 (by decide) s18a227u0

theorem row18a226n2 : Block 18 226 2 :=
  @merge 18 226 1 1 row18a226n1 row18a227n1

theorem s18a228u0 : After 18 228 0 17 :=
  after_end 228 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a228u0)

theorem row18a228n1 : Block 18 228 1 :=
  after_row 228 17 (by decide) s18a228u0

theorem s18a229u0 : After 18 229 0 17 :=
  after_end 229 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a229u0)

theorem row18a229n1 : Block 18 229 1 :=
  after_row 229 17 (by decide) s18a229u0

theorem row18a228n2 : Block 18 228 2 :=
  @merge 18 228 1 1 row18a228n1 row18a229n1

theorem row18a226n4 : Block 18 226 4 :=
  @merge 18 226 2 2 row18a226n2 row18a228n2

theorem s18a230u0 : After 18 230 0 17 :=
  after_end 230 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a230u0)

theorem row18a230n1 : Block 18 230 1 :=
  after_row 230 17 (by decide) s18a230u0

theorem s18a231u0 : After 18 231 0 17 :=
  after_end 231 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a231u0)

theorem row18a231n1 : Block 18 231 1 :=
  after_row 231 17 (by decide) s18a231u0

theorem row18a230n2 : Block 18 230 2 :=
  @merge 18 230 1 1 row18a230n1 row18a231n1

theorem s18a232u0 : After 18 232 0 17 :=
  after_end 232 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a232u0)

theorem row18a232n1 : Block 18 232 1 :=
  after_row 232 17 (by decide) s18a232u0

theorem s18a233u0 : After 18 233 0 17 :=
  after_end 233 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a233u0)

theorem row18a233n1 : Block 18 233 1 :=
  after_row 233 17 (by decide) s18a233u0

theorem s18a234u0 : After 18 234 0 17 :=
  after_end 234 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a234u0)

theorem row18a234n1 : Block 18 234 1 :=
  after_row 234 17 (by decide) s18a234u0

theorem row18a233n2 : Block 18 233 2 :=
  @merge 18 233 1 1 row18a233n1 row18a234n1

theorem row18a232n3 : Block 18 232 3 :=
  @merge 18 232 1 2 row18a232n1 row18a233n2

theorem row18a230n5 : Block 18 230 5 :=
  @merge 18 230 2 3 row18a230n2 row18a232n3

theorem row18a226n9 : Block 18 226 9 :=
  @merge 18 226 4 5 row18a226n4 row18a230n5

theorem row18a218n17 : Block 18 218 17 :=
  @merge 18 218 8 9 row18a218n8 row18a226n9

theorem s18a235u0 : After 18 235 0 17 :=
  after_end 235 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a235u0)

theorem row18a235n1 : Block 18 235 1 :=
  after_row 235 17 (by decide) s18a235u0

theorem s18a236u0 : After 18 236 0 17 :=
  after_end 236 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a236u0)

theorem row18a236n1 : Block 18 236 1 :=
  after_row 236 17 (by decide) s18a236u0

theorem row18a235n2 : Block 18 235 2 :=
  @merge 18 235 1 1 row18a235n1 row18a236n1

theorem s18a237u0 : After 18 237 0 17 :=
  after_end 237 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a237u0)

theorem row18a237n1 : Block 18 237 1 :=
  after_row 237 17 (by decide) s18a237u0

theorem s18a238u0 : After 18 238 0 17 :=
  after_end 238 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a238u0)

theorem row18a238n1 : Block 18 238 1 :=
  after_row 238 17 (by decide) s18a238u0

theorem row18a237n2 : Block 18 237 2 :=
  @merge 18 237 1 1 row18a237n1 row18a238n1

theorem row18a235n4 : Block 18 235 4 :=
  @merge 18 235 2 2 row18a235n2 row18a237n2

theorem s18a239u0 : After 18 239 0 17 :=
  after_end 239 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a239u0)

theorem row18a239n1 : Block 18 239 1 :=
  after_row 239 17 (by decide) s18a239u0

theorem s18a240u0 : After 18 240 0 17 :=
  after_end 240 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a240u0)

theorem row18a240n1 : Block 18 240 1 :=
  after_row 240 17 (by decide) s18a240u0

theorem row18a239n2 : Block 18 239 2 :=
  @merge 18 239 1 1 row18a239n1 row18a240n1

theorem s18a241u0 : After 18 241 0 17 :=
  after_end 241 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a241u0)

theorem row18a241n1 : Block 18 241 1 :=
  after_row 241 17 (by decide) s18a241u0

theorem s18a242u0 : After 18 242 0 17 :=
  after_end 242 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a242u0)

theorem row18a242n1 : Block 18 242 1 :=
  after_row 242 17 (by decide) s18a242u0

theorem s18a243u0 : After 18 243 0 17 :=
  after_end 243 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a243u0)

theorem row18a243n1 : Block 18 243 1 :=
  after_row 243 17 (by decide) s18a243u0

theorem row18a242n2 : Block 18 242 2 :=
  @merge 18 242 1 1 row18a242n1 row18a243n1

theorem row18a241n3 : Block 18 241 3 :=
  @merge 18 241 1 2 row18a241n1 row18a242n2

theorem row18a239n5 : Block 18 239 5 :=
  @merge 18 239 2 3 row18a239n2 row18a241n3

theorem row18a235n9 : Block 18 235 9 :=
  @merge 18 235 4 5 row18a235n4 row18a239n5

theorem s18a244u0 : After 18 244 0 17 :=
  after_end 244 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a244u0)

theorem row18a244n1 : Block 18 244 1 :=
  after_row 244 17 (by decide) s18a244u0

theorem s18a245u0 : After 18 245 0 17 :=
  after_end 245 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a245u0)

theorem row18a245n1 : Block 18 245 1 :=
  after_row 245 17 (by decide) s18a245u0

theorem row18a244n2 : Block 18 244 2 :=
  @merge 18 244 1 1 row18a244n1 row18a245n1

theorem s18a246u0 : After 18 246 0 17 :=
  after_end 246 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a246u0)

theorem row18a246n1 : Block 18 246 1 :=
  after_row 246 17 (by decide) s18a246u0

theorem s18a247u0 : After 18 247 0 17 :=
  after_end 247 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a247u0)

theorem row18a247n1 : Block 18 247 1 :=
  after_row 247 17 (by decide) s18a247u0

theorem row18a246n2 : Block 18 246 2 :=
  @merge 18 246 1 1 row18a246n1 row18a247n1

theorem row18a244n4 : Block 18 244 4 :=
  @merge 18 244 2 2 row18a244n2 row18a246n2

theorem s18a248u0 : After 18 248 0 17 :=
  after_end 248 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a248u0)

theorem row18a248n1 : Block 18 248 1 :=
  after_row 248 17 (by decide) s18a248u0

theorem s18a249u0 : After 18 249 0 17 :=
  after_end 249 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a249u0)

theorem row18a249n1 : Block 18 249 1 :=
  after_row 249 17 (by decide) s18a249u0

theorem row18a248n2 : Block 18 248 2 :=
  @merge 18 248 1 1 row18a248n1 row18a249n1

theorem s18a250u0 : After 18 250 0 17 :=
  after_end 250 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a250u0)

theorem row18a250n1 : Block 18 250 1 :=
  after_row 250 17 (by decide) s18a250u0

theorem s18a251u0 : After 18 251 0 17 :=
  after_end 251 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a251u0)

theorem row18a251n1 : Block 18 251 1 :=
  after_row 251 17 (by decide) s18a251u0

theorem s18a252u0 : After 18 252 0 17 :=
  after_end 252 0 17 (by decide) (by decide) (Light.liftFew Light.cs18a252u0)

theorem row18a252n1 : Block 18 252 1 :=
  after_row 252 17 (by decide) s18a252u0

theorem row18a251n2 : Block 18 251 2 :=
  @merge 18 251 1 1 row18a251n1 row18a252n1

theorem row18a250n3 : Block 18 250 3 :=
  @merge 18 250 1 2 row18a250n1 row18a251n2

theorem row18a248n5 : Block 18 248 5 :=
  @merge 18 248 2 3 row18a248n2 row18a250n3

theorem row18a244n9 : Block 18 244 9 :=
  @merge 18 244 4 5 row18a244n4 row18a248n5

theorem row18a235n18 : Block 18 235 18 :=
  @merge 18 235 9 9 row18a235n9 row18a244n9

theorem row18a218n35 : Block 18 218 35 :=
  @merge 18 218 17 18 row18a218n17 row18a235n18

theorem row18a128n125 : Block 18 128 125 :=
  @merge 18 128 90 35 row18a128n90 row18a218n35

theorem row18a38n215 : Block 18 38 215 :=
  @merge 18 38 90 125 row18a38n90 row18a128n125

theorem s19a40u0 : After 19 40 0 18 :=
  after_end 40 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a40u0)

theorem row19a40n1 : Block 19 40 1 :=
  after_row 40 18 (by decide) s19a40u0

theorem s19a41u0 : After 19 41 0 18 :=
  after_end 41 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a41u0)

theorem row19a41n1 : Block 19 41 1 :=
  after_row 41 18 (by decide) s19a41u0

theorem row19a40n2 : Block 19 40 2 :=
  @merge 19 40 1 1 row19a40n1 row19a41n1

theorem s19a42u0 : After 19 42 0 18 :=
  after_end 42 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a42u0)

theorem row19a42n1 : Block 19 42 1 :=
  after_row 42 18 (by decide) s19a42u0

theorem s19a43u0 : After 19 43 0 18 :=
  after_end 43 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a43u0)

theorem row19a43n1 : Block 19 43 1 :=
  after_row 43 18 (by decide) s19a43u0

theorem s19a44u0 : After 19 44 0 18 :=
  after_end 44 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a44u0)

theorem row19a44n1 : Block 19 44 1 :=
  after_row 44 18 (by decide) s19a44u0

theorem row19a43n2 : Block 19 43 2 :=
  @merge 19 43 1 1 row19a43n1 row19a44n1

theorem row19a42n3 : Block 19 42 3 :=
  @merge 19 42 1 2 row19a42n1 row19a43n2

theorem row19a40n5 : Block 19 40 5 :=
  @merge 19 40 2 3 row19a40n2 row19a42n3

theorem s19a45u0 : After 19 45 0 18 :=
  after_end 45 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a45u0)

theorem row19a45n1 : Block 19 45 1 :=
  after_row 45 18 (by decide) s19a45u0

theorem s19a46u0 : After 19 46 0 18 :=
  after_end 46 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a46u0)

theorem row19a46n1 : Block 19 46 1 :=
  after_row 46 18 (by decide) s19a46u0

theorem s19a47u0 : After 19 47 0 18 :=
  after_end 47 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a47u0)

theorem row19a47n1 : Block 19 47 1 :=
  after_row 47 18 (by decide) s19a47u0

theorem row19a46n2 : Block 19 46 2 :=
  @merge 19 46 1 1 row19a46n1 row19a47n1

theorem row19a45n3 : Block 19 45 3 :=
  @merge 19 45 1 2 row19a45n1 row19a46n2

theorem s19a48u0 : After 19 48 0 18 :=
  after_end 48 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a48u0)

theorem row19a48n1 : Block 19 48 1 :=
  after_row 48 18 (by decide) s19a48u0

theorem s19a49u0 : After 19 49 0 18 :=
  after_end 49 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a49u0)

theorem row19a49n1 : Block 19 49 1 :=
  after_row 49 18 (by decide) s19a49u0

theorem s19a50u0 : After 19 50 0 18 :=
  after_end 50 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a50u0)

theorem row19a50n1 : Block 19 50 1 :=
  after_row 50 18 (by decide) s19a50u0

theorem row19a49n2 : Block 19 49 2 :=
  @merge 19 49 1 1 row19a49n1 row19a50n1

theorem row19a48n3 : Block 19 48 3 :=
  @merge 19 48 1 2 row19a48n1 row19a49n2

theorem row19a45n6 : Block 19 45 6 :=
  @merge 19 45 3 3 row19a45n3 row19a48n3

theorem row19a40n11 : Block 19 40 11 :=
  @merge 19 40 5 6 row19a40n5 row19a45n6

theorem s19a51u0 : After 19 51 0 18 :=
  after_end 51 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a51u0)

theorem row19a51n1 : Block 19 51 1 :=
  after_row 51 18 (by decide) s19a51u0

theorem s19a52u0 : After 19 52 0 18 :=
  after_end 52 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a52u0)

theorem row19a52n1 : Block 19 52 1 :=
  after_row 52 18 (by decide) s19a52u0

theorem row19a51n2 : Block 19 51 2 :=
  @merge 19 51 1 1 row19a51n1 row19a52n1

theorem s19a53u0 : After 19 53 0 18 :=
  after_end 53 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a53u0)

theorem row19a53n1 : Block 19 53 1 :=
  after_row 53 18 (by decide) s19a53u0

theorem s19a54u0 : After 19 54 0 18 :=
  after_end 54 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a54u0)

theorem row19a54n1 : Block 19 54 1 :=
  after_row 54 18 (by decide) s19a54u0

theorem s19a55u0 : After 19 55 0 18 :=
  after_end 55 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a55u0)

theorem row19a55n1 : Block 19 55 1 :=
  after_row 55 18 (by decide) s19a55u0

theorem row19a54n2 : Block 19 54 2 :=
  @merge 19 54 1 1 row19a54n1 row19a55n1

theorem row19a53n3 : Block 19 53 3 :=
  @merge 19 53 1 2 row19a53n1 row19a54n2

theorem row19a51n5 : Block 19 51 5 :=
  @merge 19 51 2 3 row19a51n2 row19a53n3

theorem s19a56u0 : After 19 56 0 18 :=
  after_end 56 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a56u0)

theorem row19a56n1 : Block 19 56 1 :=
  after_row 56 18 (by decide) s19a56u0

theorem s19a57u0 : After 19 57 0 18 :=
  after_end 57 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a57u0)

theorem row19a57n1 : Block 19 57 1 :=
  after_row 57 18 (by decide) s19a57u0

theorem s19a58u0 : After 19 58 0 18 :=
  after_end 58 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a58u0)

theorem row19a58n1 : Block 19 58 1 :=
  after_row 58 18 (by decide) s19a58u0

theorem row19a57n2 : Block 19 57 2 :=
  @merge 19 57 1 1 row19a57n1 row19a58n1

theorem row19a56n3 : Block 19 56 3 :=
  @merge 19 56 1 2 row19a56n1 row19a57n2

theorem s19a59u0 : After 19 59 0 18 :=
  after_end 59 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a59u0)

theorem row19a59n1 : Block 19 59 1 :=
  after_row 59 18 (by decide) s19a59u0

theorem s19a60u0 : After 19 60 0 18 :=
  after_end 60 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a60u0)

theorem row19a60n1 : Block 19 60 1 :=
  after_row 60 18 (by decide) s19a60u0

theorem s19a61u0 : After 19 61 0 18 :=
  after_end 61 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a61u0)

theorem row19a61n1 : Block 19 61 1 :=
  after_row 61 18 (by decide) s19a61u0

theorem row19a60n2 : Block 19 60 2 :=
  @merge 19 60 1 1 row19a60n1 row19a61n1

theorem row19a59n3 : Block 19 59 3 :=
  @merge 19 59 1 2 row19a59n1 row19a60n2

theorem row19a56n6 : Block 19 56 6 :=
  @merge 19 56 3 3 row19a56n3 row19a59n3

theorem row19a51n11 : Block 19 51 11 :=
  @merge 19 51 5 6 row19a51n5 row19a56n6

theorem row19a40n22 : Block 19 40 22 :=
  @merge 19 40 11 11 row19a40n11 row19a51n11

theorem s19a62u0 : After 19 62 0 18 :=
  after_end 62 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a62u0)

theorem row19a62n1 : Block 19 62 1 :=
  after_row 62 18 (by decide) s19a62u0

theorem s19a63u0 : After 19 63 0 18 :=
  after_end 63 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a63u0)

theorem row19a63n1 : Block 19 63 1 :=
  after_row 63 18 (by decide) s19a63u0

theorem row19a62n2 : Block 19 62 2 :=
  @merge 19 62 1 1 row19a62n1 row19a63n1

theorem s19a64u0 : After 19 64 0 18 :=
  after_end 64 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a64u0)

theorem row19a64n1 : Block 19 64 1 :=
  after_row 64 18 (by decide) s19a64u0

theorem s19a65u0 : After 19 65 0 18 :=
  after_end 65 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a65u0)

theorem row19a65n1 : Block 19 65 1 :=
  after_row 65 18 (by decide) s19a65u0

theorem s19a66u0 : After 19 66 0 18 :=
  after_end 66 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a66u0)

theorem row19a66n1 : Block 19 66 1 :=
  after_row 66 18 (by decide) s19a66u0

theorem row19a65n2 : Block 19 65 2 :=
  @merge 19 65 1 1 row19a65n1 row19a66n1

theorem row19a64n3 : Block 19 64 3 :=
  @merge 19 64 1 2 row19a64n1 row19a65n2

theorem row19a62n5 : Block 19 62 5 :=
  @merge 19 62 2 3 row19a62n2 row19a64n3

theorem s19a67u0 : After 19 67 0 18 :=
  after_end 67 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a67u0)

theorem row19a67n1 : Block 19 67 1 :=
  after_row 67 18 (by decide) s19a67u0

theorem s19a68u0 : After 19 68 0 18 :=
  after_end 68 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a68u0)

theorem row19a68n1 : Block 19 68 1 :=
  after_row 68 18 (by decide) s19a68u0

theorem s19a69u0 : After 19 69 0 18 :=
  after_end 69 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a69u0)

theorem row19a69n1 : Block 19 69 1 :=
  after_row 69 18 (by decide) s19a69u0

theorem row19a68n2 : Block 19 68 2 :=
  @merge 19 68 1 1 row19a68n1 row19a69n1

theorem row19a67n3 : Block 19 67 3 :=
  @merge 19 67 1 2 row19a67n1 row19a68n2

theorem s19a70u0 : After 19 70 0 18 :=
  after_end 70 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a70u0)

theorem row19a70n1 : Block 19 70 1 :=
  after_row 70 18 (by decide) s19a70u0

theorem s19a71u0 : After 19 71 0 18 :=
  after_end 71 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a71u0)

theorem row19a71n1 : Block 19 71 1 :=
  after_row 71 18 (by decide) s19a71u0

theorem s19a72u0 : After 19 72 0 18 :=
  after_end 72 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a72u0)

theorem row19a72n1 : Block 19 72 1 :=
  after_row 72 18 (by decide) s19a72u0

theorem row19a71n2 : Block 19 71 2 :=
  @merge 19 71 1 1 row19a71n1 row19a72n1

theorem row19a70n3 : Block 19 70 3 :=
  @merge 19 70 1 2 row19a70n1 row19a71n2

theorem row19a67n6 : Block 19 67 6 :=
  @merge 19 67 3 3 row19a67n3 row19a70n3

theorem row19a62n11 : Block 19 62 11 :=
  @merge 19 62 5 6 row19a62n5 row19a67n6

theorem s19a73u0 : After 19 73 0 18 :=
  after_end 73 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a73u0)

theorem row19a73n1 : Block 19 73 1 :=
  after_row 73 18 (by decide) s19a73u0

theorem s19a74u0 : After 19 74 0 18 :=
  after_end 74 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a74u0)

theorem row19a74n1 : Block 19 74 1 :=
  after_row 74 18 (by decide) s19a74u0

theorem s19a75u0 : After 19 75 0 18 :=
  after_end 75 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a75u0)

theorem row19a75n1 : Block 19 75 1 :=
  after_row 75 18 (by decide) s19a75u0

theorem row19a74n2 : Block 19 74 2 :=
  @merge 19 74 1 1 row19a74n1 row19a75n1

theorem row19a73n3 : Block 19 73 3 :=
  @merge 19 73 1 2 row19a73n1 row19a74n2

theorem s19a76u0 : After 19 76 0 18 :=
  after_end 76 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a76u0)

theorem row19a76n1 : Block 19 76 1 :=
  after_row 76 18 (by decide) s19a76u0

theorem s19a77u0 : After 19 77 0 18 :=
  after_end 77 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a77u0)

theorem row19a77n1 : Block 19 77 1 :=
  after_row 77 18 (by decide) s19a77u0

theorem s19a78u0 : After 19 78 0 18 :=
  after_end 78 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a78u0)

theorem row19a78n1 : Block 19 78 1 :=
  after_row 78 18 (by decide) s19a78u0

theorem row19a77n2 : Block 19 77 2 :=
  @merge 19 77 1 1 row19a77n1 row19a78n1

theorem row19a76n3 : Block 19 76 3 :=
  @merge 19 76 1 2 row19a76n1 row19a77n2

theorem row19a73n6 : Block 19 73 6 :=
  @merge 19 73 3 3 row19a73n3 row19a76n3

theorem s19a79u0 : After 19 79 0 18 :=
  after_end 79 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a79u0)

theorem row19a79n1 : Block 19 79 1 :=
  after_row 79 18 (by decide) s19a79u0

theorem s19a80u0 : After 19 80 0 18 :=
  after_end 80 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a80u0)

theorem row19a80n1 : Block 19 80 1 :=
  after_row 80 18 (by decide) s19a80u0

theorem s19a81u0 : After 19 81 0 18 :=
  after_end 81 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a81u0)

theorem row19a81n1 : Block 19 81 1 :=
  after_row 81 18 (by decide) s19a81u0

theorem row19a80n2 : Block 19 80 2 :=
  @merge 19 80 1 1 row19a80n1 row19a81n1

theorem row19a79n3 : Block 19 79 3 :=
  @merge 19 79 1 2 row19a79n1 row19a80n2

theorem s19a82u0 : After 19 82 0 18 :=
  after_end 82 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a82u0)

theorem row19a82n1 : Block 19 82 1 :=
  after_row 82 18 (by decide) s19a82u0

theorem s19a83u0 : After 19 83 0 18 :=
  after_end 83 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a83u0)

theorem row19a83n1 : Block 19 83 1 :=
  after_row 83 18 (by decide) s19a83u0

theorem s19a84u0 : After 19 84 0 18 :=
  after_end 84 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a84u0)

theorem row19a84n1 : Block 19 84 1 :=
  after_row 84 18 (by decide) s19a84u0

theorem row19a83n2 : Block 19 83 2 :=
  @merge 19 83 1 1 row19a83n1 row19a84n1

theorem row19a82n3 : Block 19 82 3 :=
  @merge 19 82 1 2 row19a82n1 row19a83n2

theorem row19a79n6 : Block 19 79 6 :=
  @merge 19 79 3 3 row19a79n3 row19a82n3

theorem row19a73n12 : Block 19 73 12 :=
  @merge 19 73 6 6 row19a73n6 row19a79n6

theorem row19a62n23 : Block 19 62 23 :=
  @merge 19 62 11 12 row19a62n11 row19a73n12

theorem row19a40n45 : Block 19 40 45 :=
  @merge 19 40 22 23 row19a40n22 row19a62n23

theorem s19a85u0 : After 19 85 0 18 :=
  after_end 85 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a85u0)

theorem row19a85n1 : Block 19 85 1 :=
  after_row 85 18 (by decide) s19a85u0

theorem s19a86u0 : After 19 86 0 18 :=
  after_end 86 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a86u0)

theorem row19a86n1 : Block 19 86 1 :=
  after_row 86 18 (by decide) s19a86u0

theorem row19a85n2 : Block 19 85 2 :=
  @merge 19 85 1 1 row19a85n1 row19a86n1

theorem s19a87u0 : After 19 87 0 18 :=
  after_end 87 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a87u0)

theorem row19a87n1 : Block 19 87 1 :=
  after_row 87 18 (by decide) s19a87u0

theorem s19a88u0 : After 19 88 0 18 :=
  after_end 88 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a88u0)

theorem row19a88n1 : Block 19 88 1 :=
  after_row 88 18 (by decide) s19a88u0

theorem s19a89u0 : After 19 89 0 18 :=
  after_end 89 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a89u0)

theorem row19a89n1 : Block 19 89 1 :=
  after_row 89 18 (by decide) s19a89u0

theorem row19a88n2 : Block 19 88 2 :=
  @merge 19 88 1 1 row19a88n1 row19a89n1

theorem row19a87n3 : Block 19 87 3 :=
  @merge 19 87 1 2 row19a87n1 row19a88n2

theorem row19a85n5 : Block 19 85 5 :=
  @merge 19 85 2 3 row19a85n2 row19a87n3

theorem s19a90u0 : After 19 90 0 18 :=
  after_end 90 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a90u0)

theorem row19a90n1 : Block 19 90 1 :=
  after_row 90 18 (by decide) s19a90u0

theorem s19a91u0 : After 19 91 0 18 :=
  after_end 91 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a91u0)

theorem row19a91n1 : Block 19 91 1 :=
  after_row 91 18 (by decide) s19a91u0

theorem s19a92u0 : After 19 92 0 18 :=
  after_end 92 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a92u0)

theorem row19a92n1 : Block 19 92 1 :=
  after_row 92 18 (by decide) s19a92u0

theorem row19a91n2 : Block 19 91 2 :=
  @merge 19 91 1 1 row19a91n1 row19a92n1

theorem row19a90n3 : Block 19 90 3 :=
  @merge 19 90 1 2 row19a90n1 row19a91n2

theorem s19a93u0 : After 19 93 0 18 :=
  after_end 93 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a93u0)

theorem row19a93n1 : Block 19 93 1 :=
  after_row 93 18 (by decide) s19a93u0

theorem s19a94u0 : After 19 94 0 18 :=
  after_end 94 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a94u0)

theorem row19a94n1 : Block 19 94 1 :=
  after_row 94 18 (by decide) s19a94u0

theorem s19a95u0 : After 19 95 0 18 :=
  after_end 95 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a95u0)

theorem row19a95n1 : Block 19 95 1 :=
  after_row 95 18 (by decide) s19a95u0

theorem row19a94n2 : Block 19 94 2 :=
  @merge 19 94 1 1 row19a94n1 row19a95n1

theorem row19a93n3 : Block 19 93 3 :=
  @merge 19 93 1 2 row19a93n1 row19a94n2

theorem row19a90n6 : Block 19 90 6 :=
  @merge 19 90 3 3 row19a90n3 row19a93n3

theorem row19a85n11 : Block 19 85 11 :=
  @merge 19 85 5 6 row19a85n5 row19a90n6

theorem s19a96u0 : After 19 96 0 18 :=
  after_end 96 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a96u0)

theorem row19a96n1 : Block 19 96 1 :=
  after_row 96 18 (by decide) s19a96u0

theorem s19a97u0 : After 19 97 0 18 :=
  after_end 97 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a97u0)

theorem row19a97n1 : Block 19 97 1 :=
  after_row 97 18 (by decide) s19a97u0

theorem row19a96n2 : Block 19 96 2 :=
  @merge 19 96 1 1 row19a96n1 row19a97n1

theorem s19a98u0 : After 19 98 0 18 :=
  after_end 98 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a98u0)

theorem row19a98n1 : Block 19 98 1 :=
  after_row 98 18 (by decide) s19a98u0

theorem s19a99u0 : After 19 99 0 18 :=
  after_end 99 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a99u0)

theorem row19a99n1 : Block 19 99 1 :=
  after_row 99 18 (by decide) s19a99u0

theorem s19a100u0 : After 19 100 0 18 :=
  after_end 100 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a100u0)

theorem row19a100n1 : Block 19 100 1 :=
  after_row 100 18 (by decide) s19a100u0

theorem row19a99n2 : Block 19 99 2 :=
  @merge 19 99 1 1 row19a99n1 row19a100n1

theorem row19a98n3 : Block 19 98 3 :=
  @merge 19 98 1 2 row19a98n1 row19a99n2

theorem row19a96n5 : Block 19 96 5 :=
  @merge 19 96 2 3 row19a96n2 row19a98n3

theorem s19a101u0 : After 19 101 0 18 :=
  after_end 101 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a101u0)

theorem row19a101n1 : Block 19 101 1 :=
  after_row 101 18 (by decide) s19a101u0

theorem s19a102u0 : After 19 102 0 18 :=
  after_end 102 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a102u0)

theorem row19a102n1 : Block 19 102 1 :=
  after_row 102 18 (by decide) s19a102u0

theorem s19a103u0 : After 19 103 0 18 :=
  after_end 103 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a103u0)

theorem row19a103n1 : Block 19 103 1 :=
  after_row 103 18 (by decide) s19a103u0

theorem row19a102n2 : Block 19 102 2 :=
  @merge 19 102 1 1 row19a102n1 row19a103n1

theorem row19a101n3 : Block 19 101 3 :=
  @merge 19 101 1 2 row19a101n1 row19a102n2

theorem s19a104u0 : After 19 104 0 18 :=
  after_end 104 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a104u0)

theorem row19a104n1 : Block 19 104 1 :=
  after_row 104 18 (by decide) s19a104u0

theorem s19a105u0 : After 19 105 0 18 :=
  after_end 105 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a105u0)

theorem row19a105n1 : Block 19 105 1 :=
  after_row 105 18 (by decide) s19a105u0

theorem s19a106u0 : After 19 106 0 18 :=
  after_end 106 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a106u0)

theorem row19a106n1 : Block 19 106 1 :=
  after_row 106 18 (by decide) s19a106u0

theorem row19a105n2 : Block 19 105 2 :=
  @merge 19 105 1 1 row19a105n1 row19a106n1

theorem row19a104n3 : Block 19 104 3 :=
  @merge 19 104 1 2 row19a104n1 row19a105n2

theorem row19a101n6 : Block 19 101 6 :=
  @merge 19 101 3 3 row19a101n3 row19a104n3

theorem row19a96n11 : Block 19 96 11 :=
  @merge 19 96 5 6 row19a96n5 row19a101n6

theorem row19a85n22 : Block 19 85 22 :=
  @merge 19 85 11 11 row19a85n11 row19a96n11

theorem s19a107u0 : After 19 107 0 18 :=
  after_end 107 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a107u0)

theorem row19a107n1 : Block 19 107 1 :=
  after_row 107 18 (by decide) s19a107u0

theorem s19a108u0 : After 19 108 0 18 :=
  after_end 108 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a108u0)

theorem row19a108n1 : Block 19 108 1 :=
  after_row 108 18 (by decide) s19a108u0

theorem row19a107n2 : Block 19 107 2 :=
  @merge 19 107 1 1 row19a107n1 row19a108n1

theorem s19a109u0 : After 19 109 0 18 :=
  after_end 109 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a109u0)

theorem row19a109n1 : Block 19 109 1 :=
  after_row 109 18 (by decide) s19a109u0

theorem s19a110u0 : After 19 110 0 18 :=
  after_end 110 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a110u0)

theorem row19a110n1 : Block 19 110 1 :=
  after_row 110 18 (by decide) s19a110u0

theorem s19a111u0 : After 19 111 0 18 :=
  after_end 111 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a111u0)

theorem row19a111n1 : Block 19 111 1 :=
  after_row 111 18 (by decide) s19a111u0

theorem row19a110n2 : Block 19 110 2 :=
  @merge 19 110 1 1 row19a110n1 row19a111n1

theorem row19a109n3 : Block 19 109 3 :=
  @merge 19 109 1 2 row19a109n1 row19a110n2

theorem row19a107n5 : Block 19 107 5 :=
  @merge 19 107 2 3 row19a107n2 row19a109n3

theorem s19a112u0 : After 19 112 0 18 :=
  after_end 112 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a112u0)

theorem row19a112n1 : Block 19 112 1 :=
  after_row 112 18 (by decide) s19a112u0

theorem s19a113u0 : After 19 113 0 18 :=
  after_end 113 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a113u0)

theorem row19a113n1 : Block 19 113 1 :=
  after_row 113 18 (by decide) s19a113u0

theorem s19a114u0 : After 19 114 0 18 :=
  after_end 114 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a114u0)

theorem row19a114n1 : Block 19 114 1 :=
  after_row 114 18 (by decide) s19a114u0

theorem row19a113n2 : Block 19 113 2 :=
  @merge 19 113 1 1 row19a113n1 row19a114n1

theorem row19a112n3 : Block 19 112 3 :=
  @merge 19 112 1 2 row19a112n1 row19a113n2

theorem s19a115u0 : After 19 115 0 18 :=
  after_end 115 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a115u0)

theorem row19a115n1 : Block 19 115 1 :=
  after_row 115 18 (by decide) s19a115u0

theorem s19a116u0 : After 19 116 0 18 :=
  after_end 116 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a116u0)

theorem row19a116n1 : Block 19 116 1 :=
  after_row 116 18 (by decide) s19a116u0

theorem s19a117u0 : After 19 117 0 18 :=
  after_end 117 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a117u0)

theorem row19a117n1 : Block 19 117 1 :=
  after_row 117 18 (by decide) s19a117u0

theorem row19a116n2 : Block 19 116 2 :=
  @merge 19 116 1 1 row19a116n1 row19a117n1

theorem row19a115n3 : Block 19 115 3 :=
  @merge 19 115 1 2 row19a115n1 row19a116n2

theorem row19a112n6 : Block 19 112 6 :=
  @merge 19 112 3 3 row19a112n3 row19a115n3

theorem row19a107n11 : Block 19 107 11 :=
  @merge 19 107 5 6 row19a107n5 row19a112n6

theorem s19a118u0 : After 19 118 0 18 :=
  after_end 118 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a118u0)

theorem row19a118n1 : Block 19 118 1 :=
  after_row 118 18 (by decide) s19a118u0

theorem s19a119u0 : After 19 119 0 18 :=
  after_end 119 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a119u0)

theorem row19a119n1 : Block 19 119 1 :=
  after_row 119 18 (by decide) s19a119u0

theorem s19a120u0 : After 19 120 0 18 :=
  after_end 120 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a120u0)

theorem row19a120n1 : Block 19 120 1 :=
  after_row 120 18 (by decide) s19a120u0

theorem row19a119n2 : Block 19 119 2 :=
  @merge 19 119 1 1 row19a119n1 row19a120n1

theorem row19a118n3 : Block 19 118 3 :=
  @merge 19 118 1 2 row19a118n1 row19a119n2

theorem s19a121u0 : After 19 121 0 18 :=
  after_end 121 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a121u0)

theorem row19a121n1 : Block 19 121 1 :=
  after_row 121 18 (by decide) s19a121u0

theorem s19a122u0 : After 19 122 0 18 :=
  after_end 122 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a122u0)

theorem row19a122n1 : Block 19 122 1 :=
  after_row 122 18 (by decide) s19a122u0

theorem s19a123u0 : After 19 123 0 18 :=
  after_end 123 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a123u0)

theorem row19a123n1 : Block 19 123 1 :=
  after_row 123 18 (by decide) s19a123u0

theorem row19a122n2 : Block 19 122 2 :=
  @merge 19 122 1 1 row19a122n1 row19a123n1

theorem row19a121n3 : Block 19 121 3 :=
  @merge 19 121 1 2 row19a121n1 row19a122n2

theorem row19a118n6 : Block 19 118 6 :=
  @merge 19 118 3 3 row19a118n3 row19a121n3

theorem s19a124u0 : After 19 124 0 18 :=
  after_end 124 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a124u0)

theorem row19a124n1 : Block 19 124 1 :=
  after_row 124 18 (by decide) s19a124u0

theorem s19a125u0 : After 19 125 0 18 :=
  after_end 125 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a125u0)

theorem row19a125n1 : Block 19 125 1 :=
  after_row 125 18 (by decide) s19a125u0

theorem s19a126u0 : After 19 126 0 18 :=
  after_end 126 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a126u0)

theorem row19a126n1 : Block 19 126 1 :=
  after_row 126 18 (by decide) s19a126u0

theorem row19a125n2 : Block 19 125 2 :=
  @merge 19 125 1 1 row19a125n1 row19a126n1

theorem row19a124n3 : Block 19 124 3 :=
  @merge 19 124 1 2 row19a124n1 row19a125n2

theorem s19a127u0 : After 19 127 0 18 :=
  after_end 127 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a127u0)

theorem row19a127n1 : Block 19 127 1 :=
  after_row 127 18 (by decide) s19a127u0

theorem s19a128u0 : After 19 128 0 18 :=
  after_end 128 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a128u0)

theorem row19a128n1 : Block 19 128 1 :=
  after_row 128 18 (by decide) s19a128u0

theorem s19a129u0 : After 19 129 0 18 :=
  after_end 129 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a129u0)

theorem row19a129n1 : Block 19 129 1 :=
  after_row 129 18 (by decide) s19a129u0

theorem row19a128n2 : Block 19 128 2 :=
  @merge 19 128 1 1 row19a128n1 row19a129n1

theorem row19a127n3 : Block 19 127 3 :=
  @merge 19 127 1 2 row19a127n1 row19a128n2

theorem row19a124n6 : Block 19 124 6 :=
  @merge 19 124 3 3 row19a124n3 row19a127n3

theorem row19a118n12 : Block 19 118 12 :=
  @merge 19 118 6 6 row19a118n6 row19a124n6

theorem row19a107n23 : Block 19 107 23 :=
  @merge 19 107 11 12 row19a107n11 row19a118n12

theorem row19a85n45 : Block 19 85 45 :=
  @merge 19 85 22 23 row19a85n22 row19a107n23

theorem row19a40n90 : Block 19 40 90 :=
  @merge 19 40 45 45 row19a40n45 row19a85n45

theorem s19a130u0 : After 19 130 0 18 :=
  after_end 130 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a130u0)

theorem row19a130n1 : Block 19 130 1 :=
  after_row 130 18 (by decide) s19a130u0

theorem s19a131u0 : After 19 131 0 18 :=
  after_end 131 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a131u0)

theorem row19a131n1 : Block 19 131 1 :=
  after_row 131 18 (by decide) s19a131u0

theorem row19a130n2 : Block 19 130 2 :=
  @merge 19 130 1 1 row19a130n1 row19a131n1

theorem s19a132u0 : After 19 132 0 18 :=
  after_end 132 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a132u0)

theorem row19a132n1 : Block 19 132 1 :=
  after_row 132 18 (by decide) s19a132u0

theorem s19a133u0 : After 19 133 0 18 :=
  after_end 133 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a133u0)

theorem row19a133n1 : Block 19 133 1 :=
  after_row 133 18 (by decide) s19a133u0

theorem s19a134u0 : After 19 134 0 18 :=
  after_end 134 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a134u0)

theorem row19a134n1 : Block 19 134 1 :=
  after_row 134 18 (by decide) s19a134u0

theorem row19a133n2 : Block 19 133 2 :=
  @merge 19 133 1 1 row19a133n1 row19a134n1

theorem row19a132n3 : Block 19 132 3 :=
  @merge 19 132 1 2 row19a132n1 row19a133n2

theorem row19a130n5 : Block 19 130 5 :=
  @merge 19 130 2 3 row19a130n2 row19a132n3

theorem s19a135u0 : After 19 135 0 18 :=
  after_end 135 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a135u0)

theorem row19a135n1 : Block 19 135 1 :=
  after_row 135 18 (by decide) s19a135u0

theorem s19a136u0 : After 19 136 0 18 :=
  after_end 136 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a136u0)

theorem row19a136n1 : Block 19 136 1 :=
  after_row 136 18 (by decide) s19a136u0

theorem s19a137u0 : After 19 137 0 18 :=
  after_end 137 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a137u0)

theorem row19a137n1 : Block 19 137 1 :=
  after_row 137 18 (by decide) s19a137u0

theorem row19a136n2 : Block 19 136 2 :=
  @merge 19 136 1 1 row19a136n1 row19a137n1

theorem row19a135n3 : Block 19 135 3 :=
  @merge 19 135 1 2 row19a135n1 row19a136n2

theorem s19a138u0 : After 19 138 0 18 :=
  after_end 138 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a138u0)

theorem row19a138n1 : Block 19 138 1 :=
  after_row 138 18 (by decide) s19a138u0

theorem s19a139u0 : After 19 139 0 18 :=
  after_end 139 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a139u0)

theorem row19a139n1 : Block 19 139 1 :=
  after_row 139 18 (by decide) s19a139u0

theorem s19a140u0 : After 19 140 0 18 :=
  after_end 140 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a140u0)

theorem row19a140n1 : Block 19 140 1 :=
  after_row 140 18 (by decide) s19a140u0

theorem row19a139n2 : Block 19 139 2 :=
  @merge 19 139 1 1 row19a139n1 row19a140n1

theorem row19a138n3 : Block 19 138 3 :=
  @merge 19 138 1 2 row19a138n1 row19a139n2

theorem row19a135n6 : Block 19 135 6 :=
  @merge 19 135 3 3 row19a135n3 row19a138n3

theorem row19a130n11 : Block 19 130 11 :=
  @merge 19 130 5 6 row19a130n5 row19a135n6

theorem s19a141u0 : After 19 141 0 18 :=
  after_end 141 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a141u0)

theorem row19a141n1 : Block 19 141 1 :=
  after_row 141 18 (by decide) s19a141u0

theorem s19a142u0 : After 19 142 0 18 :=
  after_end 142 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a142u0)

theorem row19a142n1 : Block 19 142 1 :=
  after_row 142 18 (by decide) s19a142u0

theorem row19a141n2 : Block 19 141 2 :=
  @merge 19 141 1 1 row19a141n1 row19a142n1

theorem s19a143u0 : After 19 143 0 18 :=
  after_end 143 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a143u0)

theorem row19a143n1 : Block 19 143 1 :=
  after_row 143 18 (by decide) s19a143u0

theorem s19a144u0 : After 19 144 0 18 :=
  after_end 144 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a144u0)

theorem row19a144n1 : Block 19 144 1 :=
  after_row 144 18 (by decide) s19a144u0

theorem s19a145u0 : After 19 145 0 18 :=
  after_end 145 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a145u0)

theorem row19a145n1 : Block 19 145 1 :=
  after_row 145 18 (by decide) s19a145u0

theorem row19a144n2 : Block 19 144 2 :=
  @merge 19 144 1 1 row19a144n1 row19a145n1

theorem row19a143n3 : Block 19 143 3 :=
  @merge 19 143 1 2 row19a143n1 row19a144n2

theorem row19a141n5 : Block 19 141 5 :=
  @merge 19 141 2 3 row19a141n2 row19a143n3

theorem s19a146u0 : After 19 146 0 18 :=
  after_end 146 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a146u0)

theorem row19a146n1 : Block 19 146 1 :=
  after_row 146 18 (by decide) s19a146u0

theorem s19a147u0 : After 19 147 0 18 :=
  after_end 147 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a147u0)

theorem row19a147n1 : Block 19 147 1 :=
  after_row 147 18 (by decide) s19a147u0

theorem s19a148u0 : After 19 148 0 18 :=
  after_end 148 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a148u0)

theorem row19a148n1 : Block 19 148 1 :=
  after_row 148 18 (by decide) s19a148u0

theorem row19a147n2 : Block 19 147 2 :=
  @merge 19 147 1 1 row19a147n1 row19a148n1

theorem row19a146n3 : Block 19 146 3 :=
  @merge 19 146 1 2 row19a146n1 row19a147n2

theorem s19a149u0 : After 19 149 0 18 :=
  after_end 149 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a149u0)

theorem row19a149n1 : Block 19 149 1 :=
  after_row 149 18 (by decide) s19a149u0

theorem s19a150u0 : After 19 150 0 18 :=
  after_end 150 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a150u0)

theorem row19a150n1 : Block 19 150 1 :=
  after_row 150 18 (by decide) s19a150u0

theorem s19a151u0 : After 19 151 0 18 :=
  after_end 151 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a151u0)

theorem row19a151n1 : Block 19 151 1 :=
  after_row 151 18 (by decide) s19a151u0

theorem row19a150n2 : Block 19 150 2 :=
  @merge 19 150 1 1 row19a150n1 row19a151n1

theorem row19a149n3 : Block 19 149 3 :=
  @merge 19 149 1 2 row19a149n1 row19a150n2

theorem row19a146n6 : Block 19 146 6 :=
  @merge 19 146 3 3 row19a146n3 row19a149n3

theorem row19a141n11 : Block 19 141 11 :=
  @merge 19 141 5 6 row19a141n5 row19a146n6

theorem row19a130n22 : Block 19 130 22 :=
  @merge 19 130 11 11 row19a130n11 row19a141n11

theorem s19a152u0 : After 19 152 0 18 :=
  after_end 152 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a152u0)

theorem row19a152n1 : Block 19 152 1 :=
  after_row 152 18 (by decide) s19a152u0

theorem s19a153u0 : After 19 153 0 18 :=
  after_end 153 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a153u0)

theorem row19a153n1 : Block 19 153 1 :=
  after_row 153 18 (by decide) s19a153u0

theorem row19a152n2 : Block 19 152 2 :=
  @merge 19 152 1 1 row19a152n1 row19a153n1

theorem s19a154u0 : After 19 154 0 18 :=
  after_end 154 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a154u0)

theorem row19a154n1 : Block 19 154 1 :=
  after_row 154 18 (by decide) s19a154u0

theorem s19a155u0 : After 19 155 0 18 :=
  after_end 155 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a155u0)

theorem row19a155n1 : Block 19 155 1 :=
  after_row 155 18 (by decide) s19a155u0

theorem s19a156u0 : After 19 156 0 18 :=
  after_end 156 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a156u0)

theorem row19a156n1 : Block 19 156 1 :=
  after_row 156 18 (by decide) s19a156u0

theorem row19a155n2 : Block 19 155 2 :=
  @merge 19 155 1 1 row19a155n1 row19a156n1

theorem row19a154n3 : Block 19 154 3 :=
  @merge 19 154 1 2 row19a154n1 row19a155n2

theorem row19a152n5 : Block 19 152 5 :=
  @merge 19 152 2 3 row19a152n2 row19a154n3

theorem s19a157u0 : After 19 157 0 18 :=
  after_end 157 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a157u0)

theorem row19a157n1 : Block 19 157 1 :=
  after_row 157 18 (by decide) s19a157u0

theorem s19a158u0 : After 19 158 0 18 :=
  after_end 158 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a158u0)

theorem row19a158n1 : Block 19 158 1 :=
  after_row 158 18 (by decide) s19a158u0

theorem s19a159u0 : After 19 159 0 18 :=
  after_end 159 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a159u0)

theorem row19a159n1 : Block 19 159 1 :=
  after_row 159 18 (by decide) s19a159u0

theorem row19a158n2 : Block 19 158 2 :=
  @merge 19 158 1 1 row19a158n1 row19a159n1

theorem row19a157n3 : Block 19 157 3 :=
  @merge 19 157 1 2 row19a157n1 row19a158n2

theorem s19a160u0 : After 19 160 0 18 :=
  after_end 160 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a160u0)

theorem row19a160n1 : Block 19 160 1 :=
  after_row 160 18 (by decide) s19a160u0

theorem s19a161u0 : After 19 161 0 18 :=
  after_end 161 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a161u0)

theorem row19a161n1 : Block 19 161 1 :=
  after_row 161 18 (by decide) s19a161u0

theorem s19a162u0 : After 19 162 0 18 :=
  after_end 162 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a162u0)

theorem row19a162n1 : Block 19 162 1 :=
  after_row 162 18 (by decide) s19a162u0

theorem row19a161n2 : Block 19 161 2 :=
  @merge 19 161 1 1 row19a161n1 row19a162n1

theorem row19a160n3 : Block 19 160 3 :=
  @merge 19 160 1 2 row19a160n1 row19a161n2

theorem row19a157n6 : Block 19 157 6 :=
  @merge 19 157 3 3 row19a157n3 row19a160n3

theorem row19a152n11 : Block 19 152 11 :=
  @merge 19 152 5 6 row19a152n5 row19a157n6

theorem s19a163u0 : After 19 163 0 18 :=
  after_end 163 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a163u0)

theorem row19a163n1 : Block 19 163 1 :=
  after_row 163 18 (by decide) s19a163u0

theorem s19a164u0 : After 19 164 0 18 :=
  after_end 164 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a164u0)

theorem row19a164n1 : Block 19 164 1 :=
  after_row 164 18 (by decide) s19a164u0

theorem s19a165u0 : After 19 165 0 18 :=
  after_end 165 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a165u0)

theorem row19a165n1 : Block 19 165 1 :=
  after_row 165 18 (by decide) s19a165u0

theorem row19a164n2 : Block 19 164 2 :=
  @merge 19 164 1 1 row19a164n1 row19a165n1

theorem row19a163n3 : Block 19 163 3 :=
  @merge 19 163 1 2 row19a163n1 row19a164n2

theorem s19a166u0 : After 19 166 0 18 :=
  after_end 166 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a166u0)

theorem row19a166n1 : Block 19 166 1 :=
  after_row 166 18 (by decide) s19a166u0

theorem s19a167u0 : After 19 167 0 18 :=
  after_end 167 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a167u0)

theorem row19a167n1 : Block 19 167 1 :=
  after_row 167 18 (by decide) s19a167u0

theorem s19a168u0 : After 19 168 0 18 :=
  after_end 168 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a168u0)

theorem row19a168n1 : Block 19 168 1 :=
  after_row 168 18 (by decide) s19a168u0

theorem row19a167n2 : Block 19 167 2 :=
  @merge 19 167 1 1 row19a167n1 row19a168n1

theorem row19a166n3 : Block 19 166 3 :=
  @merge 19 166 1 2 row19a166n1 row19a167n2

theorem row19a163n6 : Block 19 163 6 :=
  @merge 19 163 3 3 row19a163n3 row19a166n3

theorem s19a169u0 : After 19 169 0 18 :=
  after_end 169 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a169u0)

theorem row19a169n1 : Block 19 169 1 :=
  after_row 169 18 (by decide) s19a169u0

theorem s19a170u0 : After 19 170 0 18 :=
  after_end 170 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a170u0)

theorem row19a170n1 : Block 19 170 1 :=
  after_row 170 18 (by decide) s19a170u0

theorem s19a171u0 : After 19 171 0 18 :=
  after_end 171 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a171u0)

theorem row19a171n1 : Block 19 171 1 :=
  after_row 171 18 (by decide) s19a171u0

theorem row19a170n2 : Block 19 170 2 :=
  @merge 19 170 1 1 row19a170n1 row19a171n1

theorem row19a169n3 : Block 19 169 3 :=
  @merge 19 169 1 2 row19a169n1 row19a170n2

theorem s19a172u0 : After 19 172 0 18 :=
  after_end 172 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a172u0)

theorem row19a172n1 : Block 19 172 1 :=
  after_row 172 18 (by decide) s19a172u0

theorem s19a173u0 : After 19 173 0 18 :=
  after_end 173 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a173u0)

theorem row19a173n1 : Block 19 173 1 :=
  after_row 173 18 (by decide) s19a173u0

theorem s19a174u0 : After 19 174 0 18 :=
  after_end 174 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a174u0)

theorem row19a174n1 : Block 19 174 1 :=
  after_row 174 18 (by decide) s19a174u0

theorem row19a173n2 : Block 19 173 2 :=
  @merge 19 173 1 1 row19a173n1 row19a174n1

theorem row19a172n3 : Block 19 172 3 :=
  @merge 19 172 1 2 row19a172n1 row19a173n2

theorem row19a169n6 : Block 19 169 6 :=
  @merge 19 169 3 3 row19a169n3 row19a172n3

theorem row19a163n12 : Block 19 163 12 :=
  @merge 19 163 6 6 row19a163n6 row19a169n6

theorem row19a152n23 : Block 19 152 23 :=
  @merge 19 152 11 12 row19a152n11 row19a163n12

theorem row19a130n45 : Block 19 130 45 :=
  @merge 19 130 22 23 row19a130n22 row19a152n23

theorem s19a175u0 : After 19 175 0 18 :=
  after_end 175 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a175u0)

theorem row19a175n1 : Block 19 175 1 :=
  after_row 175 18 (by decide) s19a175u0

theorem s19a176u0 : After 19 176 0 18 :=
  after_end 176 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a176u0)

theorem row19a176n1 : Block 19 176 1 :=
  after_row 176 18 (by decide) s19a176u0

theorem row19a175n2 : Block 19 175 2 :=
  @merge 19 175 1 1 row19a175n1 row19a176n1

theorem s19a177u0 : After 19 177 0 18 :=
  after_end 177 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a177u0)

theorem row19a177n1 : Block 19 177 1 :=
  after_row 177 18 (by decide) s19a177u0

theorem s19a178u0 : After 19 178 0 18 :=
  after_end 178 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a178u0)

theorem row19a178n1 : Block 19 178 1 :=
  after_row 178 18 (by decide) s19a178u0

theorem s19a179u0 : After 19 179 0 18 :=
  after_end 179 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a179u0)

theorem row19a179n1 : Block 19 179 1 :=
  after_row 179 18 (by decide) s19a179u0

theorem row19a178n2 : Block 19 178 2 :=
  @merge 19 178 1 1 row19a178n1 row19a179n1

theorem row19a177n3 : Block 19 177 3 :=
  @merge 19 177 1 2 row19a177n1 row19a178n2

theorem row19a175n5 : Block 19 175 5 :=
  @merge 19 175 2 3 row19a175n2 row19a177n3

theorem s19a180u0 : After 19 180 0 18 :=
  after_end 180 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a180u0)

theorem row19a180n1 : Block 19 180 1 :=
  after_row 180 18 (by decide) s19a180u0

theorem s19a181u0 : After 19 181 0 18 :=
  after_end 181 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a181u0)

theorem row19a181n1 : Block 19 181 1 :=
  after_row 181 18 (by decide) s19a181u0

theorem s19a182u0 : After 19 182 0 18 :=
  after_end 182 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a182u0)

theorem row19a182n1 : Block 19 182 1 :=
  after_row 182 18 (by decide) s19a182u0

theorem row19a181n2 : Block 19 181 2 :=
  @merge 19 181 1 1 row19a181n1 row19a182n1

theorem row19a180n3 : Block 19 180 3 :=
  @merge 19 180 1 2 row19a180n1 row19a181n2

theorem s19a183u0 : After 19 183 0 18 :=
  after_end 183 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a183u0)

theorem row19a183n1 : Block 19 183 1 :=
  after_row 183 18 (by decide) s19a183u0

theorem s19a184u0 : After 19 184 0 18 :=
  after_end 184 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a184u0)

theorem row19a184n1 : Block 19 184 1 :=
  after_row 184 18 (by decide) s19a184u0

theorem s19a185u0 : After 19 185 0 18 :=
  after_end 185 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a185u0)

theorem row19a185n1 : Block 19 185 1 :=
  after_row 185 18 (by decide) s19a185u0

theorem row19a184n2 : Block 19 184 2 :=
  @merge 19 184 1 1 row19a184n1 row19a185n1

theorem row19a183n3 : Block 19 183 3 :=
  @merge 19 183 1 2 row19a183n1 row19a184n2

theorem row19a180n6 : Block 19 180 6 :=
  @merge 19 180 3 3 row19a180n3 row19a183n3

theorem row19a175n11 : Block 19 175 11 :=
  @merge 19 175 5 6 row19a175n5 row19a180n6

theorem s19a186u0 : After 19 186 0 18 :=
  after_end 186 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a186u0)

theorem row19a186n1 : Block 19 186 1 :=
  after_row 186 18 (by decide) s19a186u0

theorem s19a187u0 : After 19 187 0 18 :=
  after_end 187 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a187u0)

theorem row19a187n1 : Block 19 187 1 :=
  after_row 187 18 (by decide) s19a187u0

theorem row19a186n2 : Block 19 186 2 :=
  @merge 19 186 1 1 row19a186n1 row19a187n1

theorem s19a188u0 : After 19 188 0 18 :=
  after_end 188 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a188u0)

theorem row19a188n1 : Block 19 188 1 :=
  after_row 188 18 (by decide) s19a188u0

theorem s19a189u0 : After 19 189 0 18 :=
  after_end 189 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a189u0)

theorem row19a189n1 : Block 19 189 1 :=
  after_row 189 18 (by decide) s19a189u0

theorem s19a190u0 : After 19 190 0 18 :=
  after_end 190 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a190u0)

theorem row19a190n1 : Block 19 190 1 :=
  after_row 190 18 (by decide) s19a190u0

theorem row19a189n2 : Block 19 189 2 :=
  @merge 19 189 1 1 row19a189n1 row19a190n1

theorem row19a188n3 : Block 19 188 3 :=
  @merge 19 188 1 2 row19a188n1 row19a189n2

theorem row19a186n5 : Block 19 186 5 :=
  @merge 19 186 2 3 row19a186n2 row19a188n3

theorem s19a191u0 : After 19 191 0 18 :=
  after_end 191 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a191u0)

theorem row19a191n1 : Block 19 191 1 :=
  after_row 191 18 (by decide) s19a191u0

theorem s19a192u0 : After 19 192 0 18 :=
  after_end 192 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a192u0)

theorem row19a192n1 : Block 19 192 1 :=
  after_row 192 18 (by decide) s19a192u0

theorem s19a193u0 : After 19 193 0 18 :=
  after_end 193 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a193u0)

theorem row19a193n1 : Block 19 193 1 :=
  after_row 193 18 (by decide) s19a193u0

theorem row19a192n2 : Block 19 192 2 :=
  @merge 19 192 1 1 row19a192n1 row19a193n1

theorem row19a191n3 : Block 19 191 3 :=
  @merge 19 191 1 2 row19a191n1 row19a192n2

theorem s19a194u0 : After 19 194 0 18 :=
  after_end 194 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a194u0)

theorem row19a194n1 : Block 19 194 1 :=
  after_row 194 18 (by decide) s19a194u0

theorem s19a195u0 : After 19 195 0 18 :=
  after_end 195 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a195u0)

theorem row19a195n1 : Block 19 195 1 :=
  after_row 195 18 (by decide) s19a195u0

theorem s19a196u0 : After 19 196 0 18 :=
  after_end 196 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a196u0)

theorem row19a196n1 : Block 19 196 1 :=
  after_row 196 18 (by decide) s19a196u0

theorem row19a195n2 : Block 19 195 2 :=
  @merge 19 195 1 1 row19a195n1 row19a196n1

theorem row19a194n3 : Block 19 194 3 :=
  @merge 19 194 1 2 row19a194n1 row19a195n2

theorem row19a191n6 : Block 19 191 6 :=
  @merge 19 191 3 3 row19a191n3 row19a194n3

theorem row19a186n11 : Block 19 186 11 :=
  @merge 19 186 5 6 row19a186n5 row19a191n6

theorem row19a175n22 : Block 19 175 22 :=
  @merge 19 175 11 11 row19a175n11 row19a186n11

theorem s19a197u0 : After 19 197 0 18 :=
  after_end 197 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a197u0)

theorem row19a197n1 : Block 19 197 1 :=
  after_row 197 18 (by decide) s19a197u0

theorem s19a198u0 : After 19 198 0 18 :=
  after_end 198 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a198u0)

theorem row19a198n1 : Block 19 198 1 :=
  after_row 198 18 (by decide) s19a198u0

theorem row19a197n2 : Block 19 197 2 :=
  @merge 19 197 1 1 row19a197n1 row19a198n1

theorem s19a199u0 : After 19 199 0 18 :=
  after_end 199 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a199u0)

theorem row19a199n1 : Block 19 199 1 :=
  after_row 199 18 (by decide) s19a199u0

theorem s19a200u0 : After 19 200 0 18 :=
  after_end 200 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a200u0)

theorem row19a200n1 : Block 19 200 1 :=
  after_row 200 18 (by decide) s19a200u0

theorem s19a201u0 : After 19 201 0 18 :=
  after_end 201 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a201u0)

theorem row19a201n1 : Block 19 201 1 :=
  after_row 201 18 (by decide) s19a201u0

theorem row19a200n2 : Block 19 200 2 :=
  @merge 19 200 1 1 row19a200n1 row19a201n1

theorem row19a199n3 : Block 19 199 3 :=
  @merge 19 199 1 2 row19a199n1 row19a200n2

theorem row19a197n5 : Block 19 197 5 :=
  @merge 19 197 2 3 row19a197n2 row19a199n3

theorem s19a202u0 : After 19 202 0 18 :=
  after_end 202 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a202u0)

theorem row19a202n1 : Block 19 202 1 :=
  after_row 202 18 (by decide) s19a202u0

theorem s19a203u0 : After 19 203 0 18 :=
  after_end 203 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a203u0)

theorem row19a203n1 : Block 19 203 1 :=
  after_row 203 18 (by decide) s19a203u0

theorem s19a204u0 : After 19 204 0 18 :=
  after_end 204 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a204u0)

theorem row19a204n1 : Block 19 204 1 :=
  after_row 204 18 (by decide) s19a204u0

theorem row19a203n2 : Block 19 203 2 :=
  @merge 19 203 1 1 row19a203n1 row19a204n1

theorem row19a202n3 : Block 19 202 3 :=
  @merge 19 202 1 2 row19a202n1 row19a203n2

theorem s19a205u0 : After 19 205 0 18 :=
  after_end 205 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a205u0)

theorem row19a205n1 : Block 19 205 1 :=
  after_row 205 18 (by decide) s19a205u0

theorem s19a206u0 : After 19 206 0 18 :=
  after_end 206 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a206u0)

theorem row19a206n1 : Block 19 206 1 :=
  after_row 206 18 (by decide) s19a206u0

theorem s19a207u0 : After 19 207 0 18 :=
  after_end 207 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a207u0)

theorem row19a207n1 : Block 19 207 1 :=
  after_row 207 18 (by decide) s19a207u0

theorem row19a206n2 : Block 19 206 2 :=
  @merge 19 206 1 1 row19a206n1 row19a207n1

theorem row19a205n3 : Block 19 205 3 :=
  @merge 19 205 1 2 row19a205n1 row19a206n2

theorem row19a202n6 : Block 19 202 6 :=
  @merge 19 202 3 3 row19a202n3 row19a205n3

theorem row19a197n11 : Block 19 197 11 :=
  @merge 19 197 5 6 row19a197n5 row19a202n6

theorem s19a208u0 : After 19 208 0 18 :=
  after_end 208 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a208u0)

theorem row19a208n1 : Block 19 208 1 :=
  after_row 208 18 (by decide) s19a208u0

theorem s19a209u0 : After 19 209 0 18 :=
  after_end 209 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a209u0)

theorem row19a209n1 : Block 19 209 1 :=
  after_row 209 18 (by decide) s19a209u0

theorem s19a210u0 : After 19 210 0 18 :=
  after_end 210 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a210u0)

theorem row19a210n1 : Block 19 210 1 :=
  after_row 210 18 (by decide) s19a210u0

theorem row19a209n2 : Block 19 209 2 :=
  @merge 19 209 1 1 row19a209n1 row19a210n1

theorem row19a208n3 : Block 19 208 3 :=
  @merge 19 208 1 2 row19a208n1 row19a209n2

theorem s19a211u0 : After 19 211 0 18 :=
  after_end 211 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a211u0)

theorem row19a211n1 : Block 19 211 1 :=
  after_row 211 18 (by decide) s19a211u0

theorem s19a212u0 : After 19 212 0 18 :=
  after_end 212 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a212u0)

theorem row19a212n1 : Block 19 212 1 :=
  after_row 212 18 (by decide) s19a212u0

theorem s19a213u0 : After 19 213 0 18 :=
  after_end 213 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a213u0)

theorem row19a213n1 : Block 19 213 1 :=
  after_row 213 18 (by decide) s19a213u0

theorem row19a212n2 : Block 19 212 2 :=
  @merge 19 212 1 1 row19a212n1 row19a213n1

theorem row19a211n3 : Block 19 211 3 :=
  @merge 19 211 1 2 row19a211n1 row19a212n2

theorem row19a208n6 : Block 19 208 6 :=
  @merge 19 208 3 3 row19a208n3 row19a211n3

theorem s19a214u0 : After 19 214 0 18 :=
  after_end 214 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a214u0)

theorem row19a214n1 : Block 19 214 1 :=
  after_row 214 18 (by decide) s19a214u0

theorem s19a215u0 : After 19 215 0 18 :=
  after_end 215 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a215u0)

theorem row19a215n1 : Block 19 215 1 :=
  after_row 215 18 (by decide) s19a215u0

theorem s19a216u0 : After 19 216 0 18 :=
  after_end 216 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a216u0)

theorem row19a216n1 : Block 19 216 1 :=
  after_row 216 18 (by decide) s19a216u0

theorem row19a215n2 : Block 19 215 2 :=
  @merge 19 215 1 1 row19a215n1 row19a216n1

theorem row19a214n3 : Block 19 214 3 :=
  @merge 19 214 1 2 row19a214n1 row19a215n2

theorem s19a217u0 : After 19 217 0 18 :=
  after_end 217 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a217u0)

theorem row19a217n1 : Block 19 217 1 :=
  after_row 217 18 (by decide) s19a217u0

theorem s19a218u0 : After 19 218 0 18 :=
  after_end 218 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a218u0)

theorem row19a218n1 : Block 19 218 1 :=
  after_row 218 18 (by decide) s19a218u0

theorem s19a219u0 : After 19 219 0 18 :=
  after_end 219 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a219u0)

theorem row19a219n1 : Block 19 219 1 :=
  after_row 219 18 (by decide) s19a219u0

theorem row19a218n2 : Block 19 218 2 :=
  @merge 19 218 1 1 row19a218n1 row19a219n1

theorem row19a217n3 : Block 19 217 3 :=
  @merge 19 217 1 2 row19a217n1 row19a218n2

theorem row19a214n6 : Block 19 214 6 :=
  @merge 19 214 3 3 row19a214n3 row19a217n3

theorem row19a208n12 : Block 19 208 12 :=
  @merge 19 208 6 6 row19a208n6 row19a214n6

theorem row19a197n23 : Block 19 197 23 :=
  @merge 19 197 11 12 row19a197n11 row19a208n12

theorem row19a175n45 : Block 19 175 45 :=
  @merge 19 175 22 23 row19a175n22 row19a197n23

theorem row19a130n90 : Block 19 130 90 :=
  @merge 19 130 45 45 row19a130n45 row19a175n45

theorem s19a220u0 : After 19 220 0 18 :=
  after_end 220 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a220u0)

theorem row19a220n1 : Block 19 220 1 :=
  after_row 220 18 (by decide) s19a220u0

theorem s19a221u0 : After 19 221 0 18 :=
  after_end 221 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a221u0)

theorem row19a221n1 : Block 19 221 1 :=
  after_row 221 18 (by decide) s19a221u0

theorem row19a220n2 : Block 19 220 2 :=
  @merge 19 220 1 1 row19a220n1 row19a221n1

theorem s19a222u0 : After 19 222 0 18 :=
  after_end 222 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a222u0)

theorem row19a222n1 : Block 19 222 1 :=
  after_row 222 18 (by decide) s19a222u0

theorem s19a223u0 : After 19 223 0 18 :=
  after_end 223 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a223u0)

theorem row19a223n1 : Block 19 223 1 :=
  after_row 223 18 (by decide) s19a223u0

theorem s19a224u0 : After 19 224 0 18 :=
  after_end 224 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a224u0)

theorem row19a224n1 : Block 19 224 1 :=
  after_row 224 18 (by decide) s19a224u0

theorem row19a223n2 : Block 19 223 2 :=
  @merge 19 223 1 1 row19a223n1 row19a224n1

theorem row19a222n3 : Block 19 222 3 :=
  @merge 19 222 1 2 row19a222n1 row19a223n2

theorem row19a220n5 : Block 19 220 5 :=
  @merge 19 220 2 3 row19a220n2 row19a222n3

theorem s19a225u0 : After 19 225 0 18 :=
  after_end 225 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a225u0)

theorem row19a225n1 : Block 19 225 1 :=
  after_row 225 18 (by decide) s19a225u0

theorem s19a226u0 : After 19 226 0 18 :=
  after_end 226 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a226u0)

theorem row19a226n1 : Block 19 226 1 :=
  after_row 226 18 (by decide) s19a226u0

theorem s19a227u0 : After 19 227 0 18 :=
  after_end 227 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a227u0)

theorem row19a227n1 : Block 19 227 1 :=
  after_row 227 18 (by decide) s19a227u0

theorem row19a226n2 : Block 19 226 2 :=
  @merge 19 226 1 1 row19a226n1 row19a227n1

theorem row19a225n3 : Block 19 225 3 :=
  @merge 19 225 1 2 row19a225n1 row19a226n2

theorem s19a228u0 : After 19 228 0 18 :=
  after_end 228 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a228u0)

theorem row19a228n1 : Block 19 228 1 :=
  after_row 228 18 (by decide) s19a228u0

theorem s19a229u0 : After 19 229 0 18 :=
  after_end 229 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a229u0)

theorem row19a229n1 : Block 19 229 1 :=
  after_row 229 18 (by decide) s19a229u0

theorem s19a230u0 : After 19 230 0 18 :=
  after_end 230 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a230u0)

theorem row19a230n1 : Block 19 230 1 :=
  after_row 230 18 (by decide) s19a230u0

theorem row19a229n2 : Block 19 229 2 :=
  @merge 19 229 1 1 row19a229n1 row19a230n1

theorem row19a228n3 : Block 19 228 3 :=
  @merge 19 228 1 2 row19a228n1 row19a229n2

theorem row19a225n6 : Block 19 225 6 :=
  @merge 19 225 3 3 row19a225n3 row19a228n3

theorem row19a220n11 : Block 19 220 11 :=
  @merge 19 220 5 6 row19a220n5 row19a225n6

theorem s19a231u0 : After 19 231 0 18 :=
  after_end 231 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a231u0)

theorem row19a231n1 : Block 19 231 1 :=
  after_row 231 18 (by decide) s19a231u0

theorem s19a232u0 : After 19 232 0 18 :=
  after_end 232 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a232u0)

theorem row19a232n1 : Block 19 232 1 :=
  after_row 232 18 (by decide) s19a232u0

theorem s19a233u0 : After 19 233 0 18 :=
  after_end 233 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a233u0)

theorem row19a233n1 : Block 19 233 1 :=
  after_row 233 18 (by decide) s19a233u0

theorem row19a232n2 : Block 19 232 2 :=
  @merge 19 232 1 1 row19a232n1 row19a233n1

theorem row19a231n3 : Block 19 231 3 :=
  @merge 19 231 1 2 row19a231n1 row19a232n2

theorem s19a234u0 : After 19 234 0 18 :=
  after_end 234 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a234u0)

theorem row19a234n1 : Block 19 234 1 :=
  after_row 234 18 (by decide) s19a234u0

theorem s19a235u0 : After 19 235 0 18 :=
  after_end 235 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a235u0)

theorem row19a235n1 : Block 19 235 1 :=
  after_row 235 18 (by decide) s19a235u0

theorem s19a236u0 : After 19 236 0 18 :=
  after_end 236 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a236u0)

theorem row19a236n1 : Block 19 236 1 :=
  after_row 236 18 (by decide) s19a236u0

theorem row19a235n2 : Block 19 235 2 :=
  @merge 19 235 1 1 row19a235n1 row19a236n1

theorem row19a234n3 : Block 19 234 3 :=
  @merge 19 234 1 2 row19a234n1 row19a235n2

theorem row19a231n6 : Block 19 231 6 :=
  @merge 19 231 3 3 row19a231n3 row19a234n3

theorem s19a237u0 : After 19 237 0 18 :=
  after_end 237 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a237u0)

theorem row19a237n1 : Block 19 237 1 :=
  after_row 237 18 (by decide) s19a237u0

theorem s19a238u0 : After 19 238 0 18 :=
  after_end 238 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a238u0)

theorem row19a238n1 : Block 19 238 1 :=
  after_row 238 18 (by decide) s19a238u0

theorem s19a239u0 : After 19 239 0 18 :=
  after_end 239 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a239u0)

theorem row19a239n1 : Block 19 239 1 :=
  after_row 239 18 (by decide) s19a239u0

theorem row19a238n2 : Block 19 238 2 :=
  @merge 19 238 1 1 row19a238n1 row19a239n1

theorem row19a237n3 : Block 19 237 3 :=
  @merge 19 237 1 2 row19a237n1 row19a238n2

theorem s19a240u0 : After 19 240 0 18 :=
  after_end 240 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a240u0)

theorem row19a240n1 : Block 19 240 1 :=
  after_row 240 18 (by decide) s19a240u0

theorem s19a241u0 : After 19 241 0 18 :=
  after_end 241 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a241u0)

theorem row19a241n1 : Block 19 241 1 :=
  after_row 241 18 (by decide) s19a241u0

theorem s19a242u0 : After 19 242 0 18 :=
  after_end 242 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a242u0)

theorem row19a242n1 : Block 19 242 1 :=
  after_row 242 18 (by decide) s19a242u0

theorem row19a241n2 : Block 19 241 2 :=
  @merge 19 241 1 1 row19a241n1 row19a242n1

theorem row19a240n3 : Block 19 240 3 :=
  @merge 19 240 1 2 row19a240n1 row19a241n2

theorem row19a237n6 : Block 19 237 6 :=
  @merge 19 237 3 3 row19a237n3 row19a240n3

theorem row19a231n12 : Block 19 231 12 :=
  @merge 19 231 6 6 row19a231n6 row19a237n6

theorem row19a220n23 : Block 19 220 23 :=
  @merge 19 220 11 12 row19a220n11 row19a231n12

theorem s19a243u0 : After 19 243 0 18 :=
  after_end 243 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a243u0)

theorem row19a243n1 : Block 19 243 1 :=
  after_row 243 18 (by decide) s19a243u0

theorem s19a244u0 : After 19 244 0 18 :=
  after_end 244 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a244u0)

theorem row19a244n1 : Block 19 244 1 :=
  after_row 244 18 (by decide) s19a244u0

theorem s19a245u0 : After 19 245 0 18 :=
  after_end 245 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a245u0)

theorem row19a245n1 : Block 19 245 1 :=
  after_row 245 18 (by decide) s19a245u0

theorem row19a244n2 : Block 19 244 2 :=
  @merge 19 244 1 1 row19a244n1 row19a245n1

theorem row19a243n3 : Block 19 243 3 :=
  @merge 19 243 1 2 row19a243n1 row19a244n2

theorem s19a246u0 : After 19 246 0 18 :=
  after_end 246 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a246u0)

theorem row19a246n1 : Block 19 246 1 :=
  after_row 246 18 (by decide) s19a246u0

theorem s19a247u0 : After 19 247 0 18 :=
  after_end 247 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a247u0)

theorem row19a247n1 : Block 19 247 1 :=
  after_row 247 18 (by decide) s19a247u0

theorem s19a248u0 : After 19 248 0 18 :=
  after_end 248 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a248u0)

theorem row19a248n1 : Block 19 248 1 :=
  after_row 248 18 (by decide) s19a248u0

theorem row19a247n2 : Block 19 247 2 :=
  @merge 19 247 1 1 row19a247n1 row19a248n1

theorem row19a246n3 : Block 19 246 3 :=
  @merge 19 246 1 2 row19a246n1 row19a247n2

theorem row19a243n6 : Block 19 243 6 :=
  @merge 19 243 3 3 row19a243n3 row19a246n3

theorem s19a249u0 : After 19 249 0 18 :=
  after_end 249 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a249u0)

theorem row19a249n1 : Block 19 249 1 :=
  after_row 249 18 (by decide) s19a249u0

theorem s19a250u0 : After 19 250 0 18 :=
  after_end 250 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a250u0)

theorem row19a250n1 : Block 19 250 1 :=
  after_row 250 18 (by decide) s19a250u0

theorem s19a251u0 : After 19 251 0 18 :=
  after_end 251 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a251u0)

theorem row19a251n1 : Block 19 251 1 :=
  after_row 251 18 (by decide) s19a251u0

theorem row19a250n2 : Block 19 250 2 :=
  @merge 19 250 1 1 row19a250n1 row19a251n1

theorem row19a249n3 : Block 19 249 3 :=
  @merge 19 249 1 2 row19a249n1 row19a250n2

theorem s19a252u0 : After 19 252 0 18 :=
  after_end 252 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a252u0)

theorem row19a252n1 : Block 19 252 1 :=
  after_row 252 18 (by decide) s19a252u0

theorem s19a253u0 : After 19 253 0 18 :=
  after_end 253 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a253u0)

theorem row19a253n1 : Block 19 253 1 :=
  after_row 253 18 (by decide) s19a253u0

theorem s19a254u0 : After 19 254 0 18 :=
  after_end 254 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a254u0)

theorem row19a254n1 : Block 19 254 1 :=
  after_row 254 18 (by decide) s19a254u0

theorem row19a253n2 : Block 19 253 2 :=
  @merge 19 253 1 1 row19a253n1 row19a254n1

theorem row19a252n3 : Block 19 252 3 :=
  @merge 19 252 1 2 row19a252n1 row19a253n2

theorem row19a249n6 : Block 19 249 6 :=
  @merge 19 249 3 3 row19a249n3 row19a252n3

theorem row19a243n12 : Block 19 243 12 :=
  @merge 19 243 6 6 row19a243n6 row19a249n6

theorem s19a255u0 : After 19 255 0 18 :=
  after_end 255 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a255u0)

theorem row19a255n1 : Block 19 255 1 :=
  after_row 255 18 (by decide) s19a255u0

theorem s19a256u0 : After 19 256 0 18 :=
  after_end 256 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a256u0)

theorem row19a256n1 : Block 19 256 1 :=
  after_row 256 18 (by decide) s19a256u0

theorem s19a257u0 : After 19 257 0 18 :=
  after_end 257 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a257u0)

theorem row19a257n1 : Block 19 257 1 :=
  after_row 257 18 (by decide) s19a257u0

theorem row19a256n2 : Block 19 256 2 :=
  @merge 19 256 1 1 row19a256n1 row19a257n1

theorem row19a255n3 : Block 19 255 3 :=
  @merge 19 255 1 2 row19a255n1 row19a256n2

theorem s19a258u0 : After 19 258 0 18 :=
  after_end 258 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a258u0)

theorem row19a258n1 : Block 19 258 1 :=
  after_row 258 18 (by decide) s19a258u0

theorem s19a259u0 : After 19 259 0 18 :=
  after_end 259 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a259u0)

theorem row19a259n1 : Block 19 259 1 :=
  after_row 259 18 (by decide) s19a259u0

theorem s19a260u0 : After 19 260 0 18 :=
  after_end 260 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a260u0)

theorem row19a260n1 : Block 19 260 1 :=
  after_row 260 18 (by decide) s19a260u0

theorem row19a259n2 : Block 19 259 2 :=
  @merge 19 259 1 1 row19a259n1 row19a260n1

theorem row19a258n3 : Block 19 258 3 :=
  @merge 19 258 1 2 row19a258n1 row19a259n2

theorem row19a255n6 : Block 19 255 6 :=
  @merge 19 255 3 3 row19a255n3 row19a258n3

theorem s19a261u0 : After 19 261 0 18 :=
  after_end 261 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a261u0)

theorem row19a261n1 : Block 19 261 1 :=
  after_row 261 18 (by decide) s19a261u0

theorem s19a262u0 : After 19 262 0 18 :=
  after_end 262 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a262u0)

theorem row19a262n1 : Block 19 262 1 :=
  after_row 262 18 (by decide) s19a262u0

theorem s19a263u0 : After 19 263 0 18 :=
  after_end 263 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a263u0)

theorem row19a263n1 : Block 19 263 1 :=
  after_row 263 18 (by decide) s19a263u0

theorem row19a262n2 : Block 19 262 2 :=
  @merge 19 262 1 1 row19a262n1 row19a263n1

theorem row19a261n3 : Block 19 261 3 :=
  @merge 19 261 1 2 row19a261n1 row19a262n2

theorem s19a264u0 : After 19 264 0 18 :=
  after_end 264 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a264u0)

theorem row19a264n1 : Block 19 264 1 :=
  after_row 264 18 (by decide) s19a264u0

theorem s19a265u0 : After 19 265 0 18 :=
  after_end 265 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a265u0)

theorem row19a265n1 : Block 19 265 1 :=
  after_row 265 18 (by decide) s19a265u0

theorem s19a266u0 : After 19 266 0 18 :=
  after_end 266 0 18 (by decide) (by decide) (Light.liftFew Light.cs19a266u0)

theorem row19a266n1 : Block 19 266 1 :=
  after_row 266 18 (by decide) s19a266u0

theorem row19a265n2 : Block 19 265 2 :=
  @merge 19 265 1 1 row19a265n1 row19a266n1

theorem row19a264n3 : Block 19 264 3 :=
  @merge 19 264 1 2 row19a264n1 row19a265n2

theorem row19a261n6 : Block 19 261 6 :=
  @merge 19 261 3 3 row19a261n3 row19a264n3

theorem row19a255n12 : Block 19 255 12 :=
  @merge 19 255 6 6 row19a255n6 row19a261n6

theorem row19a243n24 : Block 19 243 24 :=
  @merge 19 243 12 12 row19a243n12 row19a255n12

theorem row19a220n47 : Block 19 220 47 :=
  @merge 19 220 23 24 row19a220n23 row19a243n24

theorem row19a130n137 : Block 19 130 137 :=
  @merge 19 130 90 47 row19a130n90 row19a220n47

theorem row19a40n227 : Block 19 40 227 :=
  @merge 19 40 90 137 row19a40n90 row19a130n137

theorem s20a42u0 : After 20 42 0 19 :=
  after_end 42 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a42u0)

theorem row20a42n1 : Block 20 42 1 :=
  after_row 42 19 (by decide) s20a42u0

theorem s20a43u0 : After 20 43 0 19 :=
  after_end 43 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a43u0)

theorem row20a43n1 : Block 20 43 1 :=
  after_row 43 19 (by decide) s20a43u0

theorem row20a42n2 : Block 20 42 2 :=
  @merge 20 42 1 1 row20a42n1 row20a43n1

theorem s20a44u0 : After 20 44 0 19 :=
  after_end 44 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a44u0)

theorem row20a44n1 : Block 20 44 1 :=
  after_row 44 19 (by decide) s20a44u0

theorem s20a45u0 : After 20 45 0 19 :=
  after_end 45 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a45u0)

theorem row20a45n1 : Block 20 45 1 :=
  after_row 45 19 (by decide) s20a45u0

theorem s20a46u0 : After 20 46 0 19 :=
  after_end 46 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a46u0)

theorem row20a46n1 : Block 20 46 1 :=
  after_row 46 19 (by decide) s20a46u0

theorem row20a45n2 : Block 20 45 2 :=
  @merge 20 45 1 1 row20a45n1 row20a46n1

theorem row20a44n3 : Block 20 44 3 :=
  @merge 20 44 1 2 row20a44n1 row20a45n2

theorem row20a42n5 : Block 20 42 5 :=
  @merge 20 42 2 3 row20a42n2 row20a44n3

theorem s20a47u0 : After 20 47 0 19 :=
  after_end 47 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a47u0)

theorem row20a47n1 : Block 20 47 1 :=
  after_row 47 19 (by decide) s20a47u0

theorem s20a48u0 : After 20 48 0 19 :=
  after_end 48 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a48u0)

theorem row20a48n1 : Block 20 48 1 :=
  after_row 48 19 (by decide) s20a48u0

theorem s20a49u0 : After 20 49 0 19 :=
  after_end 49 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a49u0)

theorem row20a49n1 : Block 20 49 1 :=
  after_row 49 19 (by decide) s20a49u0

theorem row20a48n2 : Block 20 48 2 :=
  @merge 20 48 1 1 row20a48n1 row20a49n1

theorem row20a47n3 : Block 20 47 3 :=
  @merge 20 47 1 2 row20a47n1 row20a48n2

theorem s20a50u0 : After 20 50 0 19 :=
  after_end 50 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a50u0)

theorem row20a50n1 : Block 20 50 1 :=
  after_row 50 19 (by decide) s20a50u0

theorem s20a51u0 : After 20 51 0 19 :=
  after_end 51 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a51u0)

theorem row20a51n1 : Block 20 51 1 :=
  after_row 51 19 (by decide) s20a51u0

theorem s20a52u0 : After 20 52 0 19 :=
  after_end 52 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a52u0)

theorem row20a52n1 : Block 20 52 1 :=
  after_row 52 19 (by decide) s20a52u0

theorem row20a51n2 : Block 20 51 2 :=
  @merge 20 51 1 1 row20a51n1 row20a52n1

theorem row20a50n3 : Block 20 50 3 :=
  @merge 20 50 1 2 row20a50n1 row20a51n2

theorem row20a47n6 : Block 20 47 6 :=
  @merge 20 47 3 3 row20a47n3 row20a50n3

theorem row20a42n11 : Block 20 42 11 :=
  @merge 20 42 5 6 row20a42n5 row20a47n6

theorem s20a53u0 : After 20 53 0 19 :=
  after_end 53 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a53u0)

theorem row20a53n1 : Block 20 53 1 :=
  after_row 53 19 (by decide) s20a53u0

theorem s20a54u0 : After 20 54 0 19 :=
  after_end 54 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a54u0)

theorem row20a54n1 : Block 20 54 1 :=
  after_row 54 19 (by decide) s20a54u0

theorem row20a53n2 : Block 20 53 2 :=
  @merge 20 53 1 1 row20a53n1 row20a54n1

theorem s20a55u0 : After 20 55 0 19 :=
  after_end 55 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a55u0)

theorem row20a55n1 : Block 20 55 1 :=
  after_row 55 19 (by decide) s20a55u0

theorem s20a56u0 : After 20 56 0 19 :=
  after_end 56 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a56u0)

theorem row20a56n1 : Block 20 56 1 :=
  after_row 56 19 (by decide) s20a56u0

theorem s20a57u0 : After 20 57 0 19 :=
  after_end 57 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a57u0)

theorem row20a57n1 : Block 20 57 1 :=
  after_row 57 19 (by decide) s20a57u0

theorem row20a56n2 : Block 20 56 2 :=
  @merge 20 56 1 1 row20a56n1 row20a57n1

theorem row20a55n3 : Block 20 55 3 :=
  @merge 20 55 1 2 row20a55n1 row20a56n2

theorem row20a53n5 : Block 20 53 5 :=
  @merge 20 53 2 3 row20a53n2 row20a55n3

theorem s20a58u0 : After 20 58 0 19 :=
  after_end 58 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a58u0)

theorem row20a58n1 : Block 20 58 1 :=
  after_row 58 19 (by decide) s20a58u0

theorem s20a59u0 : After 20 59 0 19 :=
  after_end 59 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a59u0)

theorem row20a59n1 : Block 20 59 1 :=
  after_row 59 19 (by decide) s20a59u0

theorem s20a60u0 : After 20 60 0 19 :=
  after_end 60 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a60u0)

theorem row20a60n1 : Block 20 60 1 :=
  after_row 60 19 (by decide) s20a60u0

theorem row20a59n2 : Block 20 59 2 :=
  @merge 20 59 1 1 row20a59n1 row20a60n1

theorem row20a58n3 : Block 20 58 3 :=
  @merge 20 58 1 2 row20a58n1 row20a59n2

theorem s20a61u0 : After 20 61 0 19 :=
  after_end 61 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a61u0)

theorem row20a61n1 : Block 20 61 1 :=
  after_row 61 19 (by decide) s20a61u0

theorem s20a62u0 : After 20 62 0 19 :=
  after_end 62 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a62u0)

theorem row20a62n1 : Block 20 62 1 :=
  after_row 62 19 (by decide) s20a62u0

theorem s20a63u0 : After 20 63 0 19 :=
  after_end 63 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a63u0)

theorem row20a63n1 : Block 20 63 1 :=
  after_row 63 19 (by decide) s20a63u0

theorem row20a62n2 : Block 20 62 2 :=
  @merge 20 62 1 1 row20a62n1 row20a63n1

theorem row20a61n3 : Block 20 61 3 :=
  @merge 20 61 1 2 row20a61n1 row20a62n2

theorem row20a58n6 : Block 20 58 6 :=
  @merge 20 58 3 3 row20a58n3 row20a61n3

theorem row20a53n11 : Block 20 53 11 :=
  @merge 20 53 5 6 row20a53n5 row20a58n6

theorem row20a42n22 : Block 20 42 22 :=
  @merge 20 42 11 11 row20a42n11 row20a53n11

theorem s20a64u0 : After 20 64 0 19 :=
  after_end 64 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a64u0)

theorem row20a64n1 : Block 20 64 1 :=
  after_row 64 19 (by decide) s20a64u0

theorem s20a65u0 : After 20 65 0 19 :=
  after_end 65 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a65u0)

theorem row20a65n1 : Block 20 65 1 :=
  after_row 65 19 (by decide) s20a65u0

theorem row20a64n2 : Block 20 64 2 :=
  @merge 20 64 1 1 row20a64n1 row20a65n1

theorem s20a66u0 : After 20 66 0 19 :=
  after_end 66 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a66u0)

theorem row20a66n1 : Block 20 66 1 :=
  after_row 66 19 (by decide) s20a66u0

theorem s20a67u0 : After 20 67 0 19 :=
  after_end 67 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a67u0)

theorem row20a67n1 : Block 20 67 1 :=
  after_row 67 19 (by decide) s20a67u0

theorem s20a68u0 : After 20 68 0 19 :=
  after_end 68 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a68u0)

theorem row20a68n1 : Block 20 68 1 :=
  after_row 68 19 (by decide) s20a68u0

theorem row20a67n2 : Block 20 67 2 :=
  @merge 20 67 1 1 row20a67n1 row20a68n1

theorem row20a66n3 : Block 20 66 3 :=
  @merge 20 66 1 2 row20a66n1 row20a67n2

theorem row20a64n5 : Block 20 64 5 :=
  @merge 20 64 2 3 row20a64n2 row20a66n3

theorem s20a69u0 : After 20 69 0 19 :=
  after_end 69 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a69u0)

theorem row20a69n1 : Block 20 69 1 :=
  after_row 69 19 (by decide) s20a69u0

theorem s20a70u0 : After 20 70 0 19 :=
  after_end 70 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a70u0)

theorem row20a70n1 : Block 20 70 1 :=
  after_row 70 19 (by decide) s20a70u0

theorem s20a71u0 : After 20 71 0 19 :=
  after_end 71 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a71u0)

theorem row20a71n1 : Block 20 71 1 :=
  after_row 71 19 (by decide) s20a71u0

theorem row20a70n2 : Block 20 70 2 :=
  @merge 20 70 1 1 row20a70n1 row20a71n1

theorem row20a69n3 : Block 20 69 3 :=
  @merge 20 69 1 2 row20a69n1 row20a70n2

theorem s20a72u0 : After 20 72 0 19 :=
  after_end 72 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a72u0)

theorem row20a72n1 : Block 20 72 1 :=
  after_row 72 19 (by decide) s20a72u0

theorem s20a73u0 : After 20 73 0 19 :=
  after_end 73 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a73u0)

theorem row20a73n1 : Block 20 73 1 :=
  after_row 73 19 (by decide) s20a73u0

theorem s20a74u0 : After 20 74 0 19 :=
  after_end 74 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a74u0)

theorem row20a74n1 : Block 20 74 1 :=
  after_row 74 19 (by decide) s20a74u0

theorem row20a73n2 : Block 20 73 2 :=
  @merge 20 73 1 1 row20a73n1 row20a74n1

theorem row20a72n3 : Block 20 72 3 :=
  @merge 20 72 1 2 row20a72n1 row20a73n2

theorem row20a69n6 : Block 20 69 6 :=
  @merge 20 69 3 3 row20a69n3 row20a72n3

theorem row20a64n11 : Block 20 64 11 :=
  @merge 20 64 5 6 row20a64n5 row20a69n6

theorem s20a75u0 : After 20 75 0 19 :=
  after_end 75 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a75u0)

theorem row20a75n1 : Block 20 75 1 :=
  after_row 75 19 (by decide) s20a75u0

theorem s20a76u0 : After 20 76 0 19 :=
  after_end 76 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a76u0)

theorem row20a76n1 : Block 20 76 1 :=
  after_row 76 19 (by decide) s20a76u0

theorem s20a77u0 : After 20 77 0 19 :=
  after_end 77 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a77u0)

theorem row20a77n1 : Block 20 77 1 :=
  after_row 77 19 (by decide) s20a77u0

theorem row20a76n2 : Block 20 76 2 :=
  @merge 20 76 1 1 row20a76n1 row20a77n1

theorem row20a75n3 : Block 20 75 3 :=
  @merge 20 75 1 2 row20a75n1 row20a76n2

theorem s20a78u0 : After 20 78 0 19 :=
  after_end 78 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a78u0)

theorem row20a78n1 : Block 20 78 1 :=
  after_row 78 19 (by decide) s20a78u0

theorem s20a79u0 : After 20 79 0 19 :=
  after_end 79 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a79u0)

theorem row20a79n1 : Block 20 79 1 :=
  after_row 79 19 (by decide) s20a79u0

theorem s20a80u0 : After 20 80 0 19 :=
  after_end 80 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a80u0)

theorem row20a80n1 : Block 20 80 1 :=
  after_row 80 19 (by decide) s20a80u0

theorem row20a79n2 : Block 20 79 2 :=
  @merge 20 79 1 1 row20a79n1 row20a80n1

theorem row20a78n3 : Block 20 78 3 :=
  @merge 20 78 1 2 row20a78n1 row20a79n2

theorem row20a75n6 : Block 20 75 6 :=
  @merge 20 75 3 3 row20a75n3 row20a78n3

theorem s20a81u0 : After 20 81 0 19 :=
  after_end 81 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a81u0)

theorem row20a81n1 : Block 20 81 1 :=
  after_row 81 19 (by decide) s20a81u0

theorem s20a82u0 : After 20 82 0 19 :=
  after_end 82 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a82u0)

theorem row20a82n1 : Block 20 82 1 :=
  after_row 82 19 (by decide) s20a82u0

theorem s20a83u0 : After 20 83 0 19 :=
  after_end 83 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a83u0)

theorem row20a83n1 : Block 20 83 1 :=
  after_row 83 19 (by decide) s20a83u0

theorem row20a82n2 : Block 20 82 2 :=
  @merge 20 82 1 1 row20a82n1 row20a83n1

theorem row20a81n3 : Block 20 81 3 :=
  @merge 20 81 1 2 row20a81n1 row20a82n2

theorem s20a84u0 : After 20 84 0 19 :=
  after_end 84 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a84u0)

theorem row20a84n1 : Block 20 84 1 :=
  after_row 84 19 (by decide) s20a84u0

theorem s20a85u0 : After 20 85 0 19 :=
  after_end 85 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a85u0)

theorem row20a85n1 : Block 20 85 1 :=
  after_row 85 19 (by decide) s20a85u0

theorem s20a86u0 : After 20 86 0 19 :=
  after_end 86 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a86u0)

theorem row20a86n1 : Block 20 86 1 :=
  after_row 86 19 (by decide) s20a86u0

theorem row20a85n2 : Block 20 85 2 :=
  @merge 20 85 1 1 row20a85n1 row20a86n1

theorem row20a84n3 : Block 20 84 3 :=
  @merge 20 84 1 2 row20a84n1 row20a85n2

theorem row20a81n6 : Block 20 81 6 :=
  @merge 20 81 3 3 row20a81n3 row20a84n3

theorem row20a75n12 : Block 20 75 12 :=
  @merge 20 75 6 6 row20a75n6 row20a81n6

theorem row20a64n23 : Block 20 64 23 :=
  @merge 20 64 11 12 row20a64n11 row20a75n12

theorem row20a42n45 : Block 20 42 45 :=
  @merge 20 42 22 23 row20a42n22 row20a64n23

theorem s20a87u0 : After 20 87 0 19 :=
  after_end 87 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a87u0)

theorem row20a87n1 : Block 20 87 1 :=
  after_row 87 19 (by decide) s20a87u0

theorem s20a88u0 : After 20 88 0 19 :=
  after_end 88 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a88u0)

theorem row20a88n1 : Block 20 88 1 :=
  after_row 88 19 (by decide) s20a88u0

theorem row20a87n2 : Block 20 87 2 :=
  @merge 20 87 1 1 row20a87n1 row20a88n1

theorem s20a89u0 : After 20 89 0 19 :=
  after_end 89 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a89u0)

theorem row20a89n1 : Block 20 89 1 :=
  after_row 89 19 (by decide) s20a89u0

theorem s20a90u0 : After 20 90 0 19 :=
  after_end 90 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a90u0)

theorem row20a90n1 : Block 20 90 1 :=
  after_row 90 19 (by decide) s20a90u0

theorem s20a91u0 : After 20 91 0 19 :=
  after_end 91 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a91u0)

theorem row20a91n1 : Block 20 91 1 :=
  after_row 91 19 (by decide) s20a91u0

theorem row20a90n2 : Block 20 90 2 :=
  @merge 20 90 1 1 row20a90n1 row20a91n1

theorem row20a89n3 : Block 20 89 3 :=
  @merge 20 89 1 2 row20a89n1 row20a90n2

theorem row20a87n5 : Block 20 87 5 :=
  @merge 20 87 2 3 row20a87n2 row20a89n3

theorem s20a92u0 : After 20 92 0 19 :=
  after_end 92 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a92u0)

theorem row20a92n1 : Block 20 92 1 :=
  after_row 92 19 (by decide) s20a92u0

theorem s20a93u0 : After 20 93 0 19 :=
  after_end 93 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a93u0)

theorem row20a93n1 : Block 20 93 1 :=
  after_row 93 19 (by decide) s20a93u0

theorem s20a94u0 : After 20 94 0 19 :=
  after_end 94 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a94u0)

theorem row20a94n1 : Block 20 94 1 :=
  after_row 94 19 (by decide) s20a94u0

theorem row20a93n2 : Block 20 93 2 :=
  @merge 20 93 1 1 row20a93n1 row20a94n1

theorem row20a92n3 : Block 20 92 3 :=
  @merge 20 92 1 2 row20a92n1 row20a93n2

theorem s20a95u0 : After 20 95 0 19 :=
  after_end 95 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a95u0)

theorem row20a95n1 : Block 20 95 1 :=
  after_row 95 19 (by decide) s20a95u0

theorem s20a96u0 : After 20 96 0 19 :=
  after_end 96 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a96u0)

theorem row20a96n1 : Block 20 96 1 :=
  after_row 96 19 (by decide) s20a96u0

theorem s20a97u0 : After 20 97 0 19 :=
  after_end 97 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a97u0)

theorem row20a97n1 : Block 20 97 1 :=
  after_row 97 19 (by decide) s20a97u0

theorem row20a96n2 : Block 20 96 2 :=
  @merge 20 96 1 1 row20a96n1 row20a97n1

theorem row20a95n3 : Block 20 95 3 :=
  @merge 20 95 1 2 row20a95n1 row20a96n2

theorem row20a92n6 : Block 20 92 6 :=
  @merge 20 92 3 3 row20a92n3 row20a95n3

theorem row20a87n11 : Block 20 87 11 :=
  @merge 20 87 5 6 row20a87n5 row20a92n6

theorem s20a98u0 : After 20 98 0 19 :=
  after_end 98 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a98u0)

theorem row20a98n1 : Block 20 98 1 :=
  after_row 98 19 (by decide) s20a98u0

theorem s20a99u0 : After 20 99 0 19 :=
  after_end 99 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a99u0)

theorem row20a99n1 : Block 20 99 1 :=
  after_row 99 19 (by decide) s20a99u0

theorem row20a98n2 : Block 20 98 2 :=
  @merge 20 98 1 1 row20a98n1 row20a99n1

theorem s20a100u0 : After 20 100 0 19 :=
  after_end 100 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a100u0)

theorem row20a100n1 : Block 20 100 1 :=
  after_row 100 19 (by decide) s20a100u0

theorem s20a101u0 : After 20 101 0 19 :=
  after_end 101 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a101u0)

theorem row20a101n1 : Block 20 101 1 :=
  after_row 101 19 (by decide) s20a101u0

theorem s20a102u0 : After 20 102 0 19 :=
  after_end 102 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a102u0)

theorem row20a102n1 : Block 20 102 1 :=
  after_row 102 19 (by decide) s20a102u0

theorem row20a101n2 : Block 20 101 2 :=
  @merge 20 101 1 1 row20a101n1 row20a102n1

theorem row20a100n3 : Block 20 100 3 :=
  @merge 20 100 1 2 row20a100n1 row20a101n2

theorem row20a98n5 : Block 20 98 5 :=
  @merge 20 98 2 3 row20a98n2 row20a100n3

theorem s20a103u0 : After 20 103 0 19 :=
  after_end 103 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a103u0)

theorem row20a103n1 : Block 20 103 1 :=
  after_row 103 19 (by decide) s20a103u0

theorem s20a104u0 : After 20 104 0 19 :=
  after_end 104 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a104u0)

theorem row20a104n1 : Block 20 104 1 :=
  after_row 104 19 (by decide) s20a104u0

theorem s20a105u0 : After 20 105 0 19 :=
  after_end 105 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a105u0)

theorem row20a105n1 : Block 20 105 1 :=
  after_row 105 19 (by decide) s20a105u0

theorem row20a104n2 : Block 20 104 2 :=
  @merge 20 104 1 1 row20a104n1 row20a105n1

theorem row20a103n3 : Block 20 103 3 :=
  @merge 20 103 1 2 row20a103n1 row20a104n2

theorem s20a106u0 : After 20 106 0 19 :=
  after_end 106 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a106u0)

theorem row20a106n1 : Block 20 106 1 :=
  after_row 106 19 (by decide) s20a106u0

theorem s20a107u0 : After 20 107 0 19 :=
  after_end 107 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a107u0)

theorem row20a107n1 : Block 20 107 1 :=
  after_row 107 19 (by decide) s20a107u0

theorem s20a108u0 : After 20 108 0 19 :=
  after_end 108 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a108u0)

theorem row20a108n1 : Block 20 108 1 :=
  after_row 108 19 (by decide) s20a108u0

theorem row20a107n2 : Block 20 107 2 :=
  @merge 20 107 1 1 row20a107n1 row20a108n1

theorem row20a106n3 : Block 20 106 3 :=
  @merge 20 106 1 2 row20a106n1 row20a107n2

theorem row20a103n6 : Block 20 103 6 :=
  @merge 20 103 3 3 row20a103n3 row20a106n3

theorem row20a98n11 : Block 20 98 11 :=
  @merge 20 98 5 6 row20a98n5 row20a103n6

theorem row20a87n22 : Block 20 87 22 :=
  @merge 20 87 11 11 row20a87n11 row20a98n11

theorem s20a109u0 : After 20 109 0 19 :=
  after_end 109 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a109u0)

theorem row20a109n1 : Block 20 109 1 :=
  after_row 109 19 (by decide) s20a109u0

theorem s20a110u0 : After 20 110 0 19 :=
  after_end 110 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a110u0)

theorem row20a110n1 : Block 20 110 1 :=
  after_row 110 19 (by decide) s20a110u0

theorem row20a109n2 : Block 20 109 2 :=
  @merge 20 109 1 1 row20a109n1 row20a110n1

theorem s20a111u0 : After 20 111 0 19 :=
  after_end 111 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a111u0)

theorem row20a111n1 : Block 20 111 1 :=
  after_row 111 19 (by decide) s20a111u0

theorem s20a112u0 : After 20 112 0 19 :=
  after_end 112 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a112u0)

theorem row20a112n1 : Block 20 112 1 :=
  after_row 112 19 (by decide) s20a112u0

theorem s20a113u0 : After 20 113 0 19 :=
  after_end 113 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a113u0)

theorem row20a113n1 : Block 20 113 1 :=
  after_row 113 19 (by decide) s20a113u0

theorem row20a112n2 : Block 20 112 2 :=
  @merge 20 112 1 1 row20a112n1 row20a113n1

theorem row20a111n3 : Block 20 111 3 :=
  @merge 20 111 1 2 row20a111n1 row20a112n2

theorem row20a109n5 : Block 20 109 5 :=
  @merge 20 109 2 3 row20a109n2 row20a111n3

theorem s20a114u0 : After 20 114 0 19 :=
  after_end 114 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a114u0)

theorem row20a114n1 : Block 20 114 1 :=
  after_row 114 19 (by decide) s20a114u0

theorem s20a115u0 : After 20 115 0 19 :=
  after_end 115 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a115u0)

theorem row20a115n1 : Block 20 115 1 :=
  after_row 115 19 (by decide) s20a115u0

theorem s20a116u0 : After 20 116 0 19 :=
  after_end 116 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a116u0)

theorem row20a116n1 : Block 20 116 1 :=
  after_row 116 19 (by decide) s20a116u0

theorem row20a115n2 : Block 20 115 2 :=
  @merge 20 115 1 1 row20a115n1 row20a116n1

theorem row20a114n3 : Block 20 114 3 :=
  @merge 20 114 1 2 row20a114n1 row20a115n2

theorem s20a117u0 : After 20 117 0 19 :=
  after_end 117 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a117u0)

theorem row20a117n1 : Block 20 117 1 :=
  after_row 117 19 (by decide) s20a117u0

theorem s20a118u0 : After 20 118 0 19 :=
  after_end 118 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a118u0)

theorem row20a118n1 : Block 20 118 1 :=
  after_row 118 19 (by decide) s20a118u0

theorem s20a119u0 : After 20 119 0 19 :=
  after_end 119 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a119u0)

theorem row20a119n1 : Block 20 119 1 :=
  after_row 119 19 (by decide) s20a119u0

theorem row20a118n2 : Block 20 118 2 :=
  @merge 20 118 1 1 row20a118n1 row20a119n1

theorem row20a117n3 : Block 20 117 3 :=
  @merge 20 117 1 2 row20a117n1 row20a118n2

theorem row20a114n6 : Block 20 114 6 :=
  @merge 20 114 3 3 row20a114n3 row20a117n3

theorem row20a109n11 : Block 20 109 11 :=
  @merge 20 109 5 6 row20a109n5 row20a114n6

theorem s20a120u0 : After 20 120 0 19 :=
  after_end 120 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a120u0)

theorem row20a120n1 : Block 20 120 1 :=
  after_row 120 19 (by decide) s20a120u0

theorem s20a121u0 : After 20 121 0 19 :=
  after_end 121 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a121u0)

theorem row20a121n1 : Block 20 121 1 :=
  after_row 121 19 (by decide) s20a121u0

theorem s20a122u0 : After 20 122 0 19 :=
  after_end 122 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a122u0)

theorem row20a122n1 : Block 20 122 1 :=
  after_row 122 19 (by decide) s20a122u0

theorem row20a121n2 : Block 20 121 2 :=
  @merge 20 121 1 1 row20a121n1 row20a122n1

theorem row20a120n3 : Block 20 120 3 :=
  @merge 20 120 1 2 row20a120n1 row20a121n2

theorem s20a123u0 : After 20 123 0 19 :=
  after_end 123 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a123u0)

theorem row20a123n1 : Block 20 123 1 :=
  after_row 123 19 (by decide) s20a123u0

theorem s20a124u0 : After 20 124 0 19 :=
  after_end 124 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a124u0)

theorem row20a124n1 : Block 20 124 1 :=
  after_row 124 19 (by decide) s20a124u0

theorem s20a125u0 : After 20 125 0 19 :=
  after_end 125 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a125u0)

theorem row20a125n1 : Block 20 125 1 :=
  after_row 125 19 (by decide) s20a125u0

theorem row20a124n2 : Block 20 124 2 :=
  @merge 20 124 1 1 row20a124n1 row20a125n1

theorem row20a123n3 : Block 20 123 3 :=
  @merge 20 123 1 2 row20a123n1 row20a124n2

theorem row20a120n6 : Block 20 120 6 :=
  @merge 20 120 3 3 row20a120n3 row20a123n3

theorem s20a126u0 : After 20 126 0 19 :=
  after_end 126 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a126u0)

theorem row20a126n1 : Block 20 126 1 :=
  after_row 126 19 (by decide) s20a126u0

theorem s20a127u0 : After 20 127 0 19 :=
  after_end 127 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a127u0)

theorem row20a127n1 : Block 20 127 1 :=
  after_row 127 19 (by decide) s20a127u0

theorem s20a128u0 : After 20 128 0 19 :=
  after_end 128 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a128u0)

theorem row20a128n1 : Block 20 128 1 :=
  after_row 128 19 (by decide) s20a128u0

theorem row20a127n2 : Block 20 127 2 :=
  @merge 20 127 1 1 row20a127n1 row20a128n1

theorem row20a126n3 : Block 20 126 3 :=
  @merge 20 126 1 2 row20a126n1 row20a127n2

theorem s20a129u0 : After 20 129 0 19 :=
  after_end 129 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a129u0)

theorem row20a129n1 : Block 20 129 1 :=
  after_row 129 19 (by decide) s20a129u0

theorem s20a130u0 : After 20 130 0 19 :=
  after_end 130 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a130u0)

theorem row20a130n1 : Block 20 130 1 :=
  after_row 130 19 (by decide) s20a130u0

theorem s20a131u0 : After 20 131 0 19 :=
  after_end 131 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a131u0)

theorem row20a131n1 : Block 20 131 1 :=
  after_row 131 19 (by decide) s20a131u0

theorem row20a130n2 : Block 20 130 2 :=
  @merge 20 130 1 1 row20a130n1 row20a131n1

theorem row20a129n3 : Block 20 129 3 :=
  @merge 20 129 1 2 row20a129n1 row20a130n2

theorem row20a126n6 : Block 20 126 6 :=
  @merge 20 126 3 3 row20a126n3 row20a129n3

theorem row20a120n12 : Block 20 120 12 :=
  @merge 20 120 6 6 row20a120n6 row20a126n6

theorem row20a109n23 : Block 20 109 23 :=
  @merge 20 109 11 12 row20a109n11 row20a120n12

theorem row20a87n45 : Block 20 87 45 :=
  @merge 20 87 22 23 row20a87n22 row20a109n23

theorem row20a42n90 : Block 20 42 90 :=
  @merge 20 42 45 45 row20a42n45 row20a87n45

theorem s20a132u0 : After 20 132 0 19 :=
  after_end 132 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a132u0)

theorem row20a132n1 : Block 20 132 1 :=
  after_row 132 19 (by decide) s20a132u0

theorem s20a133u0 : After 20 133 0 19 :=
  after_end 133 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a133u0)

theorem row20a133n1 : Block 20 133 1 :=
  after_row 133 19 (by decide) s20a133u0

theorem row20a132n2 : Block 20 132 2 :=
  @merge 20 132 1 1 row20a132n1 row20a133n1

theorem s20a134u0 : After 20 134 0 19 :=
  after_end 134 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a134u0)

theorem row20a134n1 : Block 20 134 1 :=
  after_row 134 19 (by decide) s20a134u0

theorem s20a135u0 : After 20 135 0 19 :=
  after_end 135 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a135u0)

theorem row20a135n1 : Block 20 135 1 :=
  after_row 135 19 (by decide) s20a135u0

theorem s20a136u0 : After 20 136 0 19 :=
  after_end 136 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a136u0)

theorem row20a136n1 : Block 20 136 1 :=
  after_row 136 19 (by decide) s20a136u0

theorem row20a135n2 : Block 20 135 2 :=
  @merge 20 135 1 1 row20a135n1 row20a136n1

theorem row20a134n3 : Block 20 134 3 :=
  @merge 20 134 1 2 row20a134n1 row20a135n2

theorem row20a132n5 : Block 20 132 5 :=
  @merge 20 132 2 3 row20a132n2 row20a134n3

theorem s20a137u0 : After 20 137 0 19 :=
  after_end 137 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a137u0)

theorem row20a137n1 : Block 20 137 1 :=
  after_row 137 19 (by decide) s20a137u0

theorem s20a138u0 : After 20 138 0 19 :=
  after_end 138 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a138u0)

theorem row20a138n1 : Block 20 138 1 :=
  after_row 138 19 (by decide) s20a138u0

theorem s20a139u0 : After 20 139 0 19 :=
  after_end 139 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a139u0)

theorem row20a139n1 : Block 20 139 1 :=
  after_row 139 19 (by decide) s20a139u0

theorem row20a138n2 : Block 20 138 2 :=
  @merge 20 138 1 1 row20a138n1 row20a139n1

theorem row20a137n3 : Block 20 137 3 :=
  @merge 20 137 1 2 row20a137n1 row20a138n2

theorem s20a140u0 : After 20 140 0 19 :=
  after_end 140 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a140u0)

theorem row20a140n1 : Block 20 140 1 :=
  after_row 140 19 (by decide) s20a140u0

theorem s20a141u0 : After 20 141 0 19 :=
  after_end 141 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a141u0)

theorem row20a141n1 : Block 20 141 1 :=
  after_row 141 19 (by decide) s20a141u0

theorem s20a142u0 : After 20 142 0 19 :=
  after_end 142 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a142u0)

theorem row20a142n1 : Block 20 142 1 :=
  after_row 142 19 (by decide) s20a142u0

theorem row20a141n2 : Block 20 141 2 :=
  @merge 20 141 1 1 row20a141n1 row20a142n1

theorem row20a140n3 : Block 20 140 3 :=
  @merge 20 140 1 2 row20a140n1 row20a141n2

theorem row20a137n6 : Block 20 137 6 :=
  @merge 20 137 3 3 row20a137n3 row20a140n3

theorem row20a132n11 : Block 20 132 11 :=
  @merge 20 132 5 6 row20a132n5 row20a137n6

theorem s20a143u0 : After 20 143 0 19 :=
  after_end 143 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a143u0)

theorem row20a143n1 : Block 20 143 1 :=
  after_row 143 19 (by decide) s20a143u0

theorem s20a144u0 : After 20 144 0 19 :=
  after_end 144 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a144u0)

theorem row20a144n1 : Block 20 144 1 :=
  after_row 144 19 (by decide) s20a144u0

theorem row20a143n2 : Block 20 143 2 :=
  @merge 20 143 1 1 row20a143n1 row20a144n1

theorem s20a145u0 : After 20 145 0 19 :=
  after_end 145 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a145u0)

theorem row20a145n1 : Block 20 145 1 :=
  after_row 145 19 (by decide) s20a145u0

theorem s20a146u0 : After 20 146 0 19 :=
  after_end 146 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a146u0)

theorem row20a146n1 : Block 20 146 1 :=
  after_row 146 19 (by decide) s20a146u0

theorem s20a147u0 : After 20 147 0 19 :=
  after_end 147 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a147u0)

theorem row20a147n1 : Block 20 147 1 :=
  after_row 147 19 (by decide) s20a147u0

theorem row20a146n2 : Block 20 146 2 :=
  @merge 20 146 1 1 row20a146n1 row20a147n1

theorem row20a145n3 : Block 20 145 3 :=
  @merge 20 145 1 2 row20a145n1 row20a146n2

theorem row20a143n5 : Block 20 143 5 :=
  @merge 20 143 2 3 row20a143n2 row20a145n3

theorem s20a148u0 : After 20 148 0 19 :=
  after_end 148 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a148u0)

theorem row20a148n1 : Block 20 148 1 :=
  after_row 148 19 (by decide) s20a148u0

theorem s20a149u0 : After 20 149 0 19 :=
  after_end 149 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a149u0)

theorem row20a149n1 : Block 20 149 1 :=
  after_row 149 19 (by decide) s20a149u0

theorem s20a150u0 : After 20 150 0 19 :=
  after_end 150 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a150u0)

theorem row20a150n1 : Block 20 150 1 :=
  after_row 150 19 (by decide) s20a150u0

theorem row20a149n2 : Block 20 149 2 :=
  @merge 20 149 1 1 row20a149n1 row20a150n1

theorem row20a148n3 : Block 20 148 3 :=
  @merge 20 148 1 2 row20a148n1 row20a149n2

theorem s20a151u0 : After 20 151 0 19 :=
  after_end 151 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a151u0)

theorem row20a151n1 : Block 20 151 1 :=
  after_row 151 19 (by decide) s20a151u0

theorem s20a152u0 : After 20 152 0 19 :=
  after_end 152 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a152u0)

theorem row20a152n1 : Block 20 152 1 :=
  after_row 152 19 (by decide) s20a152u0

theorem s20a153u0 : After 20 153 0 19 :=
  after_end 153 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a153u0)

theorem row20a153n1 : Block 20 153 1 :=
  after_row 153 19 (by decide) s20a153u0

theorem row20a152n2 : Block 20 152 2 :=
  @merge 20 152 1 1 row20a152n1 row20a153n1

theorem row20a151n3 : Block 20 151 3 :=
  @merge 20 151 1 2 row20a151n1 row20a152n2

theorem row20a148n6 : Block 20 148 6 :=
  @merge 20 148 3 3 row20a148n3 row20a151n3

theorem row20a143n11 : Block 20 143 11 :=
  @merge 20 143 5 6 row20a143n5 row20a148n6

theorem row20a132n22 : Block 20 132 22 :=
  @merge 20 132 11 11 row20a132n11 row20a143n11

theorem s20a154u0 : After 20 154 0 19 :=
  after_end 154 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a154u0)

theorem row20a154n1 : Block 20 154 1 :=
  after_row 154 19 (by decide) s20a154u0

theorem s20a155u0 : After 20 155 0 19 :=
  after_end 155 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a155u0)

theorem row20a155n1 : Block 20 155 1 :=
  after_row 155 19 (by decide) s20a155u0

theorem row20a154n2 : Block 20 154 2 :=
  @merge 20 154 1 1 row20a154n1 row20a155n1

theorem s20a156u0 : After 20 156 0 19 :=
  after_end 156 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a156u0)

theorem row20a156n1 : Block 20 156 1 :=
  after_row 156 19 (by decide) s20a156u0

theorem s20a157u0 : After 20 157 0 19 :=
  after_end 157 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a157u0)

theorem row20a157n1 : Block 20 157 1 :=
  after_row 157 19 (by decide) s20a157u0

theorem s20a158u0 : After 20 158 0 19 :=
  after_end 158 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a158u0)

theorem row20a158n1 : Block 20 158 1 :=
  after_row 158 19 (by decide) s20a158u0

theorem row20a157n2 : Block 20 157 2 :=
  @merge 20 157 1 1 row20a157n1 row20a158n1

theorem row20a156n3 : Block 20 156 3 :=
  @merge 20 156 1 2 row20a156n1 row20a157n2

theorem row20a154n5 : Block 20 154 5 :=
  @merge 20 154 2 3 row20a154n2 row20a156n3

theorem s20a159u0 : After 20 159 0 19 :=
  after_end 159 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a159u0)

theorem row20a159n1 : Block 20 159 1 :=
  after_row 159 19 (by decide) s20a159u0

theorem s20a160u0 : After 20 160 0 19 :=
  after_end 160 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a160u0)

theorem row20a160n1 : Block 20 160 1 :=
  after_row 160 19 (by decide) s20a160u0

theorem s20a161u0 : After 20 161 0 19 :=
  after_end 161 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a161u0)

theorem row20a161n1 : Block 20 161 1 :=
  after_row 161 19 (by decide) s20a161u0

theorem row20a160n2 : Block 20 160 2 :=
  @merge 20 160 1 1 row20a160n1 row20a161n1

theorem row20a159n3 : Block 20 159 3 :=
  @merge 20 159 1 2 row20a159n1 row20a160n2

theorem s20a162u0 : After 20 162 0 19 :=
  after_end 162 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a162u0)

theorem row20a162n1 : Block 20 162 1 :=
  after_row 162 19 (by decide) s20a162u0

theorem s20a163u0 : After 20 163 0 19 :=
  after_end 163 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a163u0)

theorem row20a163n1 : Block 20 163 1 :=
  after_row 163 19 (by decide) s20a163u0

theorem s20a164u0 : After 20 164 0 19 :=
  after_end 164 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a164u0)

theorem row20a164n1 : Block 20 164 1 :=
  after_row 164 19 (by decide) s20a164u0

theorem row20a163n2 : Block 20 163 2 :=
  @merge 20 163 1 1 row20a163n1 row20a164n1

theorem row20a162n3 : Block 20 162 3 :=
  @merge 20 162 1 2 row20a162n1 row20a163n2

theorem row20a159n6 : Block 20 159 6 :=
  @merge 20 159 3 3 row20a159n3 row20a162n3

theorem row20a154n11 : Block 20 154 11 :=
  @merge 20 154 5 6 row20a154n5 row20a159n6

theorem s20a165u0 : After 20 165 0 19 :=
  after_end 165 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a165u0)

theorem row20a165n1 : Block 20 165 1 :=
  after_row 165 19 (by decide) s20a165u0

theorem s20a166u0 : After 20 166 0 19 :=
  after_end 166 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a166u0)

theorem row20a166n1 : Block 20 166 1 :=
  after_row 166 19 (by decide) s20a166u0

theorem s20a167u0 : After 20 167 0 19 :=
  after_end 167 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a167u0)

theorem row20a167n1 : Block 20 167 1 :=
  after_row 167 19 (by decide) s20a167u0

theorem row20a166n2 : Block 20 166 2 :=
  @merge 20 166 1 1 row20a166n1 row20a167n1

theorem row20a165n3 : Block 20 165 3 :=
  @merge 20 165 1 2 row20a165n1 row20a166n2

theorem s20a168u0 : After 20 168 0 19 :=
  after_end 168 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a168u0)

theorem row20a168n1 : Block 20 168 1 :=
  after_row 168 19 (by decide) s20a168u0

theorem s20a169u0 : After 20 169 0 19 :=
  after_end 169 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a169u0)

theorem row20a169n1 : Block 20 169 1 :=
  after_row 169 19 (by decide) s20a169u0

theorem s20a170u0 : After 20 170 0 19 :=
  after_end 170 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a170u0)

theorem row20a170n1 : Block 20 170 1 :=
  after_row 170 19 (by decide) s20a170u0

theorem row20a169n2 : Block 20 169 2 :=
  @merge 20 169 1 1 row20a169n1 row20a170n1

theorem row20a168n3 : Block 20 168 3 :=
  @merge 20 168 1 2 row20a168n1 row20a169n2

theorem row20a165n6 : Block 20 165 6 :=
  @merge 20 165 3 3 row20a165n3 row20a168n3

theorem s20a171u0 : After 20 171 0 19 :=
  after_end 171 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a171u0)

theorem row20a171n1 : Block 20 171 1 :=
  after_row 171 19 (by decide) s20a171u0

theorem s20a172u0 : After 20 172 0 19 :=
  after_end 172 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a172u0)

theorem row20a172n1 : Block 20 172 1 :=
  after_row 172 19 (by decide) s20a172u0

theorem s20a173u0 : After 20 173 0 19 :=
  after_end 173 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a173u0)

theorem row20a173n1 : Block 20 173 1 :=
  after_row 173 19 (by decide) s20a173u0

theorem row20a172n2 : Block 20 172 2 :=
  @merge 20 172 1 1 row20a172n1 row20a173n1

theorem row20a171n3 : Block 20 171 3 :=
  @merge 20 171 1 2 row20a171n1 row20a172n2

theorem s20a174u0 : After 20 174 0 19 :=
  after_end 174 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a174u0)

theorem row20a174n1 : Block 20 174 1 :=
  after_row 174 19 (by decide) s20a174u0

theorem s20a175u0 : After 20 175 0 19 :=
  after_end 175 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a175u0)

theorem row20a175n1 : Block 20 175 1 :=
  after_row 175 19 (by decide) s20a175u0

theorem s20a176u0 : After 20 176 0 19 :=
  after_end 176 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a176u0)

theorem row20a176n1 : Block 20 176 1 :=
  after_row 176 19 (by decide) s20a176u0

theorem row20a175n2 : Block 20 175 2 :=
  @merge 20 175 1 1 row20a175n1 row20a176n1

theorem row20a174n3 : Block 20 174 3 :=
  @merge 20 174 1 2 row20a174n1 row20a175n2

theorem row20a171n6 : Block 20 171 6 :=
  @merge 20 171 3 3 row20a171n3 row20a174n3

theorem row20a165n12 : Block 20 165 12 :=
  @merge 20 165 6 6 row20a165n6 row20a171n6

theorem row20a154n23 : Block 20 154 23 :=
  @merge 20 154 11 12 row20a154n11 row20a165n12

theorem row20a132n45 : Block 20 132 45 :=
  @merge 20 132 22 23 row20a132n22 row20a154n23

theorem s20a177u0 : After 20 177 0 19 :=
  after_end 177 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a177u0)

theorem row20a177n1 : Block 20 177 1 :=
  after_row 177 19 (by decide) s20a177u0

theorem s20a178u0 : After 20 178 0 19 :=
  after_end 178 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a178u0)

theorem row20a178n1 : Block 20 178 1 :=
  after_row 178 19 (by decide) s20a178u0

theorem row20a177n2 : Block 20 177 2 :=
  @merge 20 177 1 1 row20a177n1 row20a178n1

theorem s20a179u0 : After 20 179 0 19 :=
  after_end 179 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a179u0)

theorem row20a179n1 : Block 20 179 1 :=
  after_row 179 19 (by decide) s20a179u0

theorem s20a180u0 : After 20 180 0 19 :=
  after_end 180 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a180u0)

theorem row20a180n1 : Block 20 180 1 :=
  after_row 180 19 (by decide) s20a180u0

theorem s20a181u0 : After 20 181 0 19 :=
  after_end 181 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a181u0)

theorem row20a181n1 : Block 20 181 1 :=
  after_row 181 19 (by decide) s20a181u0

theorem row20a180n2 : Block 20 180 2 :=
  @merge 20 180 1 1 row20a180n1 row20a181n1

theorem row20a179n3 : Block 20 179 3 :=
  @merge 20 179 1 2 row20a179n1 row20a180n2

theorem row20a177n5 : Block 20 177 5 :=
  @merge 20 177 2 3 row20a177n2 row20a179n3

theorem s20a182u0 : After 20 182 0 19 :=
  after_end 182 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a182u0)

theorem row20a182n1 : Block 20 182 1 :=
  after_row 182 19 (by decide) s20a182u0

theorem s20a183u0 : After 20 183 0 19 :=
  after_end 183 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a183u0)

theorem row20a183n1 : Block 20 183 1 :=
  after_row 183 19 (by decide) s20a183u0

theorem s20a184u0 : After 20 184 0 19 :=
  after_end 184 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a184u0)

theorem row20a184n1 : Block 20 184 1 :=
  after_row 184 19 (by decide) s20a184u0

theorem row20a183n2 : Block 20 183 2 :=
  @merge 20 183 1 1 row20a183n1 row20a184n1

theorem row20a182n3 : Block 20 182 3 :=
  @merge 20 182 1 2 row20a182n1 row20a183n2

theorem s20a185u0 : After 20 185 0 19 :=
  after_end 185 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a185u0)

theorem row20a185n1 : Block 20 185 1 :=
  after_row 185 19 (by decide) s20a185u0

theorem s20a186u0 : After 20 186 0 19 :=
  after_end 186 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a186u0)

theorem row20a186n1 : Block 20 186 1 :=
  after_row 186 19 (by decide) s20a186u0

theorem s20a187u0 : After 20 187 0 19 :=
  after_end 187 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a187u0)

theorem row20a187n1 : Block 20 187 1 :=
  after_row 187 19 (by decide) s20a187u0

theorem row20a186n2 : Block 20 186 2 :=
  @merge 20 186 1 1 row20a186n1 row20a187n1

theorem row20a185n3 : Block 20 185 3 :=
  @merge 20 185 1 2 row20a185n1 row20a186n2

theorem row20a182n6 : Block 20 182 6 :=
  @merge 20 182 3 3 row20a182n3 row20a185n3

theorem row20a177n11 : Block 20 177 11 :=
  @merge 20 177 5 6 row20a177n5 row20a182n6

theorem s20a188u0 : After 20 188 0 19 :=
  after_end 188 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a188u0)

theorem row20a188n1 : Block 20 188 1 :=
  after_row 188 19 (by decide) s20a188u0

theorem s20a189u0 : After 20 189 0 19 :=
  after_end 189 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a189u0)

theorem row20a189n1 : Block 20 189 1 :=
  after_row 189 19 (by decide) s20a189u0

theorem row20a188n2 : Block 20 188 2 :=
  @merge 20 188 1 1 row20a188n1 row20a189n1

theorem s20a190u0 : After 20 190 0 19 :=
  after_end 190 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a190u0)

theorem row20a190n1 : Block 20 190 1 :=
  after_row 190 19 (by decide) s20a190u0

theorem s20a191u0 : After 20 191 0 19 :=
  after_end 191 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a191u0)

theorem row20a191n1 : Block 20 191 1 :=
  after_row 191 19 (by decide) s20a191u0

theorem s20a192u0 : After 20 192 0 19 :=
  after_end 192 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a192u0)

theorem row20a192n1 : Block 20 192 1 :=
  after_row 192 19 (by decide) s20a192u0

theorem row20a191n2 : Block 20 191 2 :=
  @merge 20 191 1 1 row20a191n1 row20a192n1

theorem row20a190n3 : Block 20 190 3 :=
  @merge 20 190 1 2 row20a190n1 row20a191n2

theorem row20a188n5 : Block 20 188 5 :=
  @merge 20 188 2 3 row20a188n2 row20a190n3

theorem s20a193u0 : After 20 193 0 19 :=
  after_end 193 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a193u0)

theorem row20a193n1 : Block 20 193 1 :=
  after_row 193 19 (by decide) s20a193u0

theorem s20a194u0 : After 20 194 0 19 :=
  after_end 194 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a194u0)

theorem row20a194n1 : Block 20 194 1 :=
  after_row 194 19 (by decide) s20a194u0

theorem s20a195u0 : After 20 195 0 19 :=
  after_end 195 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a195u0)

theorem row20a195n1 : Block 20 195 1 :=
  after_row 195 19 (by decide) s20a195u0

theorem row20a194n2 : Block 20 194 2 :=
  @merge 20 194 1 1 row20a194n1 row20a195n1

theorem row20a193n3 : Block 20 193 3 :=
  @merge 20 193 1 2 row20a193n1 row20a194n2

theorem s20a196u0 : After 20 196 0 19 :=
  after_end 196 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a196u0)

theorem row20a196n1 : Block 20 196 1 :=
  after_row 196 19 (by decide) s20a196u0

theorem s20a197u0 : After 20 197 0 19 :=
  after_end 197 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a197u0)

theorem row20a197n1 : Block 20 197 1 :=
  after_row 197 19 (by decide) s20a197u0

theorem s20a198u0 : After 20 198 0 19 :=
  after_end 198 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a198u0)

theorem row20a198n1 : Block 20 198 1 :=
  after_row 198 19 (by decide) s20a198u0

theorem row20a197n2 : Block 20 197 2 :=
  @merge 20 197 1 1 row20a197n1 row20a198n1

theorem row20a196n3 : Block 20 196 3 :=
  @merge 20 196 1 2 row20a196n1 row20a197n2

theorem row20a193n6 : Block 20 193 6 :=
  @merge 20 193 3 3 row20a193n3 row20a196n3

theorem row20a188n11 : Block 20 188 11 :=
  @merge 20 188 5 6 row20a188n5 row20a193n6

theorem row20a177n22 : Block 20 177 22 :=
  @merge 20 177 11 11 row20a177n11 row20a188n11

theorem s20a199u0 : After 20 199 0 19 :=
  after_end 199 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a199u0)

theorem row20a199n1 : Block 20 199 1 :=
  after_row 199 19 (by decide) s20a199u0

theorem s20a200u0 : After 20 200 0 19 :=
  after_end 200 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a200u0)

theorem row20a200n1 : Block 20 200 1 :=
  after_row 200 19 (by decide) s20a200u0

theorem row20a199n2 : Block 20 199 2 :=
  @merge 20 199 1 1 row20a199n1 row20a200n1

theorem s20a201u0 : After 20 201 0 19 :=
  after_end 201 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a201u0)

theorem row20a201n1 : Block 20 201 1 :=
  after_row 201 19 (by decide) s20a201u0

theorem s20a202u0 : After 20 202 0 19 :=
  after_end 202 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a202u0)

theorem row20a202n1 : Block 20 202 1 :=
  after_row 202 19 (by decide) s20a202u0

theorem s20a203u0 : After 20 203 0 19 :=
  after_end 203 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a203u0)

theorem row20a203n1 : Block 20 203 1 :=
  after_row 203 19 (by decide) s20a203u0

theorem row20a202n2 : Block 20 202 2 :=
  @merge 20 202 1 1 row20a202n1 row20a203n1

theorem row20a201n3 : Block 20 201 3 :=
  @merge 20 201 1 2 row20a201n1 row20a202n2

theorem row20a199n5 : Block 20 199 5 :=
  @merge 20 199 2 3 row20a199n2 row20a201n3

theorem s20a204u0 : After 20 204 0 19 :=
  after_end 204 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a204u0)

theorem row20a204n1 : Block 20 204 1 :=
  after_row 204 19 (by decide) s20a204u0

theorem s20a205u0 : After 20 205 0 19 :=
  after_end 205 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a205u0)

theorem row20a205n1 : Block 20 205 1 :=
  after_row 205 19 (by decide) s20a205u0

theorem s20a206u0 : After 20 206 0 19 :=
  after_end 206 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a206u0)

theorem row20a206n1 : Block 20 206 1 :=
  after_row 206 19 (by decide) s20a206u0

theorem row20a205n2 : Block 20 205 2 :=
  @merge 20 205 1 1 row20a205n1 row20a206n1

theorem row20a204n3 : Block 20 204 3 :=
  @merge 20 204 1 2 row20a204n1 row20a205n2

theorem s20a207u0 : After 20 207 0 19 :=
  after_end 207 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a207u0)

theorem row20a207n1 : Block 20 207 1 :=
  after_row 207 19 (by decide) s20a207u0

theorem s20a208u0 : After 20 208 0 19 :=
  after_end 208 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a208u0)

theorem row20a208n1 : Block 20 208 1 :=
  after_row 208 19 (by decide) s20a208u0

theorem s20a209u0 : After 20 209 0 19 :=
  after_end 209 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a209u0)

theorem row20a209n1 : Block 20 209 1 :=
  after_row 209 19 (by decide) s20a209u0

theorem row20a208n2 : Block 20 208 2 :=
  @merge 20 208 1 1 row20a208n1 row20a209n1

theorem row20a207n3 : Block 20 207 3 :=
  @merge 20 207 1 2 row20a207n1 row20a208n2

theorem row20a204n6 : Block 20 204 6 :=
  @merge 20 204 3 3 row20a204n3 row20a207n3

theorem row20a199n11 : Block 20 199 11 :=
  @merge 20 199 5 6 row20a199n5 row20a204n6

theorem s20a210u0 : After 20 210 0 19 :=
  after_end 210 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a210u0)

theorem row20a210n1 : Block 20 210 1 :=
  after_row 210 19 (by decide) s20a210u0

theorem s20a211u0 : After 20 211 0 19 :=
  after_end 211 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a211u0)

theorem row20a211n1 : Block 20 211 1 :=
  after_row 211 19 (by decide) s20a211u0

theorem s20a212u0 : After 20 212 0 19 :=
  after_end 212 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a212u0)

theorem row20a212n1 : Block 20 212 1 :=
  after_row 212 19 (by decide) s20a212u0

theorem row20a211n2 : Block 20 211 2 :=
  @merge 20 211 1 1 row20a211n1 row20a212n1

theorem row20a210n3 : Block 20 210 3 :=
  @merge 20 210 1 2 row20a210n1 row20a211n2

theorem s20a213u0 : After 20 213 0 19 :=
  after_end 213 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a213u0)

theorem row20a213n1 : Block 20 213 1 :=
  after_row 213 19 (by decide) s20a213u0

theorem s20a214u0 : After 20 214 0 19 :=
  after_end 214 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a214u0)

theorem row20a214n1 : Block 20 214 1 :=
  after_row 214 19 (by decide) s20a214u0

theorem s20a215u0 : After 20 215 0 19 :=
  after_end 215 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a215u0)

theorem row20a215n1 : Block 20 215 1 :=
  after_row 215 19 (by decide) s20a215u0

theorem row20a214n2 : Block 20 214 2 :=
  @merge 20 214 1 1 row20a214n1 row20a215n1

theorem row20a213n3 : Block 20 213 3 :=
  @merge 20 213 1 2 row20a213n1 row20a214n2

theorem row20a210n6 : Block 20 210 6 :=
  @merge 20 210 3 3 row20a210n3 row20a213n3

theorem s20a216u0 : After 20 216 0 19 :=
  after_end 216 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a216u0)

theorem row20a216n1 : Block 20 216 1 :=
  after_row 216 19 (by decide) s20a216u0

theorem s20a217u0 : After 20 217 0 19 :=
  after_end 217 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a217u0)

theorem row20a217n1 : Block 20 217 1 :=
  after_row 217 19 (by decide) s20a217u0

theorem s20a218u0 : After 20 218 0 19 :=
  after_end 218 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a218u0)

theorem row20a218n1 : Block 20 218 1 :=
  after_row 218 19 (by decide) s20a218u0

theorem row20a217n2 : Block 20 217 2 :=
  @merge 20 217 1 1 row20a217n1 row20a218n1

theorem row20a216n3 : Block 20 216 3 :=
  @merge 20 216 1 2 row20a216n1 row20a217n2

theorem s20a219u0 : After 20 219 0 19 :=
  after_end 219 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a219u0)

theorem row20a219n1 : Block 20 219 1 :=
  after_row 219 19 (by decide) s20a219u0

theorem s20a220u0 : After 20 220 0 19 :=
  after_end 220 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a220u0)

theorem row20a220n1 : Block 20 220 1 :=
  after_row 220 19 (by decide) s20a220u0

theorem s20a221u0 : After 20 221 0 19 :=
  after_end 221 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a221u0)

theorem row20a221n1 : Block 20 221 1 :=
  after_row 221 19 (by decide) s20a221u0

theorem row20a220n2 : Block 20 220 2 :=
  @merge 20 220 1 1 row20a220n1 row20a221n1

theorem row20a219n3 : Block 20 219 3 :=
  @merge 20 219 1 2 row20a219n1 row20a220n2

theorem row20a216n6 : Block 20 216 6 :=
  @merge 20 216 3 3 row20a216n3 row20a219n3

theorem row20a210n12 : Block 20 210 12 :=
  @merge 20 210 6 6 row20a210n6 row20a216n6

theorem row20a199n23 : Block 20 199 23 :=
  @merge 20 199 11 12 row20a199n11 row20a210n12

theorem row20a177n45 : Block 20 177 45 :=
  @merge 20 177 22 23 row20a177n22 row20a199n23

theorem row20a132n90 : Block 20 132 90 :=
  @merge 20 132 45 45 row20a132n45 row20a177n45

theorem s20a222u0 : After 20 222 0 19 :=
  after_end 222 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a222u0)

theorem row20a222n1 : Block 20 222 1 :=
  after_row 222 19 (by decide) s20a222u0

theorem s20a223u0 : After 20 223 0 19 :=
  after_end 223 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a223u0)

theorem row20a223n1 : Block 20 223 1 :=
  after_row 223 19 (by decide) s20a223u0

theorem s20a224u0 : After 20 224 0 19 :=
  after_end 224 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a224u0)

theorem row20a224n1 : Block 20 224 1 :=
  after_row 224 19 (by decide) s20a224u0

theorem row20a223n2 : Block 20 223 2 :=
  @merge 20 223 1 1 row20a223n1 row20a224n1

theorem row20a222n3 : Block 20 222 3 :=
  @merge 20 222 1 2 row20a222n1 row20a223n2

theorem s20a225u0 : After 20 225 0 19 :=
  after_end 225 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a225u0)

theorem row20a225n1 : Block 20 225 1 :=
  after_row 225 19 (by decide) s20a225u0

theorem s20a226u0 : After 20 226 0 19 :=
  after_end 226 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a226u0)

theorem row20a226n1 : Block 20 226 1 :=
  after_row 226 19 (by decide) s20a226u0

theorem row20a225n2 : Block 20 225 2 :=
  @merge 20 225 1 1 row20a225n1 row20a226n1

theorem s20a227u0 : After 20 227 0 19 :=
  after_end 227 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a227u0)

theorem row20a227n1 : Block 20 227 1 :=
  after_row 227 19 (by decide) s20a227u0

theorem s20a228u0 : After 20 228 0 19 :=
  after_end 228 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a228u0)

theorem row20a228n1 : Block 20 228 1 :=
  after_row 228 19 (by decide) s20a228u0

theorem row20a227n2 : Block 20 227 2 :=
  @merge 20 227 1 1 row20a227n1 row20a228n1

theorem row20a225n4 : Block 20 225 4 :=
  @merge 20 225 2 2 row20a225n2 row20a227n2

theorem row20a222n7 : Block 20 222 7 :=
  @merge 20 222 3 4 row20a222n3 row20a225n4

theorem s20a229u0 : After 20 229 0 19 :=
  after_end 229 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a229u0)

theorem row20a229n1 : Block 20 229 1 :=
  after_row 229 19 (by decide) s20a229u0

theorem s20a230u0 : After 20 230 0 19 :=
  after_end 230 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a230u0)

theorem row20a230n1 : Block 20 230 1 :=
  after_row 230 19 (by decide) s20a230u0

theorem s20a231u0 : After 20 231 0 19 :=
  after_end 231 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a231u0)

theorem row20a231n1 : Block 20 231 1 :=
  after_row 231 19 (by decide) s20a231u0

theorem row20a230n2 : Block 20 230 2 :=
  @merge 20 230 1 1 row20a230n1 row20a231n1

theorem row20a229n3 : Block 20 229 3 :=
  @merge 20 229 1 2 row20a229n1 row20a230n2

theorem s20a232u0 : After 20 232 0 19 :=
  after_end 232 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a232u0)

theorem row20a232n1 : Block 20 232 1 :=
  after_row 232 19 (by decide) s20a232u0

theorem s20a233u0 : After 20 233 0 19 :=
  after_end 233 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a233u0)

theorem row20a233n1 : Block 20 233 1 :=
  after_row 233 19 (by decide) s20a233u0

theorem row20a232n2 : Block 20 232 2 :=
  @merge 20 232 1 1 row20a232n1 row20a233n1

theorem s20a234u0 : After 20 234 0 19 :=
  after_end 234 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a234u0)

theorem row20a234n1 : Block 20 234 1 :=
  after_row 234 19 (by decide) s20a234u0

theorem s20a235u0 : After 20 235 0 19 :=
  after_end 235 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a235u0)

theorem row20a235n1 : Block 20 235 1 :=
  after_row 235 19 (by decide) s20a235u0

theorem row20a234n2 : Block 20 234 2 :=
  @merge 20 234 1 1 row20a234n1 row20a235n1

theorem row20a232n4 : Block 20 232 4 :=
  @merge 20 232 2 2 row20a232n2 row20a234n2

theorem row20a229n7 : Block 20 229 7 :=
  @merge 20 229 3 4 row20a229n3 row20a232n4

theorem row20a222n14 : Block 20 222 14 :=
  @merge 20 222 7 7 row20a222n7 row20a229n7

theorem s20a236u0 : After 20 236 0 19 :=
  after_end 236 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a236u0)

theorem row20a236n1 : Block 20 236 1 :=
  after_row 236 19 (by decide) s20a236u0

theorem s20a237u0 : After 20 237 0 19 :=
  after_end 237 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a237u0)

theorem row20a237n1 : Block 20 237 1 :=
  after_row 237 19 (by decide) s20a237u0

theorem s20a238u0 : After 20 238 0 19 :=
  after_end 238 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a238u0)

theorem row20a238n1 : Block 20 238 1 :=
  after_row 238 19 (by decide) s20a238u0

theorem row20a237n2 : Block 20 237 2 :=
  @merge 20 237 1 1 row20a237n1 row20a238n1

theorem row20a236n3 : Block 20 236 3 :=
  @merge 20 236 1 2 row20a236n1 row20a237n2

theorem s20a239u0 : After 20 239 0 19 :=
  after_end 239 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a239u0)

theorem row20a239n1 : Block 20 239 1 :=
  after_row 239 19 (by decide) s20a239u0

theorem s20a240u0 : After 20 240 0 19 :=
  after_end 240 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a240u0)

theorem row20a240n1 : Block 20 240 1 :=
  after_row 240 19 (by decide) s20a240u0

theorem row20a239n2 : Block 20 239 2 :=
  @merge 20 239 1 1 row20a239n1 row20a240n1

theorem s20a241u0 : After 20 241 0 19 :=
  after_end 241 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a241u0)

theorem row20a241n1 : Block 20 241 1 :=
  after_row 241 19 (by decide) s20a241u0

theorem s20a242u0 : After 20 242 0 19 :=
  after_end 242 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a242u0)

theorem row20a242n1 : Block 20 242 1 :=
  after_row 242 19 (by decide) s20a242u0

theorem row20a241n2 : Block 20 241 2 :=
  @merge 20 241 1 1 row20a241n1 row20a242n1

theorem row20a239n4 : Block 20 239 4 :=
  @merge 20 239 2 2 row20a239n2 row20a241n2

theorem row20a236n7 : Block 20 236 7 :=
  @merge 20 236 3 4 row20a236n3 row20a239n4

theorem s20a243u0 : After 20 243 0 19 :=
  after_end 243 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a243u0)

theorem row20a243n1 : Block 20 243 1 :=
  after_row 243 19 (by decide) s20a243u0

theorem s20a244u0 : After 20 244 0 19 :=
  after_end 244 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a244u0)

theorem row20a244n1 : Block 20 244 1 :=
  after_row 244 19 (by decide) s20a244u0

theorem row20a243n2 : Block 20 243 2 :=
  @merge 20 243 1 1 row20a243n1 row20a244n1

theorem s20a245u0 : After 20 245 0 19 :=
  after_end 245 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a245u0)

theorem row20a245n1 : Block 20 245 1 :=
  after_row 245 19 (by decide) s20a245u0

theorem s20a246u0 : After 20 246 0 19 :=
  after_end 246 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a246u0)

theorem row20a246n1 : Block 20 246 1 :=
  after_row 246 19 (by decide) s20a246u0

theorem row20a245n2 : Block 20 245 2 :=
  @merge 20 245 1 1 row20a245n1 row20a246n1

theorem row20a243n4 : Block 20 243 4 :=
  @merge 20 243 2 2 row20a243n2 row20a245n2

theorem s20a247u0 : After 20 247 0 19 :=
  after_end 247 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a247u0)

theorem row20a247n1 : Block 20 247 1 :=
  after_row 247 19 (by decide) s20a247u0

theorem s20a248u0 : After 20 248 0 19 :=
  after_end 248 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a248u0)

theorem row20a248n1 : Block 20 248 1 :=
  after_row 248 19 (by decide) s20a248u0

theorem row20a247n2 : Block 20 247 2 :=
  @merge 20 247 1 1 row20a247n1 row20a248n1

theorem s20a249u0 : After 20 249 0 19 :=
  after_end 249 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a249u0)

theorem row20a249n1 : Block 20 249 1 :=
  after_row 249 19 (by decide) s20a249u0

theorem s20a250u0 : After 20 250 0 19 :=
  after_end 250 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a250u0)

theorem row20a250n1 : Block 20 250 1 :=
  after_row 250 19 (by decide) s20a250u0

theorem row20a249n2 : Block 20 249 2 :=
  @merge 20 249 1 1 row20a249n1 row20a250n1

theorem row20a247n4 : Block 20 247 4 :=
  @merge 20 247 2 2 row20a247n2 row20a249n2

theorem row20a243n8 : Block 20 243 8 :=
  @merge 20 243 4 4 row20a243n4 row20a247n4

theorem row20a236n15 : Block 20 236 15 :=
  @merge 20 236 7 8 row20a236n7 row20a243n8

theorem row20a222n29 : Block 20 222 29 :=
  @merge 20 222 14 15 row20a222n14 row20a236n15

theorem s20a251u0 : After 20 251 0 19 :=
  after_end 251 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a251u0)

theorem row20a251n1 : Block 20 251 1 :=
  after_row 251 19 (by decide) s20a251u0

theorem s20a252u0 : After 20 252 0 19 :=
  after_end 252 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a252u0)

theorem row20a252n1 : Block 20 252 1 :=
  after_row 252 19 (by decide) s20a252u0

theorem s20a253u0 : After 20 253 0 19 :=
  after_end 253 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a253u0)

theorem row20a253n1 : Block 20 253 1 :=
  after_row 253 19 (by decide) s20a253u0

theorem row20a252n2 : Block 20 252 2 :=
  @merge 20 252 1 1 row20a252n1 row20a253n1

theorem row20a251n3 : Block 20 251 3 :=
  @merge 20 251 1 2 row20a251n1 row20a252n2

theorem s20a254u0 : After 20 254 0 19 :=
  after_end 254 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a254u0)

theorem row20a254n1 : Block 20 254 1 :=
  after_row 254 19 (by decide) s20a254u0

theorem s20a255u0 : After 20 255 0 19 :=
  after_end 255 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a255u0)

theorem row20a255n1 : Block 20 255 1 :=
  after_row 255 19 (by decide) s20a255u0

theorem row20a254n2 : Block 20 254 2 :=
  @merge 20 254 1 1 row20a254n1 row20a255n1

theorem s20a256u0 : After 20 256 0 19 :=
  after_end 256 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a256u0)

theorem row20a256n1 : Block 20 256 1 :=
  after_row 256 19 (by decide) s20a256u0

theorem s20a257u0 : After 20 257 0 19 :=
  after_end 257 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a257u0)

theorem row20a257n1 : Block 20 257 1 :=
  after_row 257 19 (by decide) s20a257u0

theorem row20a256n2 : Block 20 256 2 :=
  @merge 20 256 1 1 row20a256n1 row20a257n1

theorem row20a254n4 : Block 20 254 4 :=
  @merge 20 254 2 2 row20a254n2 row20a256n2

theorem row20a251n7 : Block 20 251 7 :=
  @merge 20 251 3 4 row20a251n3 row20a254n4

theorem s20a258u0 : After 20 258 0 19 :=
  after_end 258 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a258u0)

theorem row20a258n1 : Block 20 258 1 :=
  after_row 258 19 (by decide) s20a258u0

theorem s20a259u0 : After 20 259 0 19 :=
  after_end 259 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a259u0)

theorem row20a259n1 : Block 20 259 1 :=
  after_row 259 19 (by decide) s20a259u0

theorem row20a258n2 : Block 20 258 2 :=
  @merge 20 258 1 1 row20a258n1 row20a259n1

theorem s20a260u0 : After 20 260 0 19 :=
  after_end 260 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a260u0)

theorem row20a260n1 : Block 20 260 1 :=
  after_row 260 19 (by decide) s20a260u0

theorem s20a261u0 : After 20 261 0 19 :=
  after_end 261 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a261u0)

theorem row20a261n1 : Block 20 261 1 :=
  after_row 261 19 (by decide) s20a261u0

theorem row20a260n2 : Block 20 260 2 :=
  @merge 20 260 1 1 row20a260n1 row20a261n1

theorem row20a258n4 : Block 20 258 4 :=
  @merge 20 258 2 2 row20a258n2 row20a260n2

theorem s20a262u0 : After 20 262 0 19 :=
  after_end 262 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a262u0)

theorem row20a262n1 : Block 20 262 1 :=
  after_row 262 19 (by decide) s20a262u0

theorem s20a263u0 : After 20 263 0 19 :=
  after_end 263 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a263u0)

theorem row20a263n1 : Block 20 263 1 :=
  after_row 263 19 (by decide) s20a263u0

theorem row20a262n2 : Block 20 262 2 :=
  @merge 20 262 1 1 row20a262n1 row20a263n1

theorem s20a264u0 : After 20 264 0 19 :=
  after_end 264 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a264u0)

theorem row20a264n1 : Block 20 264 1 :=
  after_row 264 19 (by decide) s20a264u0

theorem s20a265u0 : After 20 265 0 19 :=
  after_end 265 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a265u0)

theorem row20a265n1 : Block 20 265 1 :=
  after_row 265 19 (by decide) s20a265u0

theorem row20a264n2 : Block 20 264 2 :=
  @merge 20 264 1 1 row20a264n1 row20a265n1

theorem row20a262n4 : Block 20 262 4 :=
  @merge 20 262 2 2 row20a262n2 row20a264n2

theorem row20a258n8 : Block 20 258 8 :=
  @merge 20 258 4 4 row20a258n4 row20a262n4

theorem row20a251n15 : Block 20 251 15 :=
  @merge 20 251 7 8 row20a251n7 row20a258n8

theorem s20a266u0 : After 20 266 0 19 :=
  after_end 266 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a266u0)

theorem row20a266n1 : Block 20 266 1 :=
  after_row 266 19 (by decide) s20a266u0

theorem s20a267u0 : After 20 267 0 19 :=
  after_end 267 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a267u0)

theorem row20a267n1 : Block 20 267 1 :=
  after_row 267 19 (by decide) s20a267u0

theorem s20a268u0 : After 20 268 0 19 :=
  after_end 268 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a268u0)

theorem row20a268n1 : Block 20 268 1 :=
  after_row 268 19 (by decide) s20a268u0

theorem row20a267n2 : Block 20 267 2 :=
  @merge 20 267 1 1 row20a267n1 row20a268n1

theorem row20a266n3 : Block 20 266 3 :=
  @merge 20 266 1 2 row20a266n1 row20a267n2

theorem s20a269u0 : After 20 269 0 19 :=
  after_end 269 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a269u0)

theorem row20a269n1 : Block 20 269 1 :=
  after_row 269 19 (by decide) s20a269u0

theorem s20a270u0 : After 20 270 0 19 :=
  after_end 270 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a270u0)

theorem row20a270n1 : Block 20 270 1 :=
  after_row 270 19 (by decide) s20a270u0

theorem row20a269n2 : Block 20 269 2 :=
  @merge 20 269 1 1 row20a269n1 row20a270n1

theorem s20a271u0 : After 20 271 0 19 :=
  after_end 271 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a271u0)

theorem row20a271n1 : Block 20 271 1 :=
  after_row 271 19 (by decide) s20a271u0

theorem s20a272u0 : After 20 272 0 19 :=
  after_end 272 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a272u0)

theorem row20a272n1 : Block 20 272 1 :=
  after_row 272 19 (by decide) s20a272u0

theorem row20a271n2 : Block 20 271 2 :=
  @merge 20 271 1 1 row20a271n1 row20a272n1

theorem row20a269n4 : Block 20 269 4 :=
  @merge 20 269 2 2 row20a269n2 row20a271n2

theorem row20a266n7 : Block 20 266 7 :=
  @merge 20 266 3 4 row20a266n3 row20a269n4

theorem s20a273u0 : After 20 273 0 19 :=
  after_end 273 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a273u0)

theorem row20a273n1 : Block 20 273 1 :=
  after_row 273 19 (by decide) s20a273u0

theorem s20a274u0 : After 20 274 0 19 :=
  after_end 274 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a274u0)

theorem row20a274n1 : Block 20 274 1 :=
  after_row 274 19 (by decide) s20a274u0

theorem row20a273n2 : Block 20 273 2 :=
  @merge 20 273 1 1 row20a273n1 row20a274n1

theorem s20a275u0 : After 20 275 0 19 :=
  after_end 275 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a275u0)

theorem row20a275n1 : Block 20 275 1 :=
  after_row 275 19 (by decide) s20a275u0

theorem s20a276u0 : After 20 276 0 19 :=
  after_end 276 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a276u0)

theorem row20a276n1 : Block 20 276 1 :=
  after_row 276 19 (by decide) s20a276u0

theorem row20a275n2 : Block 20 275 2 :=
  @merge 20 275 1 1 row20a275n1 row20a276n1

theorem row20a273n4 : Block 20 273 4 :=
  @merge 20 273 2 2 row20a273n2 row20a275n2

theorem s20a277u0 : After 20 277 0 19 :=
  after_end 277 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a277u0)

theorem row20a277n1 : Block 20 277 1 :=
  after_row 277 19 (by decide) s20a277u0

theorem s20a278u0 : After 20 278 0 19 :=
  after_end 278 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a278u0)

theorem row20a278n1 : Block 20 278 1 :=
  after_row 278 19 (by decide) s20a278u0

theorem row20a277n2 : Block 20 277 2 :=
  @merge 20 277 1 1 row20a277n1 row20a278n1

theorem s20a279u0 : After 20 279 0 19 :=
  after_end 279 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a279u0)

theorem row20a279n1 : Block 20 279 1 :=
  after_row 279 19 (by decide) s20a279u0

theorem s20a280u0 : After 20 280 0 19 :=
  after_end 280 0 19 (by decide) (by decide) (Light.liftFew Light.cs20a280u0)

theorem row20a280n1 : Block 20 280 1 :=
  after_row 280 19 (by decide) s20a280u0

theorem row20a279n2 : Block 20 279 2 :=
  @merge 20 279 1 1 row20a279n1 row20a280n1

theorem row20a277n4 : Block 20 277 4 :=
  @merge 20 277 2 2 row20a277n2 row20a279n2

theorem row20a273n8 : Block 20 273 8 :=
  @merge 20 273 4 4 row20a273n4 row20a277n4

theorem row20a266n15 : Block 20 266 15 :=
  @merge 20 266 7 8 row20a266n7 row20a273n8

theorem row20a251n30 : Block 20 251 30 :=
  @merge 20 251 15 15 row20a251n15 row20a266n15

theorem row20a222n59 : Block 20 222 59 :=
  @merge 20 222 29 30 row20a222n29 row20a251n30

theorem row20a132n149 : Block 20 132 149 :=
  @merge 20 132 90 59 row20a132n90 row20a222n59

theorem row20a42n239 : Block 20 42 239 :=
  @merge 20 42 90 149 row20a42n90 row20a132n149

end PathPeriods.SearchBatch
