module

public import PathPeriods.LightProof
public import PathPeriods.DataM34A70N24
public import PathPeriods.DataM34A94N24
public import PathPeriods.DataM34A118N24
public import PathPeriods.DataM34A142N24
public import PathPeriods.DataM34A166N24
public import PathPeriods.DataM34A190N24
public import PathPeriods.DataM34A214N24
public import PathPeriods.DataM34A238N24
public import PathPeriods.DataM34A262N24
public import PathPeriods.DataM34A286N24
public import PathPeriods.DataM34A310N24
public import PathPeriods.DataM34A334N24
public import PathPeriods.DataM34A358N24
public import PathPeriods.DataM34A382N24
public import PathPeriods.DataM34A406N24
public import PathPeriods.DataM34A430N24
public import PathPeriods.DataM34A454N23

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s34a70u0 : After 34 70 0 33 :=
  after_end 70 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a70u0)

theorem row34a70n1 : Block 34 70 1 :=
  after_row 70 33 (by decide) s34a70u0

theorem s34a71u0 : After 34 71 0 33 :=
  after_end 71 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a71u0)

theorem row34a71n1 : Block 34 71 1 :=
  after_row 71 33 (by decide) s34a71u0

theorem s34a72u0 : After 34 72 0 33 :=
  after_end 72 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a72u0)

theorem row34a72n1 : Block 34 72 1 :=
  after_row 72 33 (by decide) s34a72u0

theorem row34a71n2 : Block 34 71 2 :=
  @merge 34 71 1 1 row34a71n1 row34a72n1

theorem row34a70n3 : Block 34 70 3 :=
  @merge 34 70 1 2 row34a70n1 row34a71n2

theorem s34a73u0 : After 34 73 0 33 :=
  after_end 73 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a73u0)

theorem row34a73n1 : Block 34 73 1 :=
  after_row 73 33 (by decide) s34a73u0

theorem s34a74u0 : After 34 74 0 33 :=
  after_end 74 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a74u0)

theorem row34a74n1 : Block 34 74 1 :=
  after_row 74 33 (by decide) s34a74u0

theorem s34a75u0 : After 34 75 0 33 :=
  after_end 75 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a75u0)

theorem row34a75n1 : Block 34 75 1 :=
  after_row 75 33 (by decide) s34a75u0

theorem row34a74n2 : Block 34 74 2 :=
  @merge 34 74 1 1 row34a74n1 row34a75n1

theorem row34a73n3 : Block 34 73 3 :=
  @merge 34 73 1 2 row34a73n1 row34a74n2

theorem row34a70n6 : Block 34 70 6 :=
  @merge 34 70 3 3 row34a70n3 row34a73n3

theorem s34a76u0 : After 34 76 0 33 :=
  after_end 76 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a76u0)

theorem row34a76n1 : Block 34 76 1 :=
  after_row 76 33 (by decide) s34a76u0

theorem s34a77u0 : After 34 77 0 33 :=
  after_end 77 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a77u0)

theorem row34a77n1 : Block 34 77 1 :=
  after_row 77 33 (by decide) s34a77u0

theorem s34a78u0 : After 34 78 0 33 :=
  after_end 78 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a78u0)

theorem row34a78n1 : Block 34 78 1 :=
  after_row 78 33 (by decide) s34a78u0

theorem row34a77n2 : Block 34 77 2 :=
  @merge 34 77 1 1 row34a77n1 row34a78n1

theorem row34a76n3 : Block 34 76 3 :=
  @merge 34 76 1 2 row34a76n1 row34a77n2

theorem s34a79u0 : After 34 79 0 33 :=
  after_end 79 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a79u0)

theorem row34a79n1 : Block 34 79 1 :=
  after_row 79 33 (by decide) s34a79u0

theorem s34a80u0 : After 34 80 0 33 :=
  after_end 80 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a80u0)

theorem row34a80n1 : Block 34 80 1 :=
  after_row 80 33 (by decide) s34a80u0

theorem s34a81u0 : After 34 81 0 33 :=
  after_end 81 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a81u0)

theorem row34a81n1 : Block 34 81 1 :=
  after_row 81 33 (by decide) s34a81u0

theorem row34a80n2 : Block 34 80 2 :=
  @merge 34 80 1 1 row34a80n1 row34a81n1

theorem row34a79n3 : Block 34 79 3 :=
  @merge 34 79 1 2 row34a79n1 row34a80n2

theorem row34a76n6 : Block 34 76 6 :=
  @merge 34 76 3 3 row34a76n3 row34a79n3

theorem row34a70n12 : Block 34 70 12 :=
  @merge 34 70 6 6 row34a70n6 row34a76n6

theorem s34a82u0 : After 34 82 0 33 :=
  after_end 82 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a82u0)

theorem row34a82n1 : Block 34 82 1 :=
  after_row 82 33 (by decide) s34a82u0

theorem s34a83u0 : After 34 83 0 33 :=
  after_end 83 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a83u0)

theorem row34a83n1 : Block 34 83 1 :=
  after_row 83 33 (by decide) s34a83u0

theorem s34a84u0 : After 34 84 0 33 :=
  after_end 84 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a84u0)

theorem row34a84n1 : Block 34 84 1 :=
  after_row 84 33 (by decide) s34a84u0

theorem row34a83n2 : Block 34 83 2 :=
  @merge 34 83 1 1 row34a83n1 row34a84n1

theorem row34a82n3 : Block 34 82 3 :=
  @merge 34 82 1 2 row34a82n1 row34a83n2

theorem s34a85u0 : After 34 85 0 33 :=
  after_end 85 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a85u0)

theorem row34a85n1 : Block 34 85 1 :=
  after_row 85 33 (by decide) s34a85u0

theorem s34a86u0 : After 34 86 0 33 :=
  after_end 86 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a86u0)

theorem row34a86n1 : Block 34 86 1 :=
  after_row 86 33 (by decide) s34a86u0

theorem s34a87u0 : After 34 87 0 33 :=
  after_end 87 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a87u0)

theorem row34a87n1 : Block 34 87 1 :=
  after_row 87 33 (by decide) s34a87u0

theorem row34a86n2 : Block 34 86 2 :=
  @merge 34 86 1 1 row34a86n1 row34a87n1

theorem row34a85n3 : Block 34 85 3 :=
  @merge 34 85 1 2 row34a85n1 row34a86n2

theorem row34a82n6 : Block 34 82 6 :=
  @merge 34 82 3 3 row34a82n3 row34a85n3

theorem s34a88u0 : After 34 88 0 33 :=
  after_end 88 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a88u0)

theorem row34a88n1 : Block 34 88 1 :=
  after_row 88 33 (by decide) s34a88u0

theorem s34a89u0 : After 34 89 0 33 :=
  after_end 89 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a89u0)

theorem row34a89n1 : Block 34 89 1 :=
  after_row 89 33 (by decide) s34a89u0

theorem s34a90u0 : After 34 90 0 33 :=
  after_end 90 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a90u0)

theorem row34a90n1 : Block 34 90 1 :=
  after_row 90 33 (by decide) s34a90u0

theorem row34a89n2 : Block 34 89 2 :=
  @merge 34 89 1 1 row34a89n1 row34a90n1

theorem row34a88n3 : Block 34 88 3 :=
  @merge 34 88 1 2 row34a88n1 row34a89n2

theorem s34a91u0 : After 34 91 0 33 :=
  after_end 91 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a91u0)

theorem row34a91n1 : Block 34 91 1 :=
  after_row 91 33 (by decide) s34a91u0

theorem s34a92u0 : After 34 92 0 33 :=
  after_end 92 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a92u0)

theorem row34a92n1 : Block 34 92 1 :=
  after_row 92 33 (by decide) s34a92u0

theorem s34a93u0 : After 34 93 0 33 :=
  after_end 93 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a93u0)

theorem row34a93n1 : Block 34 93 1 :=
  after_row 93 33 (by decide) s34a93u0

theorem row34a92n2 : Block 34 92 2 :=
  @merge 34 92 1 1 row34a92n1 row34a93n1

theorem row34a91n3 : Block 34 91 3 :=
  @merge 34 91 1 2 row34a91n1 row34a92n2

theorem row34a88n6 : Block 34 88 6 :=
  @merge 34 88 3 3 row34a88n3 row34a91n3

theorem row34a82n12 : Block 34 82 12 :=
  @merge 34 82 6 6 row34a82n6 row34a88n6

theorem row34a70n24 : Block 34 70 24 :=
  @merge 34 70 12 12 row34a70n12 row34a82n12

theorem s34a94u0 : After 34 94 0 33 :=
  after_end 94 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a94u0)

theorem row34a94n1 : Block 34 94 1 :=
  after_row 94 33 (by decide) s34a94u0

theorem s34a95u0 : After 34 95 0 33 :=
  after_end 95 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a95u0)

theorem row34a95n1 : Block 34 95 1 :=
  after_row 95 33 (by decide) s34a95u0

theorem s34a96u0 : After 34 96 0 33 :=
  after_end 96 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a96u0)

theorem row34a96n1 : Block 34 96 1 :=
  after_row 96 33 (by decide) s34a96u0

theorem row34a95n2 : Block 34 95 2 :=
  @merge 34 95 1 1 row34a95n1 row34a96n1

theorem row34a94n3 : Block 34 94 3 :=
  @merge 34 94 1 2 row34a94n1 row34a95n2

theorem s34a97u0 : After 34 97 0 33 :=
  after_end 97 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a97u0)

theorem row34a97n1 : Block 34 97 1 :=
  after_row 97 33 (by decide) s34a97u0

theorem s34a98u0 : After 34 98 0 33 :=
  after_end 98 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a98u0)

theorem row34a98n1 : Block 34 98 1 :=
  after_row 98 33 (by decide) s34a98u0

theorem s34a99u0 : After 34 99 0 33 :=
  after_end 99 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a99u0)

theorem row34a99n1 : Block 34 99 1 :=
  after_row 99 33 (by decide) s34a99u0

theorem row34a98n2 : Block 34 98 2 :=
  @merge 34 98 1 1 row34a98n1 row34a99n1

theorem row34a97n3 : Block 34 97 3 :=
  @merge 34 97 1 2 row34a97n1 row34a98n2

theorem row34a94n6 : Block 34 94 6 :=
  @merge 34 94 3 3 row34a94n3 row34a97n3

theorem s34a100u0 : After 34 100 0 33 :=
  after_end 100 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a100u0)

theorem row34a100n1 : Block 34 100 1 :=
  after_row 100 33 (by decide) s34a100u0

theorem s34a101u0 : After 34 101 0 33 :=
  after_end 101 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a101u0)

theorem row34a101n1 : Block 34 101 1 :=
  after_row 101 33 (by decide) s34a101u0

theorem s34a102u0 : After 34 102 0 33 :=
  after_end 102 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a102u0)

theorem row34a102n1 : Block 34 102 1 :=
  after_row 102 33 (by decide) s34a102u0

theorem row34a101n2 : Block 34 101 2 :=
  @merge 34 101 1 1 row34a101n1 row34a102n1

theorem row34a100n3 : Block 34 100 3 :=
  @merge 34 100 1 2 row34a100n1 row34a101n2

theorem s34a103u0 : After 34 103 0 33 :=
  after_end 103 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a103u0)

theorem row34a103n1 : Block 34 103 1 :=
  after_row 103 33 (by decide) s34a103u0

theorem s34a104u0 : After 34 104 0 33 :=
  after_end 104 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a104u0)

theorem row34a104n1 : Block 34 104 1 :=
  after_row 104 33 (by decide) s34a104u0

theorem s34a105u0 : After 34 105 0 33 :=
  after_end 105 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a105u0)

theorem row34a105n1 : Block 34 105 1 :=
  after_row 105 33 (by decide) s34a105u0

theorem row34a104n2 : Block 34 104 2 :=
  @merge 34 104 1 1 row34a104n1 row34a105n1

theorem row34a103n3 : Block 34 103 3 :=
  @merge 34 103 1 2 row34a103n1 row34a104n2

theorem row34a100n6 : Block 34 100 6 :=
  @merge 34 100 3 3 row34a100n3 row34a103n3

theorem row34a94n12 : Block 34 94 12 :=
  @merge 34 94 6 6 row34a94n6 row34a100n6

theorem s34a106u0 : After 34 106 0 33 :=
  after_end 106 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a106u0)

theorem row34a106n1 : Block 34 106 1 :=
  after_row 106 33 (by decide) s34a106u0

theorem s34a107u0 : After 34 107 0 33 :=
  after_end 107 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a107u0)

theorem row34a107n1 : Block 34 107 1 :=
  after_row 107 33 (by decide) s34a107u0

theorem s34a108u0 : After 34 108 0 33 :=
  after_end 108 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a108u0)

theorem row34a108n1 : Block 34 108 1 :=
  after_row 108 33 (by decide) s34a108u0

theorem row34a107n2 : Block 34 107 2 :=
  @merge 34 107 1 1 row34a107n1 row34a108n1

theorem row34a106n3 : Block 34 106 3 :=
  @merge 34 106 1 2 row34a106n1 row34a107n2

theorem s34a109u0 : After 34 109 0 33 :=
  after_end 109 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a109u0)

theorem row34a109n1 : Block 34 109 1 :=
  after_row 109 33 (by decide) s34a109u0

theorem s34a110u0 : After 34 110 0 33 :=
  after_end 110 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a110u0)

theorem row34a110n1 : Block 34 110 1 :=
  after_row 110 33 (by decide) s34a110u0

theorem s34a111u0 : After 34 111 0 33 :=
  after_end 111 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a111u0)

theorem row34a111n1 : Block 34 111 1 :=
  after_row 111 33 (by decide) s34a111u0

theorem row34a110n2 : Block 34 110 2 :=
  @merge 34 110 1 1 row34a110n1 row34a111n1

theorem row34a109n3 : Block 34 109 3 :=
  @merge 34 109 1 2 row34a109n1 row34a110n2

theorem row34a106n6 : Block 34 106 6 :=
  @merge 34 106 3 3 row34a106n3 row34a109n3

theorem s34a112u0 : After 34 112 0 33 :=
  after_end 112 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a112u0)

theorem row34a112n1 : Block 34 112 1 :=
  after_row 112 33 (by decide) s34a112u0

theorem s34a113u0 : After 34 113 0 33 :=
  after_end 113 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a113u0)

theorem row34a113n1 : Block 34 113 1 :=
  after_row 113 33 (by decide) s34a113u0

theorem s34a114u0 : After 34 114 0 33 :=
  after_end 114 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a114u0)

theorem row34a114n1 : Block 34 114 1 :=
  after_row 114 33 (by decide) s34a114u0

theorem row34a113n2 : Block 34 113 2 :=
  @merge 34 113 1 1 row34a113n1 row34a114n1

theorem row34a112n3 : Block 34 112 3 :=
  @merge 34 112 1 2 row34a112n1 row34a113n2

theorem s34a115u0 : After 34 115 0 33 :=
  after_end 115 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a115u0)

theorem row34a115n1 : Block 34 115 1 :=
  after_row 115 33 (by decide) s34a115u0

theorem s34a116u0 : After 34 116 0 33 :=
  after_end 116 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a116u0)

theorem row34a116n1 : Block 34 116 1 :=
  after_row 116 33 (by decide) s34a116u0

theorem s34a117u0 : After 34 117 0 33 :=
  after_end 117 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a117u0)

theorem row34a117n1 : Block 34 117 1 :=
  after_row 117 33 (by decide) s34a117u0

theorem row34a116n2 : Block 34 116 2 :=
  @merge 34 116 1 1 row34a116n1 row34a117n1

theorem row34a115n3 : Block 34 115 3 :=
  @merge 34 115 1 2 row34a115n1 row34a116n2

theorem row34a112n6 : Block 34 112 6 :=
  @merge 34 112 3 3 row34a112n3 row34a115n3

theorem row34a106n12 : Block 34 106 12 :=
  @merge 34 106 6 6 row34a106n6 row34a112n6

theorem row34a94n24 : Block 34 94 24 :=
  @merge 34 94 12 12 row34a94n12 row34a106n12

theorem s34a118u0 : After 34 118 0 33 :=
  after_end 118 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a118u0)

theorem row34a118n1 : Block 34 118 1 :=
  after_row 118 33 (by decide) s34a118u0

theorem s34a119u0 : After 34 119 0 33 :=
  after_end 119 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a119u0)

theorem row34a119n1 : Block 34 119 1 :=
  after_row 119 33 (by decide) s34a119u0

theorem s34a120u0 : After 34 120 0 33 :=
  after_end 120 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a120u0)

theorem row34a120n1 : Block 34 120 1 :=
  after_row 120 33 (by decide) s34a120u0

theorem row34a119n2 : Block 34 119 2 :=
  @merge 34 119 1 1 row34a119n1 row34a120n1

theorem row34a118n3 : Block 34 118 3 :=
  @merge 34 118 1 2 row34a118n1 row34a119n2

theorem s34a121u0 : After 34 121 0 33 :=
  after_end 121 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a121u0)

theorem row34a121n1 : Block 34 121 1 :=
  after_row 121 33 (by decide) s34a121u0

theorem s34a122u0 : After 34 122 0 33 :=
  after_end 122 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a122u0)

theorem row34a122n1 : Block 34 122 1 :=
  after_row 122 33 (by decide) s34a122u0

theorem s34a123u0 : After 34 123 0 33 :=
  after_end 123 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a123u0)

theorem row34a123n1 : Block 34 123 1 :=
  after_row 123 33 (by decide) s34a123u0

theorem row34a122n2 : Block 34 122 2 :=
  @merge 34 122 1 1 row34a122n1 row34a123n1

theorem row34a121n3 : Block 34 121 3 :=
  @merge 34 121 1 2 row34a121n1 row34a122n2

theorem row34a118n6 : Block 34 118 6 :=
  @merge 34 118 3 3 row34a118n3 row34a121n3

theorem s34a124u0 : After 34 124 0 33 :=
  after_end 124 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a124u0)

theorem row34a124n1 : Block 34 124 1 :=
  after_row 124 33 (by decide) s34a124u0

theorem s34a125u0 : After 34 125 0 33 :=
  after_end 125 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a125u0)

theorem row34a125n1 : Block 34 125 1 :=
  after_row 125 33 (by decide) s34a125u0

theorem s34a126u0 : After 34 126 0 33 :=
  after_end 126 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a126u0)

theorem row34a126n1 : Block 34 126 1 :=
  after_row 126 33 (by decide) s34a126u0

theorem row34a125n2 : Block 34 125 2 :=
  @merge 34 125 1 1 row34a125n1 row34a126n1

theorem row34a124n3 : Block 34 124 3 :=
  @merge 34 124 1 2 row34a124n1 row34a125n2

theorem s34a127u0 : After 34 127 0 33 :=
  after_end 127 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a127u0)

theorem row34a127n1 : Block 34 127 1 :=
  after_row 127 33 (by decide) s34a127u0

theorem s34a128u0 : After 34 128 0 33 :=
  after_end 128 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a128u0)

theorem row34a128n1 : Block 34 128 1 :=
  after_row 128 33 (by decide) s34a128u0

theorem s34a129u0 : After 34 129 0 33 :=
  after_end 129 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a129u0)

theorem row34a129n1 : Block 34 129 1 :=
  after_row 129 33 (by decide) s34a129u0

theorem row34a128n2 : Block 34 128 2 :=
  @merge 34 128 1 1 row34a128n1 row34a129n1

theorem row34a127n3 : Block 34 127 3 :=
  @merge 34 127 1 2 row34a127n1 row34a128n2

theorem row34a124n6 : Block 34 124 6 :=
  @merge 34 124 3 3 row34a124n3 row34a127n3

theorem row34a118n12 : Block 34 118 12 :=
  @merge 34 118 6 6 row34a118n6 row34a124n6

theorem s34a130u0 : After 34 130 0 33 :=
  after_end 130 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a130u0)

theorem row34a130n1 : Block 34 130 1 :=
  after_row 130 33 (by decide) s34a130u0

theorem s34a131u0 : After 34 131 0 33 :=
  after_end 131 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a131u0)

theorem row34a131n1 : Block 34 131 1 :=
  after_row 131 33 (by decide) s34a131u0

theorem s34a132u0 : After 34 132 0 33 :=
  after_end 132 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a132u0)

theorem row34a132n1 : Block 34 132 1 :=
  after_row 132 33 (by decide) s34a132u0

theorem row34a131n2 : Block 34 131 2 :=
  @merge 34 131 1 1 row34a131n1 row34a132n1

theorem row34a130n3 : Block 34 130 3 :=
  @merge 34 130 1 2 row34a130n1 row34a131n2

theorem s34a133u0 : After 34 133 0 33 :=
  after_end 133 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a133u0)

theorem row34a133n1 : Block 34 133 1 :=
  after_row 133 33 (by decide) s34a133u0

theorem s34a134u0 : After 34 134 0 33 :=
  after_end 134 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a134u0)

theorem row34a134n1 : Block 34 134 1 :=
  after_row 134 33 (by decide) s34a134u0

theorem s34a135u0 : After 34 135 0 33 :=
  after_end 135 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a135u0)

theorem row34a135n1 : Block 34 135 1 :=
  after_row 135 33 (by decide) s34a135u0

theorem row34a134n2 : Block 34 134 2 :=
  @merge 34 134 1 1 row34a134n1 row34a135n1

theorem row34a133n3 : Block 34 133 3 :=
  @merge 34 133 1 2 row34a133n1 row34a134n2

theorem row34a130n6 : Block 34 130 6 :=
  @merge 34 130 3 3 row34a130n3 row34a133n3

theorem s34a136u0 : After 34 136 0 33 :=
  after_end 136 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a136u0)

theorem row34a136n1 : Block 34 136 1 :=
  after_row 136 33 (by decide) s34a136u0

theorem s34a137u0 : After 34 137 0 33 :=
  after_end 137 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a137u0)

theorem row34a137n1 : Block 34 137 1 :=
  after_row 137 33 (by decide) s34a137u0

theorem s34a138u0 : After 34 138 0 33 :=
  after_end 138 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a138u0)

theorem row34a138n1 : Block 34 138 1 :=
  after_row 138 33 (by decide) s34a138u0

theorem row34a137n2 : Block 34 137 2 :=
  @merge 34 137 1 1 row34a137n1 row34a138n1

theorem row34a136n3 : Block 34 136 3 :=
  @merge 34 136 1 2 row34a136n1 row34a137n2

theorem s34a139u0 : After 34 139 0 33 :=
  after_end 139 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a139u0)

theorem row34a139n1 : Block 34 139 1 :=
  after_row 139 33 (by decide) s34a139u0

theorem s34a140u0 : After 34 140 0 33 :=
  after_end 140 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a140u0)

theorem row34a140n1 : Block 34 140 1 :=
  after_row 140 33 (by decide) s34a140u0

theorem s34a141u0 : After 34 141 0 33 :=
  after_end 141 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a141u0)

theorem row34a141n1 : Block 34 141 1 :=
  after_row 141 33 (by decide) s34a141u0

theorem row34a140n2 : Block 34 140 2 :=
  @merge 34 140 1 1 row34a140n1 row34a141n1

theorem row34a139n3 : Block 34 139 3 :=
  @merge 34 139 1 2 row34a139n1 row34a140n2

theorem row34a136n6 : Block 34 136 6 :=
  @merge 34 136 3 3 row34a136n3 row34a139n3

theorem row34a130n12 : Block 34 130 12 :=
  @merge 34 130 6 6 row34a130n6 row34a136n6

theorem row34a118n24 : Block 34 118 24 :=
  @merge 34 118 12 12 row34a118n12 row34a130n12

theorem s34a142u0 : After 34 142 0 33 :=
  after_end 142 0 33 (by decide) (by decide) (Light.liftFew Light.cs34a142u0)

theorem row34a142n1 : Block 34 142 1 :=
  after_row 142 33 (by decide) s34a142u0

theorem s34a143u12 : After 34 143 12 21 :=
  after_end 143 12 21 (by decide) (by decide) (Light.liftFew Light.cs34a143u12)

theorem s34a143u0 : After 34 143 0 33 :=
  after_step 143 0 21 11 (by decide) (by decide) (Light.liftEarly Light.cs34a143u0) s34a143u12

theorem row34a143n1 : Block 34 143 1 :=
  after_row 143 33 (by decide) s34a143u0

theorem s34a144u11 : After 34 144 11 22 :=
  after_end 144 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a144u11)

theorem s34a144u0 : After 34 144 0 33 :=
  after_step 144 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a144u0) s34a144u11

theorem row34a144n1 : Block 34 144 1 :=
  after_row 144 33 (by decide) s34a144u0

theorem row34a143n2 : Block 34 143 2 :=
  @merge 34 143 1 1 row34a143n1 row34a144n1

theorem row34a142n3 : Block 34 142 3 :=
  @merge 34 142 1 2 row34a142n1 row34a143n2

theorem s34a145u11 : After 34 145 11 22 :=
  after_end 145 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a145u11)

theorem s34a145u0 : After 34 145 0 33 :=
  after_step 145 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a145u0) s34a145u11

theorem row34a145n1 : Block 34 145 1 :=
  after_row 145 33 (by decide) s34a145u0

theorem s34a146u11 : After 34 146 11 22 :=
  after_end 146 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a146u11)

theorem s34a146u0 : After 34 146 0 33 :=
  after_step 146 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a146u0) s34a146u11

theorem row34a146n1 : Block 34 146 1 :=
  after_row 146 33 (by decide) s34a146u0

theorem s34a147u11 : After 34 147 11 22 :=
  after_end 147 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a147u11)

theorem s34a147u0 : After 34 147 0 33 :=
  after_step 147 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a147u0) s34a147u11

theorem row34a147n1 : Block 34 147 1 :=
  after_row 147 33 (by decide) s34a147u0

theorem row34a146n2 : Block 34 146 2 :=
  @merge 34 146 1 1 row34a146n1 row34a147n1

theorem row34a145n3 : Block 34 145 3 :=
  @merge 34 145 1 2 row34a145n1 row34a146n2

theorem row34a142n6 : Block 34 142 6 :=
  @merge 34 142 3 3 row34a142n3 row34a145n3

theorem s34a148u11 : After 34 148 11 22 :=
  after_end 148 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a148u11)

theorem s34a148u0 : After 34 148 0 33 :=
  after_step 148 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a148u0) s34a148u11

theorem row34a148n1 : Block 34 148 1 :=
  after_row 148 33 (by decide) s34a148u0

theorem s34a149u11 : After 34 149 11 22 :=
  after_end 149 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a149u11)

theorem s34a149u0 : After 34 149 0 33 :=
  after_step 149 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a149u0) s34a149u11

theorem row34a149n1 : Block 34 149 1 :=
  after_row 149 33 (by decide) s34a149u0

theorem s34a150u11 : After 34 150 11 22 :=
  after_end 150 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a150u11)

theorem s34a150u0 : After 34 150 0 33 :=
  after_step 150 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a150u0) s34a150u11

theorem row34a150n1 : Block 34 150 1 :=
  after_row 150 33 (by decide) s34a150u0

theorem row34a149n2 : Block 34 149 2 :=
  @merge 34 149 1 1 row34a149n1 row34a150n1

theorem row34a148n3 : Block 34 148 3 :=
  @merge 34 148 1 2 row34a148n1 row34a149n2

theorem s34a151u11 : After 34 151 11 22 :=
  after_end 151 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a151u11)

theorem s34a151u0 : After 34 151 0 33 :=
  after_step 151 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a151u0) s34a151u11

theorem row34a151n1 : Block 34 151 1 :=
  after_row 151 33 (by decide) s34a151u0

theorem s34a152u11 : After 34 152 11 22 :=
  after_end 152 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a152u11)

theorem s34a152u0 : After 34 152 0 33 :=
  after_step 152 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a152u0) s34a152u11

theorem row34a152n1 : Block 34 152 1 :=
  after_row 152 33 (by decide) s34a152u0

theorem s34a153u11 : After 34 153 11 22 :=
  after_end 153 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a153u11)

theorem s34a153u0 : After 34 153 0 33 :=
  after_step 153 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a153u0) s34a153u11

theorem row34a153n1 : Block 34 153 1 :=
  after_row 153 33 (by decide) s34a153u0

theorem row34a152n2 : Block 34 152 2 :=
  @merge 34 152 1 1 row34a152n1 row34a153n1

theorem row34a151n3 : Block 34 151 3 :=
  @merge 34 151 1 2 row34a151n1 row34a152n2

theorem row34a148n6 : Block 34 148 6 :=
  @merge 34 148 3 3 row34a148n3 row34a151n3

theorem row34a142n12 : Block 34 142 12 :=
  @merge 34 142 6 6 row34a142n6 row34a148n6

theorem s34a154u11 : After 34 154 11 22 :=
  after_end 154 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a154u11)

theorem s34a154u0 : After 34 154 0 33 :=
  after_step 154 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a154u0) s34a154u11

theorem row34a154n1 : Block 34 154 1 :=
  after_row 154 33 (by decide) s34a154u0

theorem s34a155u11 : After 34 155 11 22 :=
  after_end 155 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a155u11)

theorem s34a155u0 : After 34 155 0 33 :=
  after_step 155 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a155u0) s34a155u11

theorem row34a155n1 : Block 34 155 1 :=
  after_row 155 33 (by decide) s34a155u0

theorem s34a156u11 : After 34 156 11 22 :=
  after_end 156 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a156u11)

theorem s34a156u0 : After 34 156 0 33 :=
  after_step 156 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a156u0) s34a156u11

theorem row34a156n1 : Block 34 156 1 :=
  after_row 156 33 (by decide) s34a156u0

theorem row34a155n2 : Block 34 155 2 :=
  @merge 34 155 1 1 row34a155n1 row34a156n1

theorem row34a154n3 : Block 34 154 3 :=
  @merge 34 154 1 2 row34a154n1 row34a155n2

theorem s34a157u11 : After 34 157 11 22 :=
  after_end 157 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a157u11)

theorem s34a157u0 : After 34 157 0 33 :=
  after_step 157 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a157u0) s34a157u11

theorem row34a157n1 : Block 34 157 1 :=
  after_row 157 33 (by decide) s34a157u0

theorem s34a158u11 : After 34 158 11 22 :=
  after_end 158 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a158u11)

theorem s34a158u0 : After 34 158 0 33 :=
  after_step 158 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a158u0) s34a158u11

theorem row34a158n1 : Block 34 158 1 :=
  after_row 158 33 (by decide) s34a158u0

theorem s34a159u11 : After 34 159 11 22 :=
  after_end 159 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a159u11)

theorem s34a159u0 : After 34 159 0 33 :=
  after_step 159 0 22 10 (by decide) (by decide) (Light.liftEarly Light.cs34a159u0) s34a159u11

theorem row34a159n1 : Block 34 159 1 :=
  after_row 159 33 (by decide) s34a159u0

theorem row34a158n2 : Block 34 158 2 :=
  @merge 34 158 1 1 row34a158n1 row34a159n1

theorem row34a157n3 : Block 34 157 3 :=
  @merge 34 157 1 2 row34a157n1 row34a158n2

theorem row34a154n6 : Block 34 154 6 :=
  @merge 34 154 3 3 row34a154n3 row34a157n3

theorem s34a160u10 : After 34 160 10 23 :=
  after_end 160 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a160u10)

theorem s34a160u0 : After 34 160 0 33 :=
  after_step 160 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a160u0) s34a160u10

theorem row34a160n1 : Block 34 160 1 :=
  after_row 160 33 (by decide) s34a160u0

theorem s34a161u10 : After 34 161 10 23 :=
  after_end 161 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a161u10)

theorem s34a161u0 : After 34 161 0 33 :=
  after_step 161 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a161u0) s34a161u10

theorem row34a161n1 : Block 34 161 1 :=
  after_row 161 33 (by decide) s34a161u0

theorem s34a162u10 : After 34 162 10 23 :=
  after_end 162 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a162u10)

theorem s34a162u0 : After 34 162 0 33 :=
  after_step 162 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a162u0) s34a162u10

theorem row34a162n1 : Block 34 162 1 :=
  after_row 162 33 (by decide) s34a162u0

theorem row34a161n2 : Block 34 161 2 :=
  @merge 34 161 1 1 row34a161n1 row34a162n1

theorem row34a160n3 : Block 34 160 3 :=
  @merge 34 160 1 2 row34a160n1 row34a161n2

theorem s34a163u10 : After 34 163 10 23 :=
  after_end 163 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a163u10)

theorem s34a163u0 : After 34 163 0 33 :=
  after_step 163 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a163u0) s34a163u10

theorem row34a163n1 : Block 34 163 1 :=
  after_row 163 33 (by decide) s34a163u0

theorem s34a164u10 : After 34 164 10 23 :=
  after_end 164 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a164u10)

theorem s34a164u0 : After 34 164 0 33 :=
  after_step 164 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a164u0) s34a164u10

theorem row34a164n1 : Block 34 164 1 :=
  after_row 164 33 (by decide) s34a164u0

theorem s34a165u10 : After 34 165 10 23 :=
  after_end 165 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a165u10)

theorem s34a165u0 : After 34 165 0 33 :=
  after_step 165 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a165u0) s34a165u10

theorem row34a165n1 : Block 34 165 1 :=
  after_row 165 33 (by decide) s34a165u0

theorem row34a164n2 : Block 34 164 2 :=
  @merge 34 164 1 1 row34a164n1 row34a165n1

theorem row34a163n3 : Block 34 163 3 :=
  @merge 34 163 1 2 row34a163n1 row34a164n2

theorem row34a160n6 : Block 34 160 6 :=
  @merge 34 160 3 3 row34a160n3 row34a163n3

theorem row34a154n12 : Block 34 154 12 :=
  @merge 34 154 6 6 row34a154n6 row34a160n6

theorem row34a142n24 : Block 34 142 24 :=
  @merge 34 142 12 12 row34a142n12 row34a154n12

theorem s34a166u10 : After 34 166 10 23 :=
  after_end 166 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a166u10)

theorem s34a166u0 : After 34 166 0 33 :=
  after_step 166 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a166u0) s34a166u10

theorem row34a166n1 : Block 34 166 1 :=
  after_row 166 33 (by decide) s34a166u0

theorem s34a167u10 : After 34 167 10 23 :=
  after_end 167 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a167u10)

theorem s34a167u0 : After 34 167 0 33 :=
  after_step 167 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a167u0) s34a167u10

theorem row34a167n1 : Block 34 167 1 :=
  after_row 167 33 (by decide) s34a167u0

theorem s34a168u10 : After 34 168 10 23 :=
  after_end 168 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a168u10)

theorem s34a168u0 : After 34 168 0 33 :=
  after_step 168 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a168u0) s34a168u10

theorem row34a168n1 : Block 34 168 1 :=
  after_row 168 33 (by decide) s34a168u0

theorem row34a167n2 : Block 34 167 2 :=
  @merge 34 167 1 1 row34a167n1 row34a168n1

theorem row34a166n3 : Block 34 166 3 :=
  @merge 34 166 1 2 row34a166n1 row34a167n2

theorem s34a169u10 : After 34 169 10 23 :=
  after_end 169 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a169u10)

theorem s34a169u0 : After 34 169 0 33 :=
  after_step 169 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a169u0) s34a169u10

theorem row34a169n1 : Block 34 169 1 :=
  after_row 169 33 (by decide) s34a169u0

theorem s34a170u10 : After 34 170 10 23 :=
  after_end 170 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a170u10)

theorem s34a170u0 : After 34 170 0 33 :=
  after_step 170 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a170u0) s34a170u10

theorem row34a170n1 : Block 34 170 1 :=
  after_row 170 33 (by decide) s34a170u0

theorem s34a171u10 : After 34 171 10 23 :=
  after_end 171 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a171u10)

theorem s34a171u0 : After 34 171 0 33 :=
  after_step 171 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a171u0) s34a171u10

theorem row34a171n1 : Block 34 171 1 :=
  after_row 171 33 (by decide) s34a171u0

theorem row34a170n2 : Block 34 170 2 :=
  @merge 34 170 1 1 row34a170n1 row34a171n1

theorem row34a169n3 : Block 34 169 3 :=
  @merge 34 169 1 2 row34a169n1 row34a170n2

theorem row34a166n6 : Block 34 166 6 :=
  @merge 34 166 3 3 row34a166n3 row34a169n3

theorem s34a172u10 : After 34 172 10 23 :=
  after_end 172 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a172u10)

theorem s34a172u0 : After 34 172 0 33 :=
  after_step 172 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a172u0) s34a172u10

theorem row34a172n1 : Block 34 172 1 :=
  after_row 172 33 (by decide) s34a172u0

theorem s34a173u10 : After 34 173 10 23 :=
  after_end 173 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a173u10)

theorem s34a173u0 : After 34 173 0 33 :=
  after_step 173 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a173u0) s34a173u10

theorem row34a173n1 : Block 34 173 1 :=
  after_row 173 33 (by decide) s34a173u0

theorem s34a174u10 : After 34 174 10 23 :=
  after_end 174 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a174u10)

theorem s34a174u0 : After 34 174 0 33 :=
  after_step 174 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a174u0) s34a174u10

theorem row34a174n1 : Block 34 174 1 :=
  after_row 174 33 (by decide) s34a174u0

theorem row34a173n2 : Block 34 173 2 :=
  @merge 34 173 1 1 row34a173n1 row34a174n1

theorem row34a172n3 : Block 34 172 3 :=
  @merge 34 172 1 2 row34a172n1 row34a173n2

theorem s34a175u10 : After 34 175 10 23 :=
  after_end 175 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a175u10)

theorem s34a175u0 : After 34 175 0 33 :=
  after_step 175 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a175u0) s34a175u10

theorem row34a175n1 : Block 34 175 1 :=
  after_row 175 33 (by decide) s34a175u0

theorem s34a176u10 : After 34 176 10 23 :=
  after_end 176 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a176u10)

theorem s34a176u0 : After 34 176 0 33 :=
  after_step 176 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a176u0) s34a176u10

theorem row34a176n1 : Block 34 176 1 :=
  after_row 176 33 (by decide) s34a176u0

theorem s34a177u10 : After 34 177 10 23 :=
  after_end 177 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a177u10)

theorem s34a177u0 : After 34 177 0 33 :=
  after_step 177 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a177u0) s34a177u10

theorem row34a177n1 : Block 34 177 1 :=
  after_row 177 33 (by decide) s34a177u0

theorem row34a176n2 : Block 34 176 2 :=
  @merge 34 176 1 1 row34a176n1 row34a177n1

theorem row34a175n3 : Block 34 175 3 :=
  @merge 34 175 1 2 row34a175n1 row34a176n2

theorem row34a172n6 : Block 34 172 6 :=
  @merge 34 172 3 3 row34a172n3 row34a175n3

theorem row34a166n12 : Block 34 166 12 :=
  @merge 34 166 6 6 row34a166n6 row34a172n6

theorem s34a178u10 : After 34 178 10 23 :=
  after_end 178 10 23 (by decide) (by decide) (Light.liftFew Light.cs34a178u10)

theorem s34a178u0 : After 34 178 0 33 :=
  after_step 178 0 23 9 (by decide) (by decide) (Light.liftEarly Light.cs34a178u0) s34a178u10

theorem row34a178n1 : Block 34 178 1 :=
  after_row 178 33 (by decide) s34a178u0

theorem s34a179u9 : After 34 179 9 24 :=
  after_end 179 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a179u9)

theorem s34a179u0 : After 34 179 0 33 :=
  after_step 179 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a179u0) s34a179u9

theorem row34a179n1 : Block 34 179 1 :=
  after_row 179 33 (by decide) s34a179u0

theorem s34a180u9 : After 34 180 9 24 :=
  after_end 180 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a180u9)

theorem s34a180u0 : After 34 180 0 33 :=
  after_step 180 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a180u0) s34a180u9

theorem row34a180n1 : Block 34 180 1 :=
  after_row 180 33 (by decide) s34a180u0

theorem row34a179n2 : Block 34 179 2 :=
  @merge 34 179 1 1 row34a179n1 row34a180n1

theorem row34a178n3 : Block 34 178 3 :=
  @merge 34 178 1 2 row34a178n1 row34a179n2

theorem s34a181u9 : After 34 181 9 24 :=
  after_end 181 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a181u9)

theorem s34a181u0 : After 34 181 0 33 :=
  after_step 181 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a181u0) s34a181u9

theorem row34a181n1 : Block 34 181 1 :=
  after_row 181 33 (by decide) s34a181u0

theorem s34a182u9 : After 34 182 9 24 :=
  after_end 182 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a182u9)

theorem s34a182u0 : After 34 182 0 33 :=
  after_step 182 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a182u0) s34a182u9

theorem row34a182n1 : Block 34 182 1 :=
  after_row 182 33 (by decide) s34a182u0

theorem s34a183u9 : After 34 183 9 24 :=
  after_end 183 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a183u9)

theorem s34a183u0 : After 34 183 0 33 :=
  after_step 183 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a183u0) s34a183u9

theorem row34a183n1 : Block 34 183 1 :=
  after_row 183 33 (by decide) s34a183u0

theorem row34a182n2 : Block 34 182 2 :=
  @merge 34 182 1 1 row34a182n1 row34a183n1

theorem row34a181n3 : Block 34 181 3 :=
  @merge 34 181 1 2 row34a181n1 row34a182n2

theorem row34a178n6 : Block 34 178 6 :=
  @merge 34 178 3 3 row34a178n3 row34a181n3

theorem s34a184u9 : After 34 184 9 24 :=
  after_end 184 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a184u9)

theorem s34a184u0 : After 34 184 0 33 :=
  after_step 184 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a184u0) s34a184u9

theorem row34a184n1 : Block 34 184 1 :=
  after_row 184 33 (by decide) s34a184u0

theorem s34a185u9 : After 34 185 9 24 :=
  after_end 185 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a185u9)

theorem s34a185u0 : After 34 185 0 33 :=
  after_step 185 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a185u0) s34a185u9

theorem row34a185n1 : Block 34 185 1 :=
  after_row 185 33 (by decide) s34a185u0

theorem s34a186u9 : After 34 186 9 24 :=
  after_end 186 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a186u9)

theorem s34a186u0 : After 34 186 0 33 :=
  after_step 186 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a186u0) s34a186u9

theorem row34a186n1 : Block 34 186 1 :=
  after_row 186 33 (by decide) s34a186u0

theorem row34a185n2 : Block 34 185 2 :=
  @merge 34 185 1 1 row34a185n1 row34a186n1

theorem row34a184n3 : Block 34 184 3 :=
  @merge 34 184 1 2 row34a184n1 row34a185n2

theorem s34a187u9 : After 34 187 9 24 :=
  after_end 187 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a187u9)

theorem s34a187u0 : After 34 187 0 33 :=
  after_step 187 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a187u0) s34a187u9

theorem row34a187n1 : Block 34 187 1 :=
  after_row 187 33 (by decide) s34a187u0

theorem s34a188u9 : After 34 188 9 24 :=
  after_end 188 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a188u9)

theorem s34a188u0 : After 34 188 0 33 :=
  after_step 188 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a188u0) s34a188u9

theorem row34a188n1 : Block 34 188 1 :=
  after_row 188 33 (by decide) s34a188u0

theorem s34a189u9 : After 34 189 9 24 :=
  after_end 189 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a189u9)

theorem s34a189u0 : After 34 189 0 33 :=
  after_step 189 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a189u0) s34a189u9

theorem row34a189n1 : Block 34 189 1 :=
  after_row 189 33 (by decide) s34a189u0

theorem row34a188n2 : Block 34 188 2 :=
  @merge 34 188 1 1 row34a188n1 row34a189n1

theorem row34a187n3 : Block 34 187 3 :=
  @merge 34 187 1 2 row34a187n1 row34a188n2

theorem row34a184n6 : Block 34 184 6 :=
  @merge 34 184 3 3 row34a184n3 row34a187n3

theorem row34a178n12 : Block 34 178 12 :=
  @merge 34 178 6 6 row34a178n6 row34a184n6

theorem row34a166n24 : Block 34 166 24 :=
  @merge 34 166 12 12 row34a166n12 row34a178n12

theorem s34a190u9 : After 34 190 9 24 :=
  after_end 190 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a190u9)

theorem s34a190u0 : After 34 190 0 33 :=
  after_step 190 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a190u0) s34a190u9

theorem row34a190n1 : Block 34 190 1 :=
  after_row 190 33 (by decide) s34a190u0

theorem s34a191u9 : After 34 191 9 24 :=
  after_end 191 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a191u9)

theorem s34a191u0 : After 34 191 0 33 :=
  after_step 191 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a191u0) s34a191u9

theorem row34a191n1 : Block 34 191 1 :=
  after_row 191 33 (by decide) s34a191u0

theorem s34a192u9 : After 34 192 9 24 :=
  after_end 192 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a192u9)

theorem s34a192u0 : After 34 192 0 33 :=
  after_step 192 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a192u0) s34a192u9

theorem row34a192n1 : Block 34 192 1 :=
  after_row 192 33 (by decide) s34a192u0

theorem row34a191n2 : Block 34 191 2 :=
  @merge 34 191 1 1 row34a191n1 row34a192n1

theorem row34a190n3 : Block 34 190 3 :=
  @merge 34 190 1 2 row34a190n1 row34a191n2

theorem s34a193u9 : After 34 193 9 24 :=
  after_end 193 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a193u9)

theorem s34a193u0 : After 34 193 0 33 :=
  after_step 193 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a193u0) s34a193u9

theorem row34a193n1 : Block 34 193 1 :=
  after_row 193 33 (by decide) s34a193u0

theorem s34a194u9 : After 34 194 9 24 :=
  after_end 194 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a194u9)

theorem s34a194u0 : After 34 194 0 33 :=
  after_step 194 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a194u0) s34a194u9

theorem row34a194n1 : Block 34 194 1 :=
  after_row 194 33 (by decide) s34a194u0

theorem s34a195u9 : After 34 195 9 24 :=
  after_end 195 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a195u9)

theorem s34a195u0 : After 34 195 0 33 :=
  after_step 195 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a195u0) s34a195u9

theorem row34a195n1 : Block 34 195 1 :=
  after_row 195 33 (by decide) s34a195u0

theorem row34a194n2 : Block 34 194 2 :=
  @merge 34 194 1 1 row34a194n1 row34a195n1

theorem row34a193n3 : Block 34 193 3 :=
  @merge 34 193 1 2 row34a193n1 row34a194n2

theorem row34a190n6 : Block 34 190 6 :=
  @merge 34 190 3 3 row34a190n3 row34a193n3

theorem s34a196u9 : After 34 196 9 24 :=
  after_end 196 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a196u9)

theorem s34a196u0 : After 34 196 0 33 :=
  after_step 196 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a196u0) s34a196u9

theorem row34a196n1 : Block 34 196 1 :=
  after_row 196 33 (by decide) s34a196u0

theorem s34a197u9 : After 34 197 9 24 :=
  after_end 197 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a197u9)

theorem s34a197u0 : After 34 197 0 33 :=
  after_step 197 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a197u0) s34a197u9

theorem row34a197n1 : Block 34 197 1 :=
  after_row 197 33 (by decide) s34a197u0

theorem s34a198u9 : After 34 198 9 24 :=
  after_end 198 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a198u9)

theorem s34a198u0 : After 34 198 0 33 :=
  after_step 198 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a198u0) s34a198u9

theorem row34a198n1 : Block 34 198 1 :=
  after_row 198 33 (by decide) s34a198u0

theorem row34a197n2 : Block 34 197 2 :=
  @merge 34 197 1 1 row34a197n1 row34a198n1

theorem row34a196n3 : Block 34 196 3 :=
  @merge 34 196 1 2 row34a196n1 row34a197n2

theorem s34a199u9 : After 34 199 9 24 :=
  after_end 199 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a199u9)

theorem s34a199u0 : After 34 199 0 33 :=
  after_step 199 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a199u0) s34a199u9

theorem row34a199n1 : Block 34 199 1 :=
  after_row 199 33 (by decide) s34a199u0

theorem s34a200u9 : After 34 200 9 24 :=
  after_end 200 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a200u9)

theorem s34a200u0 : After 34 200 0 33 :=
  after_step 200 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a200u0) s34a200u9

theorem row34a200n1 : Block 34 200 1 :=
  after_row 200 33 (by decide) s34a200u0

theorem s34a201u9 : After 34 201 9 24 :=
  after_end 201 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a201u9)

theorem s34a201u0 : After 34 201 0 33 :=
  after_step 201 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a201u0) s34a201u9

theorem row34a201n1 : Block 34 201 1 :=
  after_row 201 33 (by decide) s34a201u0

theorem row34a200n2 : Block 34 200 2 :=
  @merge 34 200 1 1 row34a200n1 row34a201n1

theorem row34a199n3 : Block 34 199 3 :=
  @merge 34 199 1 2 row34a199n1 row34a200n2

theorem row34a196n6 : Block 34 196 6 :=
  @merge 34 196 3 3 row34a196n3 row34a199n3

theorem row34a190n12 : Block 34 190 12 :=
  @merge 34 190 6 6 row34a190n6 row34a196n6

theorem s34a202u9 : After 34 202 9 24 :=
  after_end 202 9 24 (by decide) (by decide) (Light.liftFew Light.cs34a202u9)

theorem s34a202u0 : After 34 202 0 33 :=
  after_step 202 0 24 8 (by decide) (by decide) (Light.liftEarly Light.cs34a202u0) s34a202u9

theorem row34a202n1 : Block 34 202 1 :=
  after_row 202 33 (by decide) s34a202u0

theorem s34a203u8 : After 34 203 8 25 :=
  after_end 203 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a203u8)

theorem s34a203u0 : After 34 203 0 33 :=
  after_step 203 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a203u0) s34a203u8

theorem row34a203n1 : Block 34 203 1 :=
  after_row 203 33 (by decide) s34a203u0

theorem s34a204u8 : After 34 204 8 25 :=
  after_end 204 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a204u8)

theorem s34a204u0 : After 34 204 0 33 :=
  after_step 204 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a204u0) s34a204u8

theorem row34a204n1 : Block 34 204 1 :=
  after_row 204 33 (by decide) s34a204u0

theorem row34a203n2 : Block 34 203 2 :=
  @merge 34 203 1 1 row34a203n1 row34a204n1

theorem row34a202n3 : Block 34 202 3 :=
  @merge 34 202 1 2 row34a202n1 row34a203n2

theorem s34a205u8 : After 34 205 8 25 :=
  after_end 205 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a205u8)

theorem s34a205u0 : After 34 205 0 33 :=
  after_step 205 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a205u0) s34a205u8

theorem row34a205n1 : Block 34 205 1 :=
  after_row 205 33 (by decide) s34a205u0

theorem s34a206u8 : After 34 206 8 25 :=
  after_end 206 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a206u8)

theorem s34a206u0 : After 34 206 0 33 :=
  after_step 206 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a206u0) s34a206u8

theorem row34a206n1 : Block 34 206 1 :=
  after_row 206 33 (by decide) s34a206u0

theorem s34a207u8 : After 34 207 8 25 :=
  after_end 207 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a207u8)

theorem s34a207u0 : After 34 207 0 33 :=
  after_step 207 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a207u0) s34a207u8

theorem row34a207n1 : Block 34 207 1 :=
  after_row 207 33 (by decide) s34a207u0

theorem row34a206n2 : Block 34 206 2 :=
  @merge 34 206 1 1 row34a206n1 row34a207n1

theorem row34a205n3 : Block 34 205 3 :=
  @merge 34 205 1 2 row34a205n1 row34a206n2

theorem row34a202n6 : Block 34 202 6 :=
  @merge 34 202 3 3 row34a202n3 row34a205n3

theorem s34a208u8 : After 34 208 8 25 :=
  after_end 208 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a208u8)

theorem s34a208u0 : After 34 208 0 33 :=
  after_step 208 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a208u0) s34a208u8

theorem row34a208n1 : Block 34 208 1 :=
  after_row 208 33 (by decide) s34a208u0

theorem s34a209u8 : After 34 209 8 25 :=
  after_end 209 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a209u8)

theorem s34a209u0 : After 34 209 0 33 :=
  after_step 209 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a209u0) s34a209u8

theorem row34a209n1 : Block 34 209 1 :=
  after_row 209 33 (by decide) s34a209u0

theorem s34a210u8 : After 34 210 8 25 :=
  after_end 210 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a210u8)

theorem s34a210u0 : After 34 210 0 33 :=
  after_step 210 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a210u0) s34a210u8

theorem row34a210n1 : Block 34 210 1 :=
  after_row 210 33 (by decide) s34a210u0

theorem row34a209n2 : Block 34 209 2 :=
  @merge 34 209 1 1 row34a209n1 row34a210n1

theorem row34a208n3 : Block 34 208 3 :=
  @merge 34 208 1 2 row34a208n1 row34a209n2

theorem s34a211u8 : After 34 211 8 25 :=
  after_end 211 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a211u8)

theorem s34a211u0 : After 34 211 0 33 :=
  after_step 211 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a211u0) s34a211u8

theorem row34a211n1 : Block 34 211 1 :=
  after_row 211 33 (by decide) s34a211u0

theorem s34a212u8 : After 34 212 8 25 :=
  after_end 212 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a212u8)

theorem s34a212u0 : After 34 212 0 33 :=
  after_step 212 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a212u0) s34a212u8

theorem row34a212n1 : Block 34 212 1 :=
  after_row 212 33 (by decide) s34a212u0

theorem s34a213u8 : After 34 213 8 25 :=
  after_end 213 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a213u8)

theorem s34a213u0 : After 34 213 0 33 :=
  after_step 213 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a213u0) s34a213u8

theorem row34a213n1 : Block 34 213 1 :=
  after_row 213 33 (by decide) s34a213u0

theorem row34a212n2 : Block 34 212 2 :=
  @merge 34 212 1 1 row34a212n1 row34a213n1

theorem row34a211n3 : Block 34 211 3 :=
  @merge 34 211 1 2 row34a211n1 row34a212n2

theorem row34a208n6 : Block 34 208 6 :=
  @merge 34 208 3 3 row34a208n3 row34a211n3

theorem row34a202n12 : Block 34 202 12 :=
  @merge 34 202 6 6 row34a202n6 row34a208n6

theorem row34a190n24 : Block 34 190 24 :=
  @merge 34 190 12 12 row34a190n12 row34a202n12

theorem s34a214u8 : After 34 214 8 25 :=
  after_end 214 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a214u8)

theorem s34a214u0 : After 34 214 0 33 :=
  after_step 214 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a214u0) s34a214u8

theorem row34a214n1 : Block 34 214 1 :=
  after_row 214 33 (by decide) s34a214u0

theorem s34a215u8 : After 34 215 8 25 :=
  after_end 215 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a215u8)

theorem s34a215u0 : After 34 215 0 33 :=
  after_step 215 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a215u0) s34a215u8

theorem row34a215n1 : Block 34 215 1 :=
  after_row 215 33 (by decide) s34a215u0

theorem s34a216u8 : After 34 216 8 25 :=
  after_end 216 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a216u8)

theorem s34a216u0 : After 34 216 0 33 :=
  after_step 216 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a216u0) s34a216u8

theorem row34a216n1 : Block 34 216 1 :=
  after_row 216 33 (by decide) s34a216u0

theorem row34a215n2 : Block 34 215 2 :=
  @merge 34 215 1 1 row34a215n1 row34a216n1

theorem row34a214n3 : Block 34 214 3 :=
  @merge 34 214 1 2 row34a214n1 row34a215n2

theorem s34a217u8 : After 34 217 8 25 :=
  after_end 217 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a217u8)

theorem s34a217u0 : After 34 217 0 33 :=
  after_step 217 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a217u0) s34a217u8

theorem row34a217n1 : Block 34 217 1 :=
  after_row 217 33 (by decide) s34a217u0

theorem s34a218u8 : After 34 218 8 25 :=
  after_end 218 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a218u8)

theorem s34a218u0 : After 34 218 0 33 :=
  after_step 218 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a218u0) s34a218u8

theorem row34a218n1 : Block 34 218 1 :=
  after_row 218 33 (by decide) s34a218u0

theorem s34a219u8 : After 34 219 8 25 :=
  after_end 219 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a219u8)

theorem s34a219u0 : After 34 219 0 33 :=
  after_step 219 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a219u0) s34a219u8

theorem row34a219n1 : Block 34 219 1 :=
  after_row 219 33 (by decide) s34a219u0

theorem row34a218n2 : Block 34 218 2 :=
  @merge 34 218 1 1 row34a218n1 row34a219n1

theorem row34a217n3 : Block 34 217 3 :=
  @merge 34 217 1 2 row34a217n1 row34a218n2

theorem row34a214n6 : Block 34 214 6 :=
  @merge 34 214 3 3 row34a214n3 row34a217n3

theorem s34a220u8 : After 34 220 8 25 :=
  after_end 220 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a220u8)

theorem s34a220u0 : After 34 220 0 33 :=
  after_step 220 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a220u0) s34a220u8

theorem row34a220n1 : Block 34 220 1 :=
  after_row 220 33 (by decide) s34a220u0

theorem s34a221u8 : After 34 221 8 25 :=
  after_end 221 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a221u8)

theorem s34a221u0 : After 34 221 0 33 :=
  after_step 221 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a221u0) s34a221u8

theorem row34a221n1 : Block 34 221 1 :=
  after_row 221 33 (by decide) s34a221u0

theorem s34a222u8 : After 34 222 8 25 :=
  after_end 222 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a222u8)

theorem s34a222u0 : After 34 222 0 33 :=
  after_step 222 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a222u0) s34a222u8

theorem row34a222n1 : Block 34 222 1 :=
  after_row 222 33 (by decide) s34a222u0

theorem row34a221n2 : Block 34 221 2 :=
  @merge 34 221 1 1 row34a221n1 row34a222n1

theorem row34a220n3 : Block 34 220 3 :=
  @merge 34 220 1 2 row34a220n1 row34a221n2

theorem s34a223u8 : After 34 223 8 25 :=
  after_end 223 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a223u8)

theorem s34a223u0 : After 34 223 0 33 :=
  after_step 223 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a223u0) s34a223u8

theorem row34a223n1 : Block 34 223 1 :=
  after_row 223 33 (by decide) s34a223u0

theorem s34a224u8 : After 34 224 8 25 :=
  after_end 224 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a224u8)

theorem s34a224u0 : After 34 224 0 33 :=
  after_step 224 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a224u0) s34a224u8

theorem row34a224n1 : Block 34 224 1 :=
  after_row 224 33 (by decide) s34a224u0

theorem s34a225u8 : After 34 225 8 25 :=
  after_end 225 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a225u8)

theorem s34a225u0 : After 34 225 0 33 :=
  after_step 225 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a225u0) s34a225u8

theorem row34a225n1 : Block 34 225 1 :=
  after_row 225 33 (by decide) s34a225u0

theorem row34a224n2 : Block 34 224 2 :=
  @merge 34 224 1 1 row34a224n1 row34a225n1

theorem row34a223n3 : Block 34 223 3 :=
  @merge 34 223 1 2 row34a223n1 row34a224n2

theorem row34a220n6 : Block 34 220 6 :=
  @merge 34 220 3 3 row34a220n3 row34a223n3

theorem row34a214n12 : Block 34 214 12 :=
  @merge 34 214 6 6 row34a214n6 row34a220n6

theorem s34a226u8 : After 34 226 8 25 :=
  after_end 226 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a226u8)

theorem s34a226u0 : After 34 226 0 33 :=
  after_step 226 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a226u0) s34a226u8

theorem row34a226n1 : Block 34 226 1 :=
  after_row 226 33 (by decide) s34a226u0

theorem s34a227u8 : After 34 227 8 25 :=
  after_end 227 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a227u8)

theorem s34a227u0 : After 34 227 0 33 :=
  after_step 227 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a227u0) s34a227u8

theorem row34a227n1 : Block 34 227 1 :=
  after_row 227 33 (by decide) s34a227u0

theorem s34a228u8 : After 34 228 8 25 :=
  after_end 228 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a228u8)

theorem s34a228u0 : After 34 228 0 33 :=
  after_step 228 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a228u0) s34a228u8

theorem row34a228n1 : Block 34 228 1 :=
  after_row 228 33 (by decide) s34a228u0

theorem row34a227n2 : Block 34 227 2 :=
  @merge 34 227 1 1 row34a227n1 row34a228n1

theorem row34a226n3 : Block 34 226 3 :=
  @merge 34 226 1 2 row34a226n1 row34a227n2

theorem s34a229u8 : After 34 229 8 25 :=
  after_end 229 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a229u8)

theorem s34a229u0 : After 34 229 0 33 :=
  after_step 229 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a229u0) s34a229u8

theorem row34a229n1 : Block 34 229 1 :=
  after_row 229 33 (by decide) s34a229u0

theorem s34a230u8 : After 34 230 8 25 :=
  after_end 230 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a230u8)

theorem s34a230u0 : After 34 230 0 33 :=
  after_step 230 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a230u0) s34a230u8

theorem row34a230n1 : Block 34 230 1 :=
  after_row 230 33 (by decide) s34a230u0

theorem s34a231u8 : After 34 231 8 25 :=
  after_end 231 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a231u8)

theorem s34a231u0 : After 34 231 0 33 :=
  after_step 231 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a231u0) s34a231u8

theorem row34a231n1 : Block 34 231 1 :=
  after_row 231 33 (by decide) s34a231u0

theorem row34a230n2 : Block 34 230 2 :=
  @merge 34 230 1 1 row34a230n1 row34a231n1

theorem row34a229n3 : Block 34 229 3 :=
  @merge 34 229 1 2 row34a229n1 row34a230n2

theorem row34a226n6 : Block 34 226 6 :=
  @merge 34 226 3 3 row34a226n3 row34a229n3

theorem s34a232u8 : After 34 232 8 25 :=
  after_end 232 8 25 (by decide) (by decide) (Light.liftFew Light.cs34a232u8)

theorem s34a232u0 : After 34 232 0 33 :=
  after_step 232 0 25 7 (by decide) (by decide) (Light.liftEarly Light.cs34a232u0) s34a232u8

theorem row34a232n1 : Block 34 232 1 :=
  after_row 232 33 (by decide) s34a232u0

theorem s34a233u7 : After 34 233 7 26 :=
  after_end 233 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a233u7)

theorem s34a233u0 : After 34 233 0 33 :=
  after_step 233 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a233u0) s34a233u7

theorem row34a233n1 : Block 34 233 1 :=
  after_row 233 33 (by decide) s34a233u0

theorem s34a234u7 : After 34 234 7 26 :=
  after_end 234 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a234u7)

theorem s34a234u0 : After 34 234 0 33 :=
  after_step 234 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a234u0) s34a234u7

theorem row34a234n1 : Block 34 234 1 :=
  after_row 234 33 (by decide) s34a234u0

theorem row34a233n2 : Block 34 233 2 :=
  @merge 34 233 1 1 row34a233n1 row34a234n1

theorem row34a232n3 : Block 34 232 3 :=
  @merge 34 232 1 2 row34a232n1 row34a233n2

theorem s34a235u7 : After 34 235 7 26 :=
  after_end 235 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a235u7)

theorem s34a235u0 : After 34 235 0 33 :=
  after_step 235 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a235u0) s34a235u7

theorem row34a235n1 : Block 34 235 1 :=
  after_row 235 33 (by decide) s34a235u0

theorem s34a236u7 : After 34 236 7 26 :=
  after_end 236 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a236u7)

theorem s34a236u0 : After 34 236 0 33 :=
  after_step 236 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a236u0) s34a236u7

theorem row34a236n1 : Block 34 236 1 :=
  after_row 236 33 (by decide) s34a236u0

theorem s34a237u7 : After 34 237 7 26 :=
  after_end 237 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a237u7)

theorem s34a237u0 : After 34 237 0 33 :=
  after_step 237 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a237u0) s34a237u7

theorem row34a237n1 : Block 34 237 1 :=
  after_row 237 33 (by decide) s34a237u0

theorem row34a236n2 : Block 34 236 2 :=
  @merge 34 236 1 1 row34a236n1 row34a237n1

theorem row34a235n3 : Block 34 235 3 :=
  @merge 34 235 1 2 row34a235n1 row34a236n2

theorem row34a232n6 : Block 34 232 6 :=
  @merge 34 232 3 3 row34a232n3 row34a235n3

theorem row34a226n12 : Block 34 226 12 :=
  @merge 34 226 6 6 row34a226n6 row34a232n6

theorem row34a214n24 : Block 34 214 24 :=
  @merge 34 214 12 12 row34a214n12 row34a226n12

theorem s34a238u7 : After 34 238 7 26 :=
  after_end 238 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a238u7)

theorem s34a238u0 : After 34 238 0 33 :=
  after_step 238 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a238u0) s34a238u7

theorem row34a238n1 : Block 34 238 1 :=
  after_row 238 33 (by decide) s34a238u0

theorem s34a239u7 : After 34 239 7 26 :=
  after_end 239 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a239u7)

theorem s34a239u0 : After 34 239 0 33 :=
  after_step 239 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a239u0) s34a239u7

theorem row34a239n1 : Block 34 239 1 :=
  after_row 239 33 (by decide) s34a239u0

theorem s34a240u7 : After 34 240 7 26 :=
  after_end 240 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a240u7)

theorem s34a240u0 : After 34 240 0 33 :=
  after_step 240 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a240u0) s34a240u7

theorem row34a240n1 : Block 34 240 1 :=
  after_row 240 33 (by decide) s34a240u0

theorem row34a239n2 : Block 34 239 2 :=
  @merge 34 239 1 1 row34a239n1 row34a240n1

theorem row34a238n3 : Block 34 238 3 :=
  @merge 34 238 1 2 row34a238n1 row34a239n2

theorem s34a241u7 : After 34 241 7 26 :=
  after_end 241 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a241u7)

theorem s34a241u0 : After 34 241 0 33 :=
  after_step 241 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a241u0) s34a241u7

theorem row34a241n1 : Block 34 241 1 :=
  after_row 241 33 (by decide) s34a241u0

theorem s34a242u7 : After 34 242 7 26 :=
  after_end 242 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a242u7)

theorem s34a242u0 : After 34 242 0 33 :=
  after_step 242 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a242u0) s34a242u7

theorem row34a242n1 : Block 34 242 1 :=
  after_row 242 33 (by decide) s34a242u0

theorem s34a243u7 : After 34 243 7 26 :=
  after_end 243 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a243u7)

theorem s34a243u0 : After 34 243 0 33 :=
  after_step 243 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a243u0) s34a243u7

theorem row34a243n1 : Block 34 243 1 :=
  after_row 243 33 (by decide) s34a243u0

theorem row34a242n2 : Block 34 242 2 :=
  @merge 34 242 1 1 row34a242n1 row34a243n1

theorem row34a241n3 : Block 34 241 3 :=
  @merge 34 241 1 2 row34a241n1 row34a242n2

theorem row34a238n6 : Block 34 238 6 :=
  @merge 34 238 3 3 row34a238n3 row34a241n3

theorem s34a244u7 : After 34 244 7 26 :=
  after_end 244 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a244u7)

theorem s34a244u0 : After 34 244 0 33 :=
  after_step 244 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a244u0) s34a244u7

theorem row34a244n1 : Block 34 244 1 :=
  after_row 244 33 (by decide) s34a244u0

theorem s34a245u7 : After 34 245 7 26 :=
  after_end 245 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a245u7)

theorem s34a245u0 : After 34 245 0 33 :=
  after_step 245 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a245u0) s34a245u7

theorem row34a245n1 : Block 34 245 1 :=
  after_row 245 33 (by decide) s34a245u0

theorem s34a246u7 : After 34 246 7 26 :=
  after_end 246 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a246u7)

theorem s34a246u0 : After 34 246 0 33 :=
  after_step 246 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a246u0) s34a246u7

theorem row34a246n1 : Block 34 246 1 :=
  after_row 246 33 (by decide) s34a246u0

theorem row34a245n2 : Block 34 245 2 :=
  @merge 34 245 1 1 row34a245n1 row34a246n1

theorem row34a244n3 : Block 34 244 3 :=
  @merge 34 244 1 2 row34a244n1 row34a245n2

theorem s34a247u7 : After 34 247 7 26 :=
  after_end 247 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a247u7)

theorem s34a247u0 : After 34 247 0 33 :=
  after_step 247 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a247u0) s34a247u7

theorem row34a247n1 : Block 34 247 1 :=
  after_row 247 33 (by decide) s34a247u0

theorem s34a248u7 : After 34 248 7 26 :=
  after_end 248 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a248u7)

theorem s34a248u0 : After 34 248 0 33 :=
  after_step 248 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a248u0) s34a248u7

theorem row34a248n1 : Block 34 248 1 :=
  after_row 248 33 (by decide) s34a248u0

theorem s34a249u7 : After 34 249 7 26 :=
  after_end 249 7 26 (by decide) (by decide) (Light.liftFew Light.cs34a249u7)

theorem s34a249u0 : After 34 249 0 33 :=
  after_step 249 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a249u0) s34a249u7

theorem row34a249n1 : Block 34 249 1 :=
  after_row 249 33 (by decide) s34a249u0

theorem row34a248n2 : Block 34 248 2 :=
  @merge 34 248 1 1 row34a248n1 row34a249n1

theorem row34a247n3 : Block 34 247 3 :=
  @merge 34 247 1 2 row34a247n1 row34a248n2

theorem row34a244n6 : Block 34 244 6 :=
  @merge 34 244 3 3 row34a244n3 row34a247n3

theorem row34a238n12 : Block 34 238 12 :=
  @merge 34 238 6 6 row34a238n6 row34a244n6

theorem s34a250u16 : After 34 250 16 17 :=
  after_end 250 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a250u16)

theorem s34a250u7 : After 34 250 7 26 :=
  after_step 250 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a250u7) s34a250u16

theorem s34a250u0 : After 34 250 0 33 :=
  after_step 250 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a250u0) s34a250u7

theorem row34a250n1 : Block 34 250 1 :=
  after_row 250 33 (by decide) s34a250u0

theorem s34a251u16 : After 34 251 16 17 :=
  after_end 251 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a251u16)

theorem s34a251u7 : After 34 251 7 26 :=
  after_step 251 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a251u7) s34a251u16

theorem s34a251u0 : After 34 251 0 33 :=
  after_step 251 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a251u0) s34a251u7

theorem row34a251n1 : Block 34 251 1 :=
  after_row 251 33 (by decide) s34a251u0

theorem s34a252u16 : After 34 252 16 17 :=
  after_end 252 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a252u16)

theorem s34a252u7 : After 34 252 7 26 :=
  after_step 252 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a252u7) s34a252u16

theorem s34a252u0 : After 34 252 0 33 :=
  after_step 252 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a252u0) s34a252u7

theorem row34a252n1 : Block 34 252 1 :=
  after_row 252 33 (by decide) s34a252u0

theorem row34a251n2 : Block 34 251 2 :=
  @merge 34 251 1 1 row34a251n1 row34a252n1

theorem row34a250n3 : Block 34 250 3 :=
  @merge 34 250 1 2 row34a250n1 row34a251n2

theorem s34a253u16 : After 34 253 16 17 :=
  after_end 253 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a253u16)

theorem s34a253u7 : After 34 253 7 26 :=
  after_step 253 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a253u7) s34a253u16

theorem s34a253u0 : After 34 253 0 33 :=
  after_step 253 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a253u0) s34a253u7

theorem row34a253n1 : Block 34 253 1 :=
  after_row 253 33 (by decide) s34a253u0

theorem s34a254u16 : After 34 254 16 17 :=
  after_end 254 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a254u16)

theorem s34a254u7 : After 34 254 7 26 :=
  after_step 254 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a254u7) s34a254u16

theorem s34a254u0 : After 34 254 0 33 :=
  after_step 254 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a254u0) s34a254u7

theorem row34a254n1 : Block 34 254 1 :=
  after_row 254 33 (by decide) s34a254u0

theorem s34a255u16 : After 34 255 16 17 :=
  after_end 255 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a255u16)

theorem s34a255u7 : After 34 255 7 26 :=
  after_step 255 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a255u7) s34a255u16

theorem s34a255u0 : After 34 255 0 33 :=
  after_step 255 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a255u0) s34a255u7

theorem row34a255n1 : Block 34 255 1 :=
  after_row 255 33 (by decide) s34a255u0

theorem row34a254n2 : Block 34 254 2 :=
  @merge 34 254 1 1 row34a254n1 row34a255n1

theorem row34a253n3 : Block 34 253 3 :=
  @merge 34 253 1 2 row34a253n1 row34a254n2

theorem row34a250n6 : Block 34 250 6 :=
  @merge 34 250 3 3 row34a250n3 row34a253n3

theorem s34a256u16 : After 34 256 16 17 :=
  after_end 256 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a256u16)

theorem s34a256u7 : After 34 256 7 26 :=
  after_step 256 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a256u7) s34a256u16

theorem s34a256u0 : After 34 256 0 33 :=
  after_step 256 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a256u0) s34a256u7

theorem row34a256n1 : Block 34 256 1 :=
  after_row 256 33 (by decide) s34a256u0

theorem s34a257u16 : After 34 257 16 17 :=
  after_end 257 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a257u16)

theorem s34a257u7 : After 34 257 7 26 :=
  after_step 257 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a257u7) s34a257u16

theorem s34a257u0 : After 34 257 0 33 :=
  after_step 257 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a257u0) s34a257u7

theorem row34a257n1 : Block 34 257 1 :=
  after_row 257 33 (by decide) s34a257u0

theorem s34a258u16 : After 34 258 16 17 :=
  after_end 258 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a258u16)

theorem s34a258u7 : After 34 258 7 26 :=
  after_step 258 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a258u7) s34a258u16

theorem s34a258u0 : After 34 258 0 33 :=
  after_step 258 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a258u0) s34a258u7

theorem row34a258n1 : Block 34 258 1 :=
  after_row 258 33 (by decide) s34a258u0

theorem row34a257n2 : Block 34 257 2 :=
  @merge 34 257 1 1 row34a257n1 row34a258n1

theorem row34a256n3 : Block 34 256 3 :=
  @merge 34 256 1 2 row34a256n1 row34a257n2

theorem s34a259u16 : After 34 259 16 17 :=
  after_end 259 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a259u16)

theorem s34a259u7 : After 34 259 7 26 :=
  after_step 259 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a259u7) s34a259u16

theorem s34a259u0 : After 34 259 0 33 :=
  after_step 259 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a259u0) s34a259u7

theorem row34a259n1 : Block 34 259 1 :=
  after_row 259 33 (by decide) s34a259u0

theorem s34a260u16 : After 34 260 16 17 :=
  after_end 260 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a260u16)

theorem s34a260u7 : After 34 260 7 26 :=
  after_step 260 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a260u7) s34a260u16

theorem s34a260u0 : After 34 260 0 33 :=
  after_step 260 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a260u0) s34a260u7

theorem row34a260n1 : Block 34 260 1 :=
  after_row 260 33 (by decide) s34a260u0

theorem s34a261u16 : After 34 261 16 17 :=
  after_end 261 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a261u16)

theorem s34a261u7 : After 34 261 7 26 :=
  after_step 261 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a261u7) s34a261u16

theorem s34a261u0 : After 34 261 0 33 :=
  after_step 261 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a261u0) s34a261u7

theorem row34a261n1 : Block 34 261 1 :=
  after_row 261 33 (by decide) s34a261u0

theorem row34a260n2 : Block 34 260 2 :=
  @merge 34 260 1 1 row34a260n1 row34a261n1

theorem row34a259n3 : Block 34 259 3 :=
  @merge 34 259 1 2 row34a259n1 row34a260n2

theorem row34a256n6 : Block 34 256 6 :=
  @merge 34 256 3 3 row34a256n3 row34a259n3

theorem row34a250n12 : Block 34 250 12 :=
  @merge 34 250 6 6 row34a250n6 row34a256n6

theorem row34a238n24 : Block 34 238 24 :=
  @merge 34 238 12 12 row34a238n12 row34a250n12

theorem s34a262u16 : After 34 262 16 17 :=
  after_end 262 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a262u16)

theorem s34a262u7 : After 34 262 7 26 :=
  after_step 262 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a262u7) s34a262u16

theorem s34a262u0 : After 34 262 0 33 :=
  after_step 262 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a262u0) s34a262u7

theorem row34a262n1 : Block 34 262 1 :=
  after_row 262 33 (by decide) s34a262u0

theorem s34a263u16 : After 34 263 16 17 :=
  after_end 263 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a263u16)

theorem s34a263u7 : After 34 263 7 26 :=
  after_step 263 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a263u7) s34a263u16

theorem s34a263u0 : After 34 263 0 33 :=
  after_step 263 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a263u0) s34a263u7

theorem row34a263n1 : Block 34 263 1 :=
  after_row 263 33 (by decide) s34a263u0

theorem s34a264u16 : After 34 264 16 17 :=
  after_end 264 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a264u16)

theorem s34a264u7 : After 34 264 7 26 :=
  after_step 264 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a264u7) s34a264u16

theorem s34a264u0 : After 34 264 0 33 :=
  after_step 264 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a264u0) s34a264u7

theorem row34a264n1 : Block 34 264 1 :=
  after_row 264 33 (by decide) s34a264u0

theorem row34a263n2 : Block 34 263 2 :=
  @merge 34 263 1 1 row34a263n1 row34a264n1

theorem row34a262n3 : Block 34 262 3 :=
  @merge 34 262 1 2 row34a262n1 row34a263n2

theorem s34a265u16 : After 34 265 16 17 :=
  after_end 265 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a265u16)

theorem s34a265u7 : After 34 265 7 26 :=
  after_step 265 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a265u7) s34a265u16

theorem s34a265u0 : After 34 265 0 33 :=
  after_step 265 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a265u0) s34a265u7

theorem row34a265n1 : Block 34 265 1 :=
  after_row 265 33 (by decide) s34a265u0

theorem s34a266u16 : After 34 266 16 17 :=
  after_end 266 16 17 (by decide) (by decide) (Light.liftFew Light.cs34a266u16)

theorem s34a266u7 : After 34 266 7 26 :=
  after_step 266 7 17 8 (by decide) (by decide) (Light.liftEarly Light.cs34a266u7) s34a266u16

theorem s34a266u0 : After 34 266 0 33 :=
  after_step 266 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a266u0) s34a266u7

theorem row34a266n1 : Block 34 266 1 :=
  after_row 266 33 (by decide) s34a266u0

theorem s34a267u15 : After 34 267 15 18 :=
  after_end 267 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a267u15)

theorem s34a267u7 : After 34 267 7 26 :=
  after_step 267 7 18 7 (by decide) (by decide) (Light.liftEarly Light.cs34a267u7) s34a267u15

theorem s34a267u0 : After 34 267 0 33 :=
  after_step 267 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a267u0) s34a267u7

theorem row34a267n1 : Block 34 267 1 :=
  after_row 267 33 (by decide) s34a267u0

theorem row34a266n2 : Block 34 266 2 :=
  @merge 34 266 1 1 row34a266n1 row34a267n1

theorem row34a265n3 : Block 34 265 3 :=
  @merge 34 265 1 2 row34a265n1 row34a266n2

theorem row34a262n6 : Block 34 262 6 :=
  @merge 34 262 3 3 row34a262n3 row34a265n3

theorem s34a268u15 : After 34 268 15 18 :=
  after_end 268 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a268u15)

theorem s34a268u7 : After 34 268 7 26 :=
  after_step 268 7 18 7 (by decide) (by decide) (Light.liftEarly Light.cs34a268u7) s34a268u15

theorem s34a268u0 : After 34 268 0 33 :=
  after_step 268 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a268u0) s34a268u7

theorem row34a268n1 : Block 34 268 1 :=
  after_row 268 33 (by decide) s34a268u0

theorem s34a269u15 : After 34 269 15 18 :=
  after_end 269 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a269u15)

theorem s34a269u7 : After 34 269 7 26 :=
  after_step 269 7 18 7 (by decide) (by decide) (Light.liftEarly Light.cs34a269u7) s34a269u15

theorem s34a269u0 : After 34 269 0 33 :=
  after_step 269 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a269u0) s34a269u7

theorem row34a269n1 : Block 34 269 1 :=
  after_row 269 33 (by decide) s34a269u0

theorem s34a270u15 : After 34 270 15 18 :=
  after_end 270 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a270u15)

theorem s34a270u7 : After 34 270 7 26 :=
  after_step 270 7 18 7 (by decide) (by decide) (Light.liftEarly Light.cs34a270u7) s34a270u15

theorem s34a270u0 : After 34 270 0 33 :=
  after_step 270 0 26 6 (by decide) (by decide) (Light.liftEarly Light.cs34a270u0) s34a270u7

theorem row34a270n1 : Block 34 270 1 :=
  after_row 270 33 (by decide) s34a270u0

theorem row34a269n2 : Block 34 269 2 :=
  @merge 34 269 1 1 row34a269n1 row34a270n1

theorem row34a268n3 : Block 34 268 3 :=
  @merge 34 268 1 2 row34a268n1 row34a269n2

theorem s34a271u14 : After 34 271 14 19 :=
  after_end 271 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a271u14)

theorem s34a271u6 : After 34 271 6 27 :=
  after_step 271 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a271u6) s34a271u14

theorem s34a271u0 : After 34 271 0 33 :=
  after_step 271 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a271u0) s34a271u6

theorem row34a271n1 : Block 34 271 1 :=
  after_row 271 33 (by decide) s34a271u0

theorem s34a272u14 : After 34 272 14 19 :=
  after_end 272 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a272u14)

theorem s34a272u6 : After 34 272 6 27 :=
  after_step 272 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a272u6) s34a272u14

theorem s34a272u0 : After 34 272 0 33 :=
  after_step 272 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a272u0) s34a272u6

theorem row34a272n1 : Block 34 272 1 :=
  after_row 272 33 (by decide) s34a272u0

theorem s34a273u14 : After 34 273 14 19 :=
  after_end 273 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a273u14)

theorem s34a273u6 : After 34 273 6 27 :=
  after_step 273 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a273u6) s34a273u14

theorem s34a273u0 : After 34 273 0 33 :=
  after_step 273 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a273u0) s34a273u6

theorem row34a273n1 : Block 34 273 1 :=
  after_row 273 33 (by decide) s34a273u0

theorem row34a272n2 : Block 34 272 2 :=
  @merge 34 272 1 1 row34a272n1 row34a273n1

theorem row34a271n3 : Block 34 271 3 :=
  @merge 34 271 1 2 row34a271n1 row34a272n2

theorem row34a268n6 : Block 34 268 6 :=
  @merge 34 268 3 3 row34a268n3 row34a271n3

theorem row34a262n12 : Block 34 262 12 :=
  @merge 34 262 6 6 row34a262n6 row34a268n6

theorem s34a274u14 : After 34 274 14 19 :=
  after_end 274 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a274u14)

theorem s34a274u6 : After 34 274 6 27 :=
  after_step 274 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a274u6) s34a274u14

theorem s34a274u0 : After 34 274 0 33 :=
  after_step 274 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a274u0) s34a274u6

theorem row34a274n1 : Block 34 274 1 :=
  after_row 274 33 (by decide) s34a274u0

theorem s34a275u14 : After 34 275 14 19 :=
  after_end 275 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a275u14)

theorem s34a275u6 : After 34 275 6 27 :=
  after_step 275 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a275u6) s34a275u14

theorem s34a275u0 : After 34 275 0 33 :=
  after_step 275 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a275u0) s34a275u6

theorem row34a275n1 : Block 34 275 1 :=
  after_row 275 33 (by decide) s34a275u0

theorem s34a276u14 : After 34 276 14 19 :=
  after_end 276 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a276u14)

theorem s34a276u6 : After 34 276 6 27 :=
  after_step 276 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a276u6) s34a276u14

theorem s34a276u0 : After 34 276 0 33 :=
  after_step 276 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a276u0) s34a276u6

theorem row34a276n1 : Block 34 276 1 :=
  after_row 276 33 (by decide) s34a276u0

theorem row34a275n2 : Block 34 275 2 :=
  @merge 34 275 1 1 row34a275n1 row34a276n1

theorem row34a274n3 : Block 34 274 3 :=
  @merge 34 274 1 2 row34a274n1 row34a275n2

theorem s34a277u14 : After 34 277 14 19 :=
  after_end 277 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a277u14)

theorem s34a277u6 : After 34 277 6 27 :=
  after_step 277 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a277u6) s34a277u14

theorem s34a277u0 : After 34 277 0 33 :=
  after_step 277 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a277u0) s34a277u6

theorem row34a277n1 : Block 34 277 1 :=
  after_row 277 33 (by decide) s34a277u0

theorem s34a278u14 : After 34 278 14 19 :=
  after_end 278 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a278u14)

theorem s34a278u6 : After 34 278 6 27 :=
  after_step 278 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a278u6) s34a278u14

theorem s34a278u0 : After 34 278 0 33 :=
  after_step 278 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a278u0) s34a278u6

theorem row34a278n1 : Block 34 278 1 :=
  after_row 278 33 (by decide) s34a278u0

theorem s34a279u14 : After 34 279 14 19 :=
  after_end 279 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a279u14)

theorem s34a279u6 : After 34 279 6 27 :=
  after_step 279 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a279u6) s34a279u14

theorem s34a279u0 : After 34 279 0 33 :=
  after_step 279 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a279u0) s34a279u6

theorem row34a279n1 : Block 34 279 1 :=
  after_row 279 33 (by decide) s34a279u0

theorem row34a278n2 : Block 34 278 2 :=
  @merge 34 278 1 1 row34a278n1 row34a279n1

theorem row34a277n3 : Block 34 277 3 :=
  @merge 34 277 1 2 row34a277n1 row34a278n2

theorem row34a274n6 : Block 34 274 6 :=
  @merge 34 274 3 3 row34a274n3 row34a277n3

theorem s34a280u14 : After 34 280 14 19 :=
  after_end 280 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a280u14)

theorem s34a280u6 : After 34 280 6 27 :=
  after_step 280 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a280u6) s34a280u14

theorem s34a280u0 : After 34 280 0 33 :=
  after_step 280 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a280u0) s34a280u6

theorem row34a280n1 : Block 34 280 1 :=
  after_row 280 33 (by decide) s34a280u0

theorem s34a281u14 : After 34 281 14 19 :=
  after_end 281 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a281u14)

theorem s34a281u6 : After 34 281 6 27 :=
  after_step 281 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a281u6) s34a281u14

theorem s34a281u0 : After 34 281 0 33 :=
  after_step 281 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a281u0) s34a281u6

theorem row34a281n1 : Block 34 281 1 :=
  after_row 281 33 (by decide) s34a281u0

theorem s34a282u14 : After 34 282 14 19 :=
  after_end 282 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a282u14)

theorem s34a282u6 : After 34 282 6 27 :=
  after_step 282 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a282u6) s34a282u14

theorem s34a282u0 : After 34 282 0 33 :=
  after_step 282 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a282u0) s34a282u6

theorem row34a282n1 : Block 34 282 1 :=
  after_row 282 33 (by decide) s34a282u0

theorem row34a281n2 : Block 34 281 2 :=
  @merge 34 281 1 1 row34a281n1 row34a282n1

theorem row34a280n3 : Block 34 280 3 :=
  @merge 34 280 1 2 row34a280n1 row34a281n2

theorem s34a283u14 : After 34 283 14 19 :=
  after_end 283 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a283u14)

theorem s34a283u6 : After 34 283 6 27 :=
  after_step 283 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a283u6) s34a283u14

theorem s34a283u0 : After 34 283 0 33 :=
  after_step 283 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a283u0) s34a283u6

theorem row34a283n1 : Block 34 283 1 :=
  after_row 283 33 (by decide) s34a283u0

theorem s34a284u14 : After 34 284 14 19 :=
  after_end 284 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a284u14)

theorem s34a284u6 : After 34 284 6 27 :=
  after_step 284 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a284u6) s34a284u14

theorem s34a284u0 : After 34 284 0 33 :=
  after_step 284 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a284u0) s34a284u6

theorem row34a284n1 : Block 34 284 1 :=
  after_row 284 33 (by decide) s34a284u0

theorem s34a285u14 : After 34 285 14 19 :=
  after_end 285 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a285u14)

theorem s34a285u6 : After 34 285 6 27 :=
  after_step 285 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a285u6) s34a285u14

theorem s34a285u0 : After 34 285 0 33 :=
  after_step 285 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a285u0) s34a285u6

theorem row34a285n1 : Block 34 285 1 :=
  after_row 285 33 (by decide) s34a285u0

theorem row34a284n2 : Block 34 284 2 :=
  @merge 34 284 1 1 row34a284n1 row34a285n1

theorem row34a283n3 : Block 34 283 3 :=
  @merge 34 283 1 2 row34a283n1 row34a284n2

theorem row34a280n6 : Block 34 280 6 :=
  @merge 34 280 3 3 row34a280n3 row34a283n3

theorem row34a274n12 : Block 34 274 12 :=
  @merge 34 274 6 6 row34a274n6 row34a280n6

theorem row34a262n24 : Block 34 262 24 :=
  @merge 34 262 12 12 row34a262n12 row34a274n12

theorem s34a286u14 : After 34 286 14 19 :=
  after_end 286 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a286u14)

theorem s34a286u6 : After 34 286 6 27 :=
  after_step 286 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a286u6) s34a286u14

theorem s34a286u0 : After 34 286 0 33 :=
  after_step 286 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a286u0) s34a286u6

theorem row34a286n1 : Block 34 286 1 :=
  after_row 286 33 (by decide) s34a286u0

theorem s34a287u14 : After 34 287 14 19 :=
  after_end 287 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a287u14)

theorem s34a287u6 : After 34 287 6 27 :=
  after_step 287 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a287u6) s34a287u14

theorem s34a287u0 : After 34 287 0 33 :=
  after_step 287 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a287u0) s34a287u6

theorem row34a287n1 : Block 34 287 1 :=
  after_row 287 33 (by decide) s34a287u0

theorem s34a288u14 : After 34 288 14 19 :=
  after_end 288 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a288u14)

theorem s34a288u6 : After 34 288 6 27 :=
  after_step 288 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a288u6) s34a288u14

theorem s34a288u0 : After 34 288 0 33 :=
  after_step 288 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a288u0) s34a288u6

theorem row34a288n1 : Block 34 288 1 :=
  after_row 288 33 (by decide) s34a288u0

theorem row34a287n2 : Block 34 287 2 :=
  @merge 34 287 1 1 row34a287n1 row34a288n1

theorem row34a286n3 : Block 34 286 3 :=
  @merge 34 286 1 2 row34a286n1 row34a287n2

theorem s34a289u14 : After 34 289 14 19 :=
  after_end 289 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a289u14)

theorem s34a289u6 : After 34 289 6 27 :=
  after_step 289 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a289u6) s34a289u14

theorem s34a289u0 : After 34 289 0 33 :=
  after_step 289 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a289u0) s34a289u6

theorem row34a289n1 : Block 34 289 1 :=
  after_row 289 33 (by decide) s34a289u0

theorem s34a290u14 : After 34 290 14 19 :=
  after_end 290 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a290u14)

theorem s34a290u6 : After 34 290 6 27 :=
  after_step 290 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a290u6) s34a290u14

theorem s34a290u0 : After 34 290 0 33 :=
  after_step 290 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a290u0) s34a290u6

theorem row34a290n1 : Block 34 290 1 :=
  after_row 290 33 (by decide) s34a290u0

theorem s34a291u14 : After 34 291 14 19 :=
  after_end 291 14 19 (by decide) (by decide) (Light.liftFew Light.cs34a291u14)

theorem s34a291u6 : After 34 291 6 27 :=
  after_step 291 6 19 7 (by decide) (by decide) (Light.liftEarly Light.cs34a291u6) s34a291u14

theorem s34a291u0 : After 34 291 0 33 :=
  after_step 291 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a291u0) s34a291u6

theorem row34a291n1 : Block 34 291 1 :=
  after_row 291 33 (by decide) s34a291u0

theorem row34a290n2 : Block 34 290 2 :=
  @merge 34 290 1 1 row34a290n1 row34a291n1

theorem row34a289n3 : Block 34 289 3 :=
  @merge 34 289 1 2 row34a289n1 row34a290n2

theorem row34a286n6 : Block 34 286 6 :=
  @merge 34 286 3 3 row34a286n3 row34a289n3

theorem s34a292u13 : After 34 292 13 20 :=
  after_end 292 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a292u13)

theorem s34a292u6 : After 34 292 6 27 :=
  after_step 292 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a292u6) s34a292u13

theorem s34a292u0 : After 34 292 0 33 :=
  after_step 292 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a292u0) s34a292u6

theorem row34a292n1 : Block 34 292 1 :=
  after_row 292 33 (by decide) s34a292u0

theorem s34a293u13 : After 34 293 13 20 :=
  after_end 293 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a293u13)

theorem s34a293u6 : After 34 293 6 27 :=
  after_step 293 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a293u6) s34a293u13

theorem s34a293u0 : After 34 293 0 33 :=
  after_step 293 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a293u0) s34a293u6

theorem row34a293n1 : Block 34 293 1 :=
  after_row 293 33 (by decide) s34a293u0

theorem s34a294u13 : After 34 294 13 20 :=
  after_end 294 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a294u13)

theorem s34a294u6 : After 34 294 6 27 :=
  after_step 294 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a294u6) s34a294u13

theorem s34a294u0 : After 34 294 0 33 :=
  after_step 294 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a294u0) s34a294u6

theorem row34a294n1 : Block 34 294 1 :=
  after_row 294 33 (by decide) s34a294u0

theorem row34a293n2 : Block 34 293 2 :=
  @merge 34 293 1 1 row34a293n1 row34a294n1

theorem row34a292n3 : Block 34 292 3 :=
  @merge 34 292 1 2 row34a292n1 row34a293n2

theorem s34a295u13 : After 34 295 13 20 :=
  after_end 295 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a295u13)

theorem s34a295u6 : After 34 295 6 27 :=
  after_step 295 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a295u6) s34a295u13

theorem s34a295u0 : After 34 295 0 33 :=
  after_step 295 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a295u0) s34a295u6

theorem row34a295n1 : Block 34 295 1 :=
  after_row 295 33 (by decide) s34a295u0

theorem s34a296u13 : After 34 296 13 20 :=
  after_end 296 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a296u13)

theorem s34a296u6 : After 34 296 6 27 :=
  after_step 296 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a296u6) s34a296u13

theorem s34a296u0 : After 34 296 0 33 :=
  after_step 296 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a296u0) s34a296u6

theorem row34a296n1 : Block 34 296 1 :=
  after_row 296 33 (by decide) s34a296u0

theorem s34a297u13 : After 34 297 13 20 :=
  after_end 297 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a297u13)

theorem s34a297u6 : After 34 297 6 27 :=
  after_step 297 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a297u6) s34a297u13

theorem s34a297u0 : After 34 297 0 33 :=
  after_step 297 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a297u0) s34a297u6

theorem row34a297n1 : Block 34 297 1 :=
  after_row 297 33 (by decide) s34a297u0

theorem row34a296n2 : Block 34 296 2 :=
  @merge 34 296 1 1 row34a296n1 row34a297n1

theorem row34a295n3 : Block 34 295 3 :=
  @merge 34 295 1 2 row34a295n1 row34a296n2

theorem row34a292n6 : Block 34 292 6 :=
  @merge 34 292 3 3 row34a292n3 row34a295n3

theorem row34a286n12 : Block 34 286 12 :=
  @merge 34 286 6 6 row34a286n6 row34a292n6

theorem s34a298u13 : After 34 298 13 20 :=
  after_end 298 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a298u13)

theorem s34a298u6 : After 34 298 6 27 :=
  after_step 298 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a298u6) s34a298u13

theorem s34a298u0 : After 34 298 0 33 :=
  after_step 298 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a298u0) s34a298u6

theorem row34a298n1 : Block 34 298 1 :=
  after_row 298 33 (by decide) s34a298u0

theorem s34a299u13 : After 34 299 13 20 :=
  after_end 299 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a299u13)

theorem s34a299u6 : After 34 299 6 27 :=
  after_step 299 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a299u6) s34a299u13

theorem s34a299u0 : After 34 299 0 33 :=
  after_step 299 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a299u0) s34a299u6

theorem row34a299n1 : Block 34 299 1 :=
  after_row 299 33 (by decide) s34a299u0

theorem s34a300u13 : After 34 300 13 20 :=
  after_end 300 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a300u13)

theorem s34a300u6 : After 34 300 6 27 :=
  after_step 300 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a300u6) s34a300u13

theorem s34a300u0 : After 34 300 0 33 :=
  after_step 300 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a300u0) s34a300u6

theorem row34a300n1 : Block 34 300 1 :=
  after_row 300 33 (by decide) s34a300u0

theorem row34a299n2 : Block 34 299 2 :=
  @merge 34 299 1 1 row34a299n1 row34a300n1

theorem row34a298n3 : Block 34 298 3 :=
  @merge 34 298 1 2 row34a298n1 row34a299n2

theorem s34a301u13 : After 34 301 13 20 :=
  after_end 301 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a301u13)

theorem s34a301u6 : After 34 301 6 27 :=
  after_step 301 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a301u6) s34a301u13

theorem s34a301u0 : After 34 301 0 33 :=
  after_step 301 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a301u0) s34a301u6

theorem row34a301n1 : Block 34 301 1 :=
  after_row 301 33 (by decide) s34a301u0

theorem s34a302u13 : After 34 302 13 20 :=
  after_end 302 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a302u13)

theorem s34a302u6 : After 34 302 6 27 :=
  after_step 302 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a302u6) s34a302u13

theorem s34a302u0 : After 34 302 0 33 :=
  after_step 302 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a302u0) s34a302u6

theorem row34a302n1 : Block 34 302 1 :=
  after_row 302 33 (by decide) s34a302u0

theorem s34a303u13 : After 34 303 13 20 :=
  after_end 303 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a303u13)

theorem s34a303u6 : After 34 303 6 27 :=
  after_step 303 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a303u6) s34a303u13

theorem s34a303u0 : After 34 303 0 33 :=
  after_step 303 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a303u0) s34a303u6

theorem row34a303n1 : Block 34 303 1 :=
  after_row 303 33 (by decide) s34a303u0

theorem row34a302n2 : Block 34 302 2 :=
  @merge 34 302 1 1 row34a302n1 row34a303n1

theorem row34a301n3 : Block 34 301 3 :=
  @merge 34 301 1 2 row34a301n1 row34a302n2

theorem row34a298n6 : Block 34 298 6 :=
  @merge 34 298 3 3 row34a298n3 row34a301n3

theorem s34a304u13 : After 34 304 13 20 :=
  after_end 304 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a304u13)

theorem s34a304u6 : After 34 304 6 27 :=
  after_step 304 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a304u6) s34a304u13

theorem s34a304u0 : After 34 304 0 33 :=
  after_step 304 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a304u0) s34a304u6

theorem row34a304n1 : Block 34 304 1 :=
  after_row 304 33 (by decide) s34a304u0

theorem s34a305u13 : After 34 305 13 20 :=
  after_end 305 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a305u13)

theorem s34a305u6 : After 34 305 6 27 :=
  after_step 305 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a305u6) s34a305u13

theorem s34a305u0 : After 34 305 0 33 :=
  after_step 305 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a305u0) s34a305u6

theorem row34a305n1 : Block 34 305 1 :=
  after_row 305 33 (by decide) s34a305u0

theorem s34a306u13 : After 34 306 13 20 :=
  after_end 306 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a306u13)

theorem s34a306u6 : After 34 306 6 27 :=
  after_step 306 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a306u6) s34a306u13

theorem s34a306u0 : After 34 306 0 33 :=
  after_step 306 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a306u0) s34a306u6

theorem row34a306n1 : Block 34 306 1 :=
  after_row 306 33 (by decide) s34a306u0

theorem row34a305n2 : Block 34 305 2 :=
  @merge 34 305 1 1 row34a305n1 row34a306n1

theorem row34a304n3 : Block 34 304 3 :=
  @merge 34 304 1 2 row34a304n1 row34a305n2

theorem s34a307u13 : After 34 307 13 20 :=
  after_end 307 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a307u13)

theorem s34a307u6 : After 34 307 6 27 :=
  after_step 307 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a307u6) s34a307u13

theorem s34a307u0 : After 34 307 0 33 :=
  after_step 307 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a307u0) s34a307u6

theorem row34a307n1 : Block 34 307 1 :=
  after_row 307 33 (by decide) s34a307u0

theorem s34a308u13 : After 34 308 13 20 :=
  after_end 308 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a308u13)

theorem s34a308u6 : After 34 308 6 27 :=
  after_step 308 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a308u6) s34a308u13

theorem s34a308u0 : After 34 308 0 33 :=
  after_step 308 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a308u0) s34a308u6

theorem row34a308n1 : Block 34 308 1 :=
  after_row 308 33 (by decide) s34a308u0

theorem s34a309u13 : After 34 309 13 20 :=
  after_end 309 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a309u13)

theorem s34a309u6 : After 34 309 6 27 :=
  after_step 309 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a309u6) s34a309u13

theorem s34a309u0 : After 34 309 0 33 :=
  after_step 309 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a309u0) s34a309u6

theorem row34a309n1 : Block 34 309 1 :=
  after_row 309 33 (by decide) s34a309u0

theorem row34a308n2 : Block 34 308 2 :=
  @merge 34 308 1 1 row34a308n1 row34a309n1

theorem row34a307n3 : Block 34 307 3 :=
  @merge 34 307 1 2 row34a307n1 row34a308n2

theorem row34a304n6 : Block 34 304 6 :=
  @merge 34 304 3 3 row34a304n3 row34a307n3

theorem row34a298n12 : Block 34 298 12 :=
  @merge 34 298 6 6 row34a298n6 row34a304n6

theorem row34a286n24 : Block 34 286 24 :=
  @merge 34 286 12 12 row34a286n12 row34a298n12

theorem s34a310u13 : After 34 310 13 20 :=
  after_end 310 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a310u13)

theorem s34a310u6 : After 34 310 6 27 :=
  after_step 310 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a310u6) s34a310u13

theorem s34a310u0 : After 34 310 0 33 :=
  after_step 310 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a310u0) s34a310u6

theorem row34a310n1 : Block 34 310 1 :=
  after_row 310 33 (by decide) s34a310u0

theorem s34a311u13 : After 34 311 13 20 :=
  after_end 311 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a311u13)

theorem s34a311u6 : After 34 311 6 27 :=
  after_step 311 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a311u6) s34a311u13

theorem s34a311u0 : After 34 311 0 33 :=
  after_step 311 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a311u0) s34a311u6

theorem row34a311n1 : Block 34 311 1 :=
  after_row 311 33 (by decide) s34a311u0

theorem s34a312u13 : After 34 312 13 20 :=
  after_end 312 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a312u13)

theorem s34a312u6 : After 34 312 6 27 :=
  after_step 312 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a312u6) s34a312u13

theorem s34a312u0 : After 34 312 0 33 :=
  after_step 312 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a312u0) s34a312u6

theorem row34a312n1 : Block 34 312 1 :=
  after_row 312 33 (by decide) s34a312u0

theorem row34a311n2 : Block 34 311 2 :=
  @merge 34 311 1 1 row34a311n1 row34a312n1

theorem row34a310n3 : Block 34 310 3 :=
  @merge 34 310 1 2 row34a310n1 row34a311n2

theorem s34a313u13 : After 34 313 13 20 :=
  after_end 313 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a313u13)

theorem s34a313u6 : After 34 313 6 27 :=
  after_step 313 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a313u6) s34a313u13

theorem s34a313u0 : After 34 313 0 33 :=
  after_step 313 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a313u0) s34a313u6

theorem row34a313n1 : Block 34 313 1 :=
  after_row 313 33 (by decide) s34a313u0

theorem s34a314u13 : After 34 314 13 20 :=
  after_end 314 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a314u13)

theorem s34a314u6 : After 34 314 6 27 :=
  after_step 314 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a314u6) s34a314u13

theorem s34a314u0 : After 34 314 0 33 :=
  after_step 314 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a314u0) s34a314u6

theorem row34a314n1 : Block 34 314 1 :=
  after_row 314 33 (by decide) s34a314u0

theorem s34a315u13 : After 34 315 13 20 :=
  after_end 315 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a315u13)

theorem s34a315u6 : After 34 315 6 27 :=
  after_step 315 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a315u6) s34a315u13

theorem s34a315u0 : After 34 315 0 33 :=
  after_step 315 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a315u0) s34a315u6

theorem row34a315n1 : Block 34 315 1 :=
  after_row 315 33 (by decide) s34a315u0

theorem row34a314n2 : Block 34 314 2 :=
  @merge 34 314 1 1 row34a314n1 row34a315n1

theorem row34a313n3 : Block 34 313 3 :=
  @merge 34 313 1 2 row34a313n1 row34a314n2

theorem row34a310n6 : Block 34 310 6 :=
  @merge 34 310 3 3 row34a310n3 row34a313n3

theorem s34a316u13 : After 34 316 13 20 :=
  after_end 316 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a316u13)

theorem s34a316u6 : After 34 316 6 27 :=
  after_step 316 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a316u6) s34a316u13

theorem s34a316u0 : After 34 316 0 33 :=
  after_step 316 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a316u0) s34a316u6

theorem row34a316n1 : Block 34 316 1 :=
  after_row 316 33 (by decide) s34a316u0

theorem s34a317u13 : After 34 317 13 20 :=
  after_end 317 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a317u13)

theorem s34a317u6 : After 34 317 6 27 :=
  after_step 317 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a317u6) s34a317u13

theorem s34a317u0 : After 34 317 0 33 :=
  after_step 317 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a317u0) s34a317u6

theorem row34a317n1 : Block 34 317 1 :=
  after_row 317 33 (by decide) s34a317u0

theorem s34a318u13 : After 34 318 13 20 :=
  after_end 318 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a318u13)

theorem s34a318u6 : After 34 318 6 27 :=
  after_step 318 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a318u6) s34a318u13

theorem s34a318u0 : After 34 318 0 33 :=
  after_step 318 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a318u0) s34a318u6

theorem row34a318n1 : Block 34 318 1 :=
  after_row 318 33 (by decide) s34a318u0

theorem row34a317n2 : Block 34 317 2 :=
  @merge 34 317 1 1 row34a317n1 row34a318n1

theorem row34a316n3 : Block 34 316 3 :=
  @merge 34 316 1 2 row34a316n1 row34a317n2

theorem s34a319u13 : After 34 319 13 20 :=
  after_end 319 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a319u13)

theorem s34a319u6 : After 34 319 6 27 :=
  after_step 319 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a319u6) s34a319u13

theorem s34a319u0 : After 34 319 0 33 :=
  after_step 319 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a319u0) s34a319u6

theorem row34a319n1 : Block 34 319 1 :=
  after_row 319 33 (by decide) s34a319u0

theorem s34a320u13 : After 34 320 13 20 :=
  after_end 320 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a320u13)

theorem s34a320u6 : After 34 320 6 27 :=
  after_step 320 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a320u6) s34a320u13

theorem s34a320u0 : After 34 320 0 33 :=
  after_step 320 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a320u0) s34a320u6

theorem row34a320n1 : Block 34 320 1 :=
  after_row 320 33 (by decide) s34a320u0

theorem s34a321u13 : After 34 321 13 20 :=
  after_end 321 13 20 (by decide) (by decide) (Light.liftFew Light.cs34a321u13)

theorem s34a321u6 : After 34 321 6 27 :=
  after_step 321 6 20 6 (by decide) (by decide) (Light.liftEarly Light.cs34a321u6) s34a321u13

theorem s34a321u0 : After 34 321 0 33 :=
  after_step 321 0 27 5 (by decide) (by decide) (Light.liftEarly Light.cs34a321u0) s34a321u6

theorem row34a321n1 : Block 34 321 1 :=
  after_row 321 33 (by decide) s34a321u0

theorem row34a320n2 : Block 34 320 2 :=
  @merge 34 320 1 1 row34a320n1 row34a321n1

theorem row34a319n3 : Block 34 319 3 :=
  @merge 34 319 1 2 row34a319n1 row34a320n2

theorem row34a316n6 : Block 34 316 6 :=
  @merge 34 316 3 3 row34a316n3 row34a319n3

theorem row34a310n12 : Block 34 310 12 :=
  @merge 34 310 6 6 row34a310n6 row34a316n6

theorem s34a322u12 : After 34 322 12 21 :=
  after_end 322 12 21 (by decide) (by decide) (Light.liftFew Light.cs34a322u12)

theorem s34a322u5 : After 34 322 5 28 :=
  after_step 322 5 21 6 (by decide) (by decide) (Light.liftEarly Light.cs34a322u5) s34a322u12

theorem s34a322u0 : After 34 322 0 33 :=
  after_step 322 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a322u0) s34a322u5

theorem row34a322n1 : Block 34 322 1 :=
  after_row 322 33 (by decide) s34a322u0

theorem s34a323u12 : After 34 323 12 21 :=
  after_end 323 12 21 (by decide) (by decide) (Light.liftFew Light.cs34a323u12)

theorem s34a323u5 : After 34 323 5 28 :=
  after_step 323 5 21 6 (by decide) (by decide) (Light.liftEarly Light.cs34a323u5) s34a323u12

theorem s34a323u0 : After 34 323 0 33 :=
  after_step 323 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a323u0) s34a323u5

theorem row34a323n1 : Block 34 323 1 :=
  after_row 323 33 (by decide) s34a323u0

theorem s34a324u12 : After 34 324 12 21 :=
  after_end 324 12 21 (by decide) (by decide) (Light.liftFew Light.cs34a324u12)

theorem s34a324u5 : After 34 324 5 28 :=
  after_step 324 5 21 6 (by decide) (by decide) (Light.liftEarly Light.cs34a324u5) s34a324u12

theorem s34a324u0 : After 34 324 0 33 :=
  after_step 324 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a324u0) s34a324u5

theorem row34a324n1 : Block 34 324 1 :=
  after_row 324 33 (by decide) s34a324u0

theorem row34a323n2 : Block 34 323 2 :=
  @merge 34 323 1 1 row34a323n1 row34a324n1

theorem row34a322n3 : Block 34 322 3 :=
  @merge 34 322 1 2 row34a322n1 row34a323n2

theorem s34a325u12 : After 34 325 12 21 :=
  after_end 325 12 21 (by decide) (by decide) (Light.liftFew Light.cs34a325u12)

theorem s34a325u5 : After 34 325 5 28 :=
  after_step 325 5 21 6 (by decide) (by decide) (Light.liftEarly Light.cs34a325u5) s34a325u12

theorem s34a325u0 : After 34 325 0 33 :=
  after_step 325 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a325u0) s34a325u5

theorem row34a325n1 : Block 34 325 1 :=
  after_row 325 33 (by decide) s34a325u0

theorem s34a326u11 : After 34 326 11 22 :=
  after_end 326 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a326u11)

theorem s34a326u5 : After 34 326 5 28 :=
  after_step 326 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a326u5) s34a326u11

theorem s34a326u0 : After 34 326 0 33 :=
  after_step 326 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a326u0) s34a326u5

theorem row34a326n1 : Block 34 326 1 :=
  after_row 326 33 (by decide) s34a326u0

theorem s34a327u11 : After 34 327 11 22 :=
  after_end 327 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a327u11)

theorem s34a327u5 : After 34 327 5 28 :=
  after_step 327 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a327u5) s34a327u11

theorem s34a327u0 : After 34 327 0 33 :=
  after_step 327 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a327u0) s34a327u5

theorem row34a327n1 : Block 34 327 1 :=
  after_row 327 33 (by decide) s34a327u0

theorem row34a326n2 : Block 34 326 2 :=
  @merge 34 326 1 1 row34a326n1 row34a327n1

theorem row34a325n3 : Block 34 325 3 :=
  @merge 34 325 1 2 row34a325n1 row34a326n2

theorem row34a322n6 : Block 34 322 6 :=
  @merge 34 322 3 3 row34a322n3 row34a325n3

theorem s34a328u11 : After 34 328 11 22 :=
  after_end 328 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a328u11)

theorem s34a328u5 : After 34 328 5 28 :=
  after_step 328 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a328u5) s34a328u11

theorem s34a328u0 : After 34 328 0 33 :=
  after_step 328 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a328u0) s34a328u5

theorem row34a328n1 : Block 34 328 1 :=
  after_row 328 33 (by decide) s34a328u0

theorem s34a329u11 : After 34 329 11 22 :=
  after_end 329 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a329u11)

theorem s34a329u5 : After 34 329 5 28 :=
  after_step 329 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a329u5) s34a329u11

theorem s34a329u0 : After 34 329 0 33 :=
  after_step 329 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a329u0) s34a329u5

theorem row34a329n1 : Block 34 329 1 :=
  after_row 329 33 (by decide) s34a329u0

theorem s34a330u11 : After 34 330 11 22 :=
  after_end 330 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a330u11)

theorem s34a330u5 : After 34 330 5 28 :=
  after_step 330 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a330u5) s34a330u11

theorem s34a330u0 : After 34 330 0 33 :=
  after_step 330 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a330u0) s34a330u5

theorem row34a330n1 : Block 34 330 1 :=
  after_row 330 33 (by decide) s34a330u0

theorem row34a329n2 : Block 34 329 2 :=
  @merge 34 329 1 1 row34a329n1 row34a330n1

theorem row34a328n3 : Block 34 328 3 :=
  @merge 34 328 1 2 row34a328n1 row34a329n2

theorem s34a331u11 : After 34 331 11 22 :=
  after_end 331 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a331u11)

theorem s34a331u5 : After 34 331 5 28 :=
  after_step 331 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a331u5) s34a331u11

theorem s34a331u0 : After 34 331 0 33 :=
  after_step 331 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a331u0) s34a331u5

theorem row34a331n1 : Block 34 331 1 :=
  after_row 331 33 (by decide) s34a331u0

theorem s34a332u11 : After 34 332 11 22 :=
  after_end 332 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a332u11)

theorem s34a332u5 : After 34 332 5 28 :=
  after_step 332 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a332u5) s34a332u11

theorem s34a332u0 : After 34 332 0 33 :=
  after_step 332 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a332u0) s34a332u5

theorem row34a332n1 : Block 34 332 1 :=
  after_row 332 33 (by decide) s34a332u0

theorem s34a333u11 : After 34 333 11 22 :=
  after_end 333 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a333u11)

theorem s34a333u5 : After 34 333 5 28 :=
  after_step 333 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a333u5) s34a333u11

theorem s34a333u0 : After 34 333 0 33 :=
  after_step 333 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a333u0) s34a333u5

theorem row34a333n1 : Block 34 333 1 :=
  after_row 333 33 (by decide) s34a333u0

theorem row34a332n2 : Block 34 332 2 :=
  @merge 34 332 1 1 row34a332n1 row34a333n1

theorem row34a331n3 : Block 34 331 3 :=
  @merge 34 331 1 2 row34a331n1 row34a332n2

theorem row34a328n6 : Block 34 328 6 :=
  @merge 34 328 3 3 row34a328n3 row34a331n3

theorem row34a322n12 : Block 34 322 12 :=
  @merge 34 322 6 6 row34a322n6 row34a328n6

theorem row34a310n24 : Block 34 310 24 :=
  @merge 34 310 12 12 row34a310n12 row34a322n12

theorem s34a334u11 : After 34 334 11 22 :=
  after_end 334 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a334u11)

theorem s34a334u5 : After 34 334 5 28 :=
  after_step 334 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a334u5) s34a334u11

theorem s34a334u0 : After 34 334 0 33 :=
  after_step 334 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a334u0) s34a334u5

theorem row34a334n1 : Block 34 334 1 :=
  after_row 334 33 (by decide) s34a334u0

theorem s34a335u11 : After 34 335 11 22 :=
  after_end 335 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a335u11)

theorem s34a335u5 : After 34 335 5 28 :=
  after_step 335 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a335u5) s34a335u11

theorem s34a335u0 : After 34 335 0 33 :=
  after_step 335 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a335u0) s34a335u5

theorem row34a335n1 : Block 34 335 1 :=
  after_row 335 33 (by decide) s34a335u0

theorem s34a336u11 : After 34 336 11 22 :=
  after_end 336 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a336u11)

theorem s34a336u5 : After 34 336 5 28 :=
  after_step 336 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a336u5) s34a336u11

theorem s34a336u0 : After 34 336 0 33 :=
  after_step 336 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a336u0) s34a336u5

theorem row34a336n1 : Block 34 336 1 :=
  after_row 336 33 (by decide) s34a336u0

theorem row34a335n2 : Block 34 335 2 :=
  @merge 34 335 1 1 row34a335n1 row34a336n1

theorem row34a334n3 : Block 34 334 3 :=
  @merge 34 334 1 2 row34a334n1 row34a335n2

theorem s34a337u11 : After 34 337 11 22 :=
  after_end 337 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a337u11)

theorem s34a337u5 : After 34 337 5 28 :=
  after_step 337 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a337u5) s34a337u11

theorem s34a337u0 : After 34 337 0 33 :=
  after_step 337 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a337u0) s34a337u5

theorem row34a337n1 : Block 34 337 1 :=
  after_row 337 33 (by decide) s34a337u0

theorem s34a338u11 : After 34 338 11 22 :=
  after_end 338 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a338u11)

theorem s34a338u5 : After 34 338 5 28 :=
  after_step 338 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a338u5) s34a338u11

theorem s34a338u0 : After 34 338 0 33 :=
  after_step 338 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a338u0) s34a338u5

theorem row34a338n1 : Block 34 338 1 :=
  after_row 338 33 (by decide) s34a338u0

theorem s34a339u11 : After 34 339 11 22 :=
  after_end 339 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a339u11)

theorem s34a339u5 : After 34 339 5 28 :=
  after_step 339 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a339u5) s34a339u11

theorem s34a339u0 : After 34 339 0 33 :=
  after_step 339 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a339u0) s34a339u5

theorem row34a339n1 : Block 34 339 1 :=
  after_row 339 33 (by decide) s34a339u0

theorem row34a338n2 : Block 34 338 2 :=
  @merge 34 338 1 1 row34a338n1 row34a339n1

theorem row34a337n3 : Block 34 337 3 :=
  @merge 34 337 1 2 row34a337n1 row34a338n2

theorem row34a334n6 : Block 34 334 6 :=
  @merge 34 334 3 3 row34a334n3 row34a337n3

theorem s34a340u11 : After 34 340 11 22 :=
  after_end 340 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a340u11)

theorem s34a340u5 : After 34 340 5 28 :=
  after_step 340 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a340u5) s34a340u11

theorem s34a340u0 : After 34 340 0 33 :=
  after_step 340 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a340u0) s34a340u5

theorem row34a340n1 : Block 34 340 1 :=
  after_row 340 33 (by decide) s34a340u0

theorem s34a341u11 : After 34 341 11 22 :=
  after_end 341 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a341u11)

theorem s34a341u5 : After 34 341 5 28 :=
  after_step 341 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a341u5) s34a341u11

theorem s34a341u0 : After 34 341 0 33 :=
  after_step 341 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a341u0) s34a341u5

theorem row34a341n1 : Block 34 341 1 :=
  after_row 341 33 (by decide) s34a341u0

theorem s34a342u11 : After 34 342 11 22 :=
  after_end 342 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a342u11)

theorem s34a342u5 : After 34 342 5 28 :=
  after_step 342 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a342u5) s34a342u11

theorem s34a342u0 : After 34 342 0 33 :=
  after_step 342 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a342u0) s34a342u5

theorem row34a342n1 : Block 34 342 1 :=
  after_row 342 33 (by decide) s34a342u0

theorem row34a341n2 : Block 34 341 2 :=
  @merge 34 341 1 1 row34a341n1 row34a342n1

theorem row34a340n3 : Block 34 340 3 :=
  @merge 34 340 1 2 row34a340n1 row34a341n2

theorem s34a343u11 : After 34 343 11 22 :=
  after_end 343 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a343u11)

theorem s34a343u5 : After 34 343 5 28 :=
  after_step 343 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a343u5) s34a343u11

theorem s34a343u0 : After 34 343 0 33 :=
  after_step 343 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a343u0) s34a343u5

theorem row34a343n1 : Block 34 343 1 :=
  after_row 343 33 (by decide) s34a343u0

theorem s34a344u11 : After 34 344 11 22 :=
  after_end 344 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a344u11)

theorem s34a344u5 : After 34 344 5 28 :=
  after_step 344 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a344u5) s34a344u11

theorem s34a344u0 : After 34 344 0 33 :=
  after_step 344 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a344u0) s34a344u5

theorem row34a344n1 : Block 34 344 1 :=
  after_row 344 33 (by decide) s34a344u0

theorem s34a345u11 : After 34 345 11 22 :=
  after_end 345 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a345u11)

theorem s34a345u5 : After 34 345 5 28 :=
  after_step 345 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a345u5) s34a345u11

theorem s34a345u0 : After 34 345 0 33 :=
  after_step 345 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a345u0) s34a345u5

theorem row34a345n1 : Block 34 345 1 :=
  after_row 345 33 (by decide) s34a345u0

theorem row34a344n2 : Block 34 344 2 :=
  @merge 34 344 1 1 row34a344n1 row34a345n1

theorem row34a343n3 : Block 34 343 3 :=
  @merge 34 343 1 2 row34a343n1 row34a344n2

theorem row34a340n6 : Block 34 340 6 :=
  @merge 34 340 3 3 row34a340n3 row34a343n3

theorem row34a334n12 : Block 34 334 12 :=
  @merge 34 334 6 6 row34a334n6 row34a340n6

theorem s34a346u11 : After 34 346 11 22 :=
  after_end 346 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a346u11)

theorem s34a346u5 : After 34 346 5 28 :=
  after_step 346 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a346u5) s34a346u11

theorem s34a346u0 : After 34 346 0 33 :=
  after_step 346 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a346u0) s34a346u5

theorem row34a346n1 : Block 34 346 1 :=
  after_row 346 33 (by decide) s34a346u0

theorem s34a347u11 : After 34 347 11 22 :=
  after_end 347 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a347u11)

theorem s34a347u5 : After 34 347 5 28 :=
  after_step 347 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a347u5) s34a347u11

theorem s34a347u0 : After 34 347 0 33 :=
  after_step 347 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a347u0) s34a347u5

theorem row34a347n1 : Block 34 347 1 :=
  after_row 347 33 (by decide) s34a347u0

theorem s34a348u11 : After 34 348 11 22 :=
  after_end 348 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a348u11)

theorem s34a348u5 : After 34 348 5 28 :=
  after_step 348 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a348u5) s34a348u11

theorem s34a348u0 : After 34 348 0 33 :=
  after_step 348 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a348u0) s34a348u5

theorem row34a348n1 : Block 34 348 1 :=
  after_row 348 33 (by decide) s34a348u0

theorem row34a347n2 : Block 34 347 2 :=
  @merge 34 347 1 1 row34a347n1 row34a348n1

theorem row34a346n3 : Block 34 346 3 :=
  @merge 34 346 1 2 row34a346n1 row34a347n2

theorem s34a349u11 : After 34 349 11 22 :=
  after_end 349 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a349u11)

theorem s34a349u5 : After 34 349 5 28 :=
  after_step 349 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a349u5) s34a349u11

theorem s34a349u0 : After 34 349 0 33 :=
  after_step 349 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a349u0) s34a349u5

theorem row34a349n1 : Block 34 349 1 :=
  after_row 349 33 (by decide) s34a349u0

theorem s34a350u11 : After 34 350 11 22 :=
  after_end 350 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a350u11)

theorem s34a350u5 : After 34 350 5 28 :=
  after_step 350 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a350u5) s34a350u11

theorem s34a350u0 : After 34 350 0 33 :=
  after_step 350 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a350u0) s34a350u5

theorem row34a350n1 : Block 34 350 1 :=
  after_row 350 33 (by decide) s34a350u0

theorem s34a351u11 : After 34 351 11 22 :=
  after_end 351 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a351u11)

theorem s34a351u5 : After 34 351 5 28 :=
  after_step 351 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a351u5) s34a351u11

theorem s34a351u0 : After 34 351 0 33 :=
  after_step 351 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a351u0) s34a351u5

theorem row34a351n1 : Block 34 351 1 :=
  after_row 351 33 (by decide) s34a351u0

theorem row34a350n2 : Block 34 350 2 :=
  @merge 34 350 1 1 row34a350n1 row34a351n1

theorem row34a349n3 : Block 34 349 3 :=
  @merge 34 349 1 2 row34a349n1 row34a350n2

theorem row34a346n6 : Block 34 346 6 :=
  @merge 34 346 3 3 row34a346n3 row34a349n3

theorem s34a352u11 : After 34 352 11 22 :=
  after_end 352 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a352u11)

theorem s34a352u5 : After 34 352 5 28 :=
  after_step 352 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a352u5) s34a352u11

theorem s34a352u0 : After 34 352 0 33 :=
  after_step 352 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a352u0) s34a352u5

theorem row34a352n1 : Block 34 352 1 :=
  after_row 352 33 (by decide) s34a352u0

theorem s34a353u11 : After 34 353 11 22 :=
  after_end 353 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a353u11)

theorem s34a353u5 : After 34 353 5 28 :=
  after_step 353 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a353u5) s34a353u11

theorem s34a353u0 : After 34 353 0 33 :=
  after_step 353 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a353u0) s34a353u5

theorem row34a353n1 : Block 34 353 1 :=
  after_row 353 33 (by decide) s34a353u0

theorem s34a354u11 : After 34 354 11 22 :=
  after_end 354 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a354u11)

theorem s34a354u5 : After 34 354 5 28 :=
  after_step 354 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a354u5) s34a354u11

theorem s34a354u0 : After 34 354 0 33 :=
  after_step 354 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a354u0) s34a354u5

theorem row34a354n1 : Block 34 354 1 :=
  after_row 354 33 (by decide) s34a354u0

theorem row34a353n2 : Block 34 353 2 :=
  @merge 34 353 1 1 row34a353n1 row34a354n1

theorem row34a352n3 : Block 34 352 3 :=
  @merge 34 352 1 2 row34a352n1 row34a353n2

theorem s34a355u11 : After 34 355 11 22 :=
  after_end 355 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a355u11)

theorem s34a355u5 : After 34 355 5 28 :=
  after_step 355 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a355u5) s34a355u11

theorem s34a355u0 : After 34 355 0 33 :=
  after_step 355 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a355u0) s34a355u5

theorem row34a355n1 : Block 34 355 1 :=
  after_row 355 33 (by decide) s34a355u0

theorem s34a356u11 : After 34 356 11 22 :=
  after_end 356 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a356u11)

theorem s34a356u5 : After 34 356 5 28 :=
  after_step 356 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a356u5) s34a356u11

theorem s34a356u0 : After 34 356 0 33 :=
  after_step 356 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a356u0) s34a356u5

theorem row34a356n1 : Block 34 356 1 :=
  after_row 356 33 (by decide) s34a356u0

theorem s34a357u11 : After 34 357 11 22 :=
  after_end 357 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a357u11)

theorem s34a357u5 : After 34 357 5 28 :=
  after_step 357 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a357u5) s34a357u11

theorem s34a357u0 : After 34 357 0 33 :=
  after_step 357 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a357u0) s34a357u5

theorem row34a357n1 : Block 34 357 1 :=
  after_row 357 33 (by decide) s34a357u0

theorem row34a356n2 : Block 34 356 2 :=
  @merge 34 356 1 1 row34a356n1 row34a357n1

theorem row34a355n3 : Block 34 355 3 :=
  @merge 34 355 1 2 row34a355n1 row34a356n2

theorem row34a352n6 : Block 34 352 6 :=
  @merge 34 352 3 3 row34a352n3 row34a355n3

theorem row34a346n12 : Block 34 346 12 :=
  @merge 34 346 6 6 row34a346n6 row34a352n6

theorem row34a334n24 : Block 34 334 24 :=
  @merge 34 334 12 12 row34a334n12 row34a346n12

theorem s34a358u11 : After 34 358 11 22 :=
  after_end 358 11 22 (by decide) (by decide) (Light.liftFew Light.cs34a358u11)

theorem s34a358u5 : After 34 358 5 28 :=
  after_step 358 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a358u5) s34a358u11

theorem s34a358u0 : After 34 358 0 33 :=
  after_step 358 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a358u0) s34a358u5

theorem row34a358n1 : Block 34 358 1 :=
  after_row 358 33 (by decide) s34a358u0

theorem s34a359u19 : After 34 359 19 14 :=
  after_end 359 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a359u19)

theorem s34a359u11 : After 34 359 11 22 :=
  after_step 359 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a359u11) s34a359u19

theorem s34a359u5 : After 34 359 5 28 :=
  after_step 359 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a359u5) s34a359u11

theorem s34a359u0 : After 34 359 0 33 :=
  after_step 359 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a359u0) s34a359u5

theorem row34a359n1 : Block 34 359 1 :=
  after_row 359 33 (by decide) s34a359u0

theorem s34a360u19 : After 34 360 19 14 :=
  after_end 360 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a360u19)

theorem s34a360u11 : After 34 360 11 22 :=
  after_step 360 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a360u11) s34a360u19

theorem s34a360u5 : After 34 360 5 28 :=
  after_step 360 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a360u5) s34a360u11

theorem s34a360u0 : After 34 360 0 33 :=
  after_step 360 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a360u0) s34a360u5

theorem row34a360n1 : Block 34 360 1 :=
  after_row 360 33 (by decide) s34a360u0

theorem row34a359n2 : Block 34 359 2 :=
  @merge 34 359 1 1 row34a359n1 row34a360n1

theorem row34a358n3 : Block 34 358 3 :=
  @merge 34 358 1 2 row34a358n1 row34a359n2

theorem s34a361u19 : After 34 361 19 14 :=
  after_end 361 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a361u19)

theorem s34a361u11 : After 34 361 11 22 :=
  after_step 361 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a361u11) s34a361u19

theorem s34a361u5 : After 34 361 5 28 :=
  after_step 361 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a361u5) s34a361u11

theorem s34a361u0 : After 34 361 0 33 :=
  after_step 361 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a361u0) s34a361u5

theorem row34a361n1 : Block 34 361 1 :=
  after_row 361 33 (by decide) s34a361u0

theorem s34a362u19 : After 34 362 19 14 :=
  after_end 362 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a362u19)

theorem s34a362u11 : After 34 362 11 22 :=
  after_step 362 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a362u11) s34a362u19

theorem s34a362u5 : After 34 362 5 28 :=
  after_step 362 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a362u5) s34a362u11

theorem s34a362u0 : After 34 362 0 33 :=
  after_step 362 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a362u0) s34a362u5

theorem row34a362n1 : Block 34 362 1 :=
  after_row 362 33 (by decide) s34a362u0

theorem s34a363u19 : After 34 363 19 14 :=
  after_end 363 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a363u19)

theorem s34a363u11 : After 34 363 11 22 :=
  after_step 363 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a363u11) s34a363u19

theorem s34a363u5 : After 34 363 5 28 :=
  after_step 363 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a363u5) s34a363u11

theorem s34a363u0 : After 34 363 0 33 :=
  after_step 363 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a363u0) s34a363u5

theorem row34a363n1 : Block 34 363 1 :=
  after_row 363 33 (by decide) s34a363u0

theorem row34a362n2 : Block 34 362 2 :=
  @merge 34 362 1 1 row34a362n1 row34a363n1

theorem row34a361n3 : Block 34 361 3 :=
  @merge 34 361 1 2 row34a361n1 row34a362n2

theorem row34a358n6 : Block 34 358 6 :=
  @merge 34 358 3 3 row34a358n3 row34a361n3

theorem s34a364u19 : After 34 364 19 14 :=
  after_end 364 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a364u19)

theorem s34a364u11 : After 34 364 11 22 :=
  after_step 364 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a364u11) s34a364u19

theorem s34a364u5 : After 34 364 5 28 :=
  after_step 364 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a364u5) s34a364u11

theorem s34a364u0 : After 34 364 0 33 :=
  after_step 364 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a364u0) s34a364u5

theorem row34a364n1 : Block 34 364 1 :=
  after_row 364 33 (by decide) s34a364u0

theorem s34a365u19 : After 34 365 19 14 :=
  after_end 365 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a365u19)

theorem s34a365u11 : After 34 365 11 22 :=
  after_step 365 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a365u11) s34a365u19

theorem s34a365u5 : After 34 365 5 28 :=
  after_step 365 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a365u5) s34a365u11

theorem s34a365u0 : After 34 365 0 33 :=
  after_step 365 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a365u0) s34a365u5

theorem row34a365n1 : Block 34 365 1 :=
  after_row 365 33 (by decide) s34a365u0

theorem s34a366u19 : After 34 366 19 14 :=
  after_end 366 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a366u19)

theorem s34a366u11 : After 34 366 11 22 :=
  after_step 366 11 14 7 (by decide) (by decide) (Light.liftEarly Light.cs34a366u11) s34a366u19

theorem s34a366u5 : After 34 366 5 28 :=
  after_step 366 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a366u5) s34a366u11

theorem s34a366u0 : After 34 366 0 33 :=
  after_step 366 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a366u0) s34a366u5

theorem row34a366n1 : Block 34 366 1 :=
  after_row 366 33 (by decide) s34a366u0

theorem row34a365n2 : Block 34 365 2 :=
  @merge 34 365 1 1 row34a365n1 row34a366n1

theorem row34a364n3 : Block 34 364 3 :=
  @merge 34 364 1 2 row34a364n1 row34a365n2

theorem s34a367u18 : After 34 367 18 15 :=
  after_end 367 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a367u18)

theorem s34a367u11 : After 34 367 11 22 :=
  after_step 367 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a367u11) s34a367u18

theorem s34a367u5 : After 34 367 5 28 :=
  after_step 367 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a367u5) s34a367u11

theorem s34a367u0 : After 34 367 0 33 :=
  after_step 367 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a367u0) s34a367u5

theorem row34a367n1 : Block 34 367 1 :=
  after_row 367 33 (by decide) s34a367u0

theorem s34a368u18 : After 34 368 18 15 :=
  after_end 368 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a368u18)

theorem s34a368u11 : After 34 368 11 22 :=
  after_step 368 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a368u11) s34a368u18

theorem s34a368u5 : After 34 368 5 28 :=
  after_step 368 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a368u5) s34a368u11

theorem s34a368u0 : After 34 368 0 33 :=
  after_step 368 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a368u0) s34a368u5

theorem row34a368n1 : Block 34 368 1 :=
  after_row 368 33 (by decide) s34a368u0

theorem s34a369u18 : After 34 369 18 15 :=
  after_end 369 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a369u18)

theorem s34a369u11 : After 34 369 11 22 :=
  after_step 369 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a369u11) s34a369u18

theorem s34a369u5 : After 34 369 5 28 :=
  after_step 369 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a369u5) s34a369u11

theorem s34a369u0 : After 34 369 0 33 :=
  after_step 369 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a369u0) s34a369u5

theorem row34a369n1 : Block 34 369 1 :=
  after_row 369 33 (by decide) s34a369u0

theorem row34a368n2 : Block 34 368 2 :=
  @merge 34 368 1 1 row34a368n1 row34a369n1

theorem row34a367n3 : Block 34 367 3 :=
  @merge 34 367 1 2 row34a367n1 row34a368n2

theorem row34a364n6 : Block 34 364 6 :=
  @merge 34 364 3 3 row34a364n3 row34a367n3

theorem row34a358n12 : Block 34 358 12 :=
  @merge 34 358 6 6 row34a358n6 row34a364n6

theorem s34a370u18 : After 34 370 18 15 :=
  after_end 370 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a370u18)

theorem s34a370u11 : After 34 370 11 22 :=
  after_step 370 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a370u11) s34a370u18

theorem s34a370u5 : After 34 370 5 28 :=
  after_step 370 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a370u5) s34a370u11

theorem s34a370u0 : After 34 370 0 33 :=
  after_step 370 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a370u0) s34a370u5

theorem row34a370n1 : Block 34 370 1 :=
  after_row 370 33 (by decide) s34a370u0

theorem s34a371u18 : After 34 371 18 15 :=
  after_end 371 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a371u18)

theorem s34a371u11 : After 34 371 11 22 :=
  after_step 371 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a371u11) s34a371u18

theorem s34a371u5 : After 34 371 5 28 :=
  after_step 371 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a371u5) s34a371u11

theorem s34a371u0 : After 34 371 0 33 :=
  after_step 371 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a371u0) s34a371u5

theorem row34a371n1 : Block 34 371 1 :=
  after_row 371 33 (by decide) s34a371u0

theorem s34a372u18 : After 34 372 18 15 :=
  after_end 372 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a372u18)

theorem s34a372u11 : After 34 372 11 22 :=
  after_step 372 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a372u11) s34a372u18

theorem s34a372u5 : After 34 372 5 28 :=
  after_step 372 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a372u5) s34a372u11

theorem s34a372u0 : After 34 372 0 33 :=
  after_step 372 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a372u0) s34a372u5

theorem row34a372n1 : Block 34 372 1 :=
  after_row 372 33 (by decide) s34a372u0

theorem row34a371n2 : Block 34 371 2 :=
  @merge 34 371 1 1 row34a371n1 row34a372n1

theorem row34a370n3 : Block 34 370 3 :=
  @merge 34 370 1 2 row34a370n1 row34a371n2

theorem s34a373u18 : After 34 373 18 15 :=
  after_end 373 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a373u18)

theorem s34a373u11 : After 34 373 11 22 :=
  after_step 373 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a373u11) s34a373u18

theorem s34a373u5 : After 34 373 5 28 :=
  after_step 373 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a373u5) s34a373u11

theorem s34a373u0 : After 34 373 0 33 :=
  after_step 373 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a373u0) s34a373u5

theorem row34a373n1 : Block 34 373 1 :=
  after_row 373 33 (by decide) s34a373u0

theorem s34a374u18 : After 34 374 18 15 :=
  after_end 374 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a374u18)

theorem s34a374u11 : After 34 374 11 22 :=
  after_step 374 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a374u11) s34a374u18

theorem s34a374u5 : After 34 374 5 28 :=
  after_step 374 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a374u5) s34a374u11

theorem s34a374u0 : After 34 374 0 33 :=
  after_step 374 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a374u0) s34a374u5

theorem row34a374n1 : Block 34 374 1 :=
  after_row 374 33 (by decide) s34a374u0

theorem s34a375u18 : After 34 375 18 15 :=
  after_end 375 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a375u18)

theorem s34a375u11 : After 34 375 11 22 :=
  after_step 375 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a375u11) s34a375u18

theorem s34a375u5 : After 34 375 5 28 :=
  after_step 375 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a375u5) s34a375u11

theorem s34a375u0 : After 34 375 0 33 :=
  after_step 375 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a375u0) s34a375u5

theorem row34a375n1 : Block 34 375 1 :=
  after_row 375 33 (by decide) s34a375u0

theorem row34a374n2 : Block 34 374 2 :=
  @merge 34 374 1 1 row34a374n1 row34a375n1

theorem row34a373n3 : Block 34 373 3 :=
  @merge 34 373 1 2 row34a373n1 row34a374n2

theorem row34a370n6 : Block 34 370 6 :=
  @merge 34 370 3 3 row34a370n3 row34a373n3

theorem s34a376u18 : After 34 376 18 15 :=
  after_end 376 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a376u18)

theorem s34a376u11 : After 34 376 11 22 :=
  after_step 376 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a376u11) s34a376u18

theorem s34a376u5 : After 34 376 5 28 :=
  after_step 376 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a376u5) s34a376u11

theorem s34a376u0 : After 34 376 0 33 :=
  after_step 376 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a376u0) s34a376u5

theorem row34a376n1 : Block 34 376 1 :=
  after_row 376 33 (by decide) s34a376u0

theorem s34a377u18 : After 34 377 18 15 :=
  after_end 377 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a377u18)

theorem s34a377u11 : After 34 377 11 22 :=
  after_step 377 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a377u11) s34a377u18

theorem s34a377u5 : After 34 377 5 28 :=
  after_step 377 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a377u5) s34a377u11

theorem s34a377u0 : After 34 377 0 33 :=
  after_step 377 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a377u0) s34a377u5

theorem row34a377n1 : Block 34 377 1 :=
  after_row 377 33 (by decide) s34a377u0

theorem s34a378u18 : After 34 378 18 15 :=
  after_end 378 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a378u18)

theorem s34a378u11 : After 34 378 11 22 :=
  after_step 378 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a378u11) s34a378u18

theorem s34a378u5 : After 34 378 5 28 :=
  after_step 378 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a378u5) s34a378u11

theorem s34a378u0 : After 34 378 0 33 :=
  after_step 378 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a378u0) s34a378u5

theorem row34a378n1 : Block 34 378 1 :=
  after_row 378 33 (by decide) s34a378u0

theorem row34a377n2 : Block 34 377 2 :=
  @merge 34 377 1 1 row34a377n1 row34a378n1

theorem row34a376n3 : Block 34 376 3 :=
  @merge 34 376 1 2 row34a376n1 row34a377n2

theorem s34a379u18 : After 34 379 18 15 :=
  after_end 379 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a379u18)

theorem s34a379u11 : After 34 379 11 22 :=
  after_step 379 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a379u11) s34a379u18

theorem s34a379u5 : After 34 379 5 28 :=
  after_step 379 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a379u5) s34a379u11

theorem s34a379u0 : After 34 379 0 33 :=
  after_step 379 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a379u0) s34a379u5

theorem row34a379n1 : Block 34 379 1 :=
  after_row 379 33 (by decide) s34a379u0

theorem s34a380u18 : After 34 380 18 15 :=
  after_end 380 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a380u18)

theorem s34a380u11 : After 34 380 11 22 :=
  after_step 380 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a380u11) s34a380u18

theorem s34a380u5 : After 34 380 5 28 :=
  after_step 380 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a380u5) s34a380u11

theorem s34a380u0 : After 34 380 0 33 :=
  after_step 380 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a380u0) s34a380u5

theorem row34a380n1 : Block 34 380 1 :=
  after_row 380 33 (by decide) s34a380u0

theorem s34a381u18 : After 34 381 18 15 :=
  after_end 381 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a381u18)

theorem s34a381u11 : After 34 381 11 22 :=
  after_step 381 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a381u11) s34a381u18

theorem s34a381u5 : After 34 381 5 28 :=
  after_step 381 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a381u5) s34a381u11

theorem s34a381u0 : After 34 381 0 33 :=
  after_step 381 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a381u0) s34a381u5

theorem row34a381n1 : Block 34 381 1 :=
  after_row 381 33 (by decide) s34a381u0

theorem row34a380n2 : Block 34 380 2 :=
  @merge 34 380 1 1 row34a380n1 row34a381n1

theorem row34a379n3 : Block 34 379 3 :=
  @merge 34 379 1 2 row34a379n1 row34a380n2

theorem row34a376n6 : Block 34 376 6 :=
  @merge 34 376 3 3 row34a376n3 row34a379n3

theorem row34a370n12 : Block 34 370 12 :=
  @merge 34 370 6 6 row34a370n6 row34a376n6

theorem row34a358n24 : Block 34 358 24 :=
  @merge 34 358 12 12 row34a358n12 row34a370n12

theorem s34a382u18 : After 34 382 18 15 :=
  after_end 382 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a382u18)

theorem s34a382u11 : After 34 382 11 22 :=
  after_step 382 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a382u11) s34a382u18

theorem s34a382u5 : After 34 382 5 28 :=
  after_step 382 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a382u5) s34a382u11

theorem s34a382u0 : After 34 382 0 33 :=
  after_step 382 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a382u0) s34a382u5

theorem row34a382n1 : Block 34 382 1 :=
  after_row 382 33 (by decide) s34a382u0

theorem s34a383u18 : After 34 383 18 15 :=
  after_end 383 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a383u18)

theorem s34a383u11 : After 34 383 11 22 :=
  after_step 383 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a383u11) s34a383u18

theorem s34a383u5 : After 34 383 5 28 :=
  after_step 383 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a383u5) s34a383u11

theorem s34a383u0 : After 34 383 0 33 :=
  after_step 383 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a383u0) s34a383u5

theorem row34a383n1 : Block 34 383 1 :=
  after_row 383 33 (by decide) s34a383u0

theorem s34a384u18 : After 34 384 18 15 :=
  after_end 384 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a384u18)

theorem s34a384u11 : After 34 384 11 22 :=
  after_step 384 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a384u11) s34a384u18

theorem s34a384u5 : After 34 384 5 28 :=
  after_step 384 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a384u5) s34a384u11

theorem s34a384u0 : After 34 384 0 33 :=
  after_step 384 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a384u0) s34a384u5

theorem row34a384n1 : Block 34 384 1 :=
  after_row 384 33 (by decide) s34a384u0

theorem row34a383n2 : Block 34 383 2 :=
  @merge 34 383 1 1 row34a383n1 row34a384n1

theorem row34a382n3 : Block 34 382 3 :=
  @merge 34 382 1 2 row34a382n1 row34a383n2

theorem s34a385u18 : After 34 385 18 15 :=
  after_end 385 18 15 (by decide) (by decide) (Light.liftFew Light.cs34a385u18)

theorem s34a385u11 : After 34 385 11 22 :=
  after_step 385 11 15 6 (by decide) (by decide) (Light.liftEarly Light.cs34a385u11) s34a385u18

theorem s34a385u5 : After 34 385 5 28 :=
  after_step 385 5 22 5 (by decide) (by decide) (Light.liftEarly Light.cs34a385u5) s34a385u11

theorem s34a385u0 : After 34 385 0 33 :=
  after_step 385 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a385u0) s34a385u5

theorem row34a385n1 : Block 34 385 1 :=
  after_row 385 33 (by decide) s34a385u0

theorem s34a386u17 : After 34 386 17 16 :=
  after_end 386 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a386u17)

theorem s34a386u10 : After 34 386 10 23 :=
  after_step 386 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a386u10) s34a386u17

theorem s34a386u5 : After 34 386 5 28 :=
  after_step 386 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a386u5) s34a386u10

theorem s34a386u0 : After 34 386 0 33 :=
  after_step 386 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a386u0) s34a386u5

theorem row34a386n1 : Block 34 386 1 :=
  after_row 386 33 (by decide) s34a386u0

theorem s34a387u17 : After 34 387 17 16 :=
  after_end 387 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a387u17)

theorem s34a387u10 : After 34 387 10 23 :=
  after_step 387 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a387u10) s34a387u17

theorem s34a387u5 : After 34 387 5 28 :=
  after_step 387 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a387u5) s34a387u10

theorem s34a387u0 : After 34 387 0 33 :=
  after_step 387 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a387u0) s34a387u5

theorem row34a387n1 : Block 34 387 1 :=
  after_row 387 33 (by decide) s34a387u0

theorem row34a386n2 : Block 34 386 2 :=
  @merge 34 386 1 1 row34a386n1 row34a387n1

theorem row34a385n3 : Block 34 385 3 :=
  @merge 34 385 1 2 row34a385n1 row34a386n2

theorem row34a382n6 : Block 34 382 6 :=
  @merge 34 382 3 3 row34a382n3 row34a385n3

theorem s34a388u17 : After 34 388 17 16 :=
  after_end 388 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a388u17)

theorem s34a388u10 : After 34 388 10 23 :=
  after_step 388 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a388u10) s34a388u17

theorem s34a388u5 : After 34 388 5 28 :=
  after_step 388 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a388u5) s34a388u10

theorem s34a388u0 : After 34 388 0 33 :=
  after_step 388 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a388u0) s34a388u5

theorem row34a388n1 : Block 34 388 1 :=
  after_row 388 33 (by decide) s34a388u0

theorem s34a389u17 : After 34 389 17 16 :=
  after_end 389 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a389u17)

theorem s34a389u10 : After 34 389 10 23 :=
  after_step 389 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a389u10) s34a389u17

theorem s34a389u5 : After 34 389 5 28 :=
  after_step 389 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a389u5) s34a389u10

theorem s34a389u0 : After 34 389 0 33 :=
  after_step 389 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a389u0) s34a389u5

theorem row34a389n1 : Block 34 389 1 :=
  after_row 389 33 (by decide) s34a389u0

theorem s34a390u17 : After 34 390 17 16 :=
  after_end 390 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a390u17)

theorem s34a390u10 : After 34 390 10 23 :=
  after_step 390 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a390u10) s34a390u17

theorem s34a390u5 : After 34 390 5 28 :=
  after_step 390 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a390u5) s34a390u10

theorem s34a390u0 : After 34 390 0 33 :=
  after_step 390 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a390u0) s34a390u5

theorem row34a390n1 : Block 34 390 1 :=
  after_row 390 33 (by decide) s34a390u0

theorem row34a389n2 : Block 34 389 2 :=
  @merge 34 389 1 1 row34a389n1 row34a390n1

theorem row34a388n3 : Block 34 388 3 :=
  @merge 34 388 1 2 row34a388n1 row34a389n2

theorem s34a391u17 : After 34 391 17 16 :=
  after_end 391 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a391u17)

theorem s34a391u10 : After 34 391 10 23 :=
  after_step 391 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a391u10) s34a391u17

theorem s34a391u5 : After 34 391 5 28 :=
  after_step 391 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a391u5) s34a391u10

theorem s34a391u0 : After 34 391 0 33 :=
  after_step 391 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a391u0) s34a391u5

theorem row34a391n1 : Block 34 391 1 :=
  after_row 391 33 (by decide) s34a391u0

theorem s34a392u17 : After 34 392 17 16 :=
  after_end 392 17 16 (by decide) (by decide) (Light.liftFew Light.cs34a392u17)

theorem s34a392u10 : After 34 392 10 23 :=
  after_step 392 10 16 6 (by decide) (by decide) (Light.liftEarly Light.cs34a392u10) s34a392u17

theorem s34a392u5 : After 34 392 5 28 :=
  after_step 392 5 23 4 (by decide) (by decide) (Light.liftEarly Light.cs34a392u5) s34a392u10

theorem s34a392u0 : After 34 392 0 33 :=
  after_step 392 0 28 4 (by decide) (by decide) (Light.liftEarly Light.cs34a392u0) s34a392u5

theorem row34a392n1 : Block 34 392 1 :=
  after_row 392 33 (by decide) s34a392u0

theorem s34a393u15 : After 34 393 15 18 :=
  after_end 393 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a393u15)

theorem s34a393u9 : After 34 393 9 24 :=
  after_step 393 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a393u9) s34a393u15

theorem s34a393u4 : After 34 393 4 29 :=
  after_step 393 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a393u4) s34a393u9

theorem s34a393u0 : After 34 393 0 33 :=
  after_step 393 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a393u0) s34a393u4

theorem row34a393n1 : Block 34 393 1 :=
  after_row 393 33 (by decide) s34a393u0

theorem row34a392n2 : Block 34 392 2 :=
  @merge 34 392 1 1 row34a392n1 row34a393n1

theorem row34a391n3 : Block 34 391 3 :=
  @merge 34 391 1 2 row34a391n1 row34a392n2

theorem row34a388n6 : Block 34 388 6 :=
  @merge 34 388 3 3 row34a388n3 row34a391n3

theorem row34a382n12 : Block 34 382 12 :=
  @merge 34 382 6 6 row34a382n6 row34a388n6

theorem s34a394u15 : After 34 394 15 18 :=
  after_end 394 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a394u15)

theorem s34a394u9 : After 34 394 9 24 :=
  after_step 394 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a394u9) s34a394u15

theorem s34a394u4 : After 34 394 4 29 :=
  after_step 394 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a394u4) s34a394u9

theorem s34a394u0 : After 34 394 0 33 :=
  after_step 394 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a394u0) s34a394u4

theorem row34a394n1 : Block 34 394 1 :=
  after_row 394 33 (by decide) s34a394u0

theorem s34a395u15 : After 34 395 15 18 :=
  after_end 395 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a395u15)

theorem s34a395u9 : After 34 395 9 24 :=
  after_step 395 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a395u9) s34a395u15

theorem s34a395u4 : After 34 395 4 29 :=
  after_step 395 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a395u4) s34a395u9

theorem s34a395u0 : After 34 395 0 33 :=
  after_step 395 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a395u0) s34a395u4

theorem row34a395n1 : Block 34 395 1 :=
  after_row 395 33 (by decide) s34a395u0

theorem s34a396u15 : After 34 396 15 18 :=
  after_end 396 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a396u15)

theorem s34a396u9 : After 34 396 9 24 :=
  after_step 396 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a396u9) s34a396u15

theorem s34a396u4 : After 34 396 4 29 :=
  after_step 396 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a396u4) s34a396u9

theorem s34a396u0 : After 34 396 0 33 :=
  after_step 396 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a396u0) s34a396u4

theorem row34a396n1 : Block 34 396 1 :=
  after_row 396 33 (by decide) s34a396u0

theorem row34a395n2 : Block 34 395 2 :=
  @merge 34 395 1 1 row34a395n1 row34a396n1

theorem row34a394n3 : Block 34 394 3 :=
  @merge 34 394 1 2 row34a394n1 row34a395n2

theorem s34a397u15 : After 34 397 15 18 :=
  after_end 397 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a397u15)

theorem s34a397u9 : After 34 397 9 24 :=
  after_step 397 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a397u9) s34a397u15

theorem s34a397u4 : After 34 397 4 29 :=
  after_step 397 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a397u4) s34a397u9

theorem s34a397u0 : After 34 397 0 33 :=
  after_step 397 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a397u0) s34a397u4

theorem row34a397n1 : Block 34 397 1 :=
  after_row 397 33 (by decide) s34a397u0

theorem s34a398u15 : After 34 398 15 18 :=
  after_end 398 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a398u15)

theorem s34a398u9 : After 34 398 9 24 :=
  after_step 398 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a398u9) s34a398u15

theorem s34a398u4 : After 34 398 4 29 :=
  after_step 398 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a398u4) s34a398u9

theorem s34a398u0 : After 34 398 0 33 :=
  after_step 398 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a398u0) s34a398u4

theorem row34a398n1 : Block 34 398 1 :=
  after_row 398 33 (by decide) s34a398u0

theorem s34a399u15 : After 34 399 15 18 :=
  after_end 399 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a399u15)

theorem s34a399u9 : After 34 399 9 24 :=
  after_step 399 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a399u9) s34a399u15

theorem s34a399u4 : After 34 399 4 29 :=
  after_step 399 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a399u4) s34a399u9

theorem s34a399u0 : After 34 399 0 33 :=
  after_step 399 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a399u0) s34a399u4

theorem row34a399n1 : Block 34 399 1 :=
  after_row 399 33 (by decide) s34a399u0

theorem row34a398n2 : Block 34 398 2 :=
  @merge 34 398 1 1 row34a398n1 row34a399n1

theorem row34a397n3 : Block 34 397 3 :=
  @merge 34 397 1 2 row34a397n1 row34a398n2

theorem row34a394n6 : Block 34 394 6 :=
  @merge 34 394 3 3 row34a394n3 row34a397n3

theorem s34a400u15 : After 34 400 15 18 :=
  after_end 400 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a400u15)

theorem s34a400u9 : After 34 400 9 24 :=
  after_step 400 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a400u9) s34a400u15

theorem s34a400u4 : After 34 400 4 29 :=
  after_step 400 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a400u4) s34a400u9

theorem s34a400u0 : After 34 400 0 33 :=
  after_step 400 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a400u0) s34a400u4

theorem row34a400n1 : Block 34 400 1 :=
  after_row 400 33 (by decide) s34a400u0

theorem s34a401u15 : After 34 401 15 18 :=
  after_end 401 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a401u15)

theorem s34a401u9 : After 34 401 9 24 :=
  after_step 401 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a401u9) s34a401u15

theorem s34a401u4 : After 34 401 4 29 :=
  after_step 401 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a401u4) s34a401u9

theorem s34a401u0 : After 34 401 0 33 :=
  after_step 401 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a401u0) s34a401u4

theorem row34a401n1 : Block 34 401 1 :=
  after_row 401 33 (by decide) s34a401u0

theorem s34a402u15 : After 34 402 15 18 :=
  after_end 402 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a402u15)

theorem s34a402u9 : After 34 402 9 24 :=
  after_step 402 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a402u9) s34a402u15

theorem s34a402u4 : After 34 402 4 29 :=
  after_step 402 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a402u4) s34a402u9

theorem s34a402u0 : After 34 402 0 33 :=
  after_step 402 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a402u0) s34a402u4

theorem row34a402n1 : Block 34 402 1 :=
  after_row 402 33 (by decide) s34a402u0

theorem row34a401n2 : Block 34 401 2 :=
  @merge 34 401 1 1 row34a401n1 row34a402n1

theorem row34a400n3 : Block 34 400 3 :=
  @merge 34 400 1 2 row34a400n1 row34a401n2

theorem s34a403u15 : After 34 403 15 18 :=
  after_end 403 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a403u15)

theorem s34a403u9 : After 34 403 9 24 :=
  after_step 403 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a403u9) s34a403u15

theorem s34a403u4 : After 34 403 4 29 :=
  after_step 403 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a403u4) s34a403u9

theorem s34a403u0 : After 34 403 0 33 :=
  after_step 403 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a403u0) s34a403u4

theorem row34a403n1 : Block 34 403 1 :=
  after_row 403 33 (by decide) s34a403u0

theorem s34a404u15 : After 34 404 15 18 :=
  after_end 404 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a404u15)

theorem s34a404u9 : After 34 404 9 24 :=
  after_step 404 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a404u9) s34a404u15

theorem s34a404u4 : After 34 404 4 29 :=
  after_step 404 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a404u4) s34a404u9

theorem s34a404u0 : After 34 404 0 33 :=
  after_step 404 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a404u0) s34a404u4

theorem row34a404n1 : Block 34 404 1 :=
  after_row 404 33 (by decide) s34a404u0

theorem s34a405u15 : After 34 405 15 18 :=
  after_end 405 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a405u15)

theorem s34a405u9 : After 34 405 9 24 :=
  after_step 405 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a405u9) s34a405u15

theorem s34a405u4 : After 34 405 4 29 :=
  after_step 405 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a405u4) s34a405u9

theorem s34a405u0 : After 34 405 0 33 :=
  after_step 405 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a405u0) s34a405u4

theorem row34a405n1 : Block 34 405 1 :=
  after_row 405 33 (by decide) s34a405u0

theorem row34a404n2 : Block 34 404 2 :=
  @merge 34 404 1 1 row34a404n1 row34a405n1

theorem row34a403n3 : Block 34 403 3 :=
  @merge 34 403 1 2 row34a403n1 row34a404n2

theorem row34a400n6 : Block 34 400 6 :=
  @merge 34 400 3 3 row34a400n3 row34a403n3

theorem row34a394n12 : Block 34 394 12 :=
  @merge 34 394 6 6 row34a394n6 row34a400n6

theorem row34a382n24 : Block 34 382 24 :=
  @merge 34 382 12 12 row34a382n12 row34a394n12

theorem s34a406u15 : After 34 406 15 18 :=
  after_end 406 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a406u15)

theorem s34a406u9 : After 34 406 9 24 :=
  after_step 406 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a406u9) s34a406u15

theorem s34a406u4 : After 34 406 4 29 :=
  after_step 406 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a406u4) s34a406u9

theorem s34a406u0 : After 34 406 0 33 :=
  after_step 406 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a406u0) s34a406u4

theorem row34a406n1 : Block 34 406 1 :=
  after_row 406 33 (by decide) s34a406u0

theorem s34a407u15 : After 34 407 15 18 :=
  after_end 407 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a407u15)

theorem s34a407u9 : After 34 407 9 24 :=
  after_step 407 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a407u9) s34a407u15

theorem s34a407u4 : After 34 407 4 29 :=
  after_step 407 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a407u4) s34a407u9

theorem s34a407u0 : After 34 407 0 33 :=
  after_step 407 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a407u0) s34a407u4

theorem row34a407n1 : Block 34 407 1 :=
  after_row 407 33 (by decide) s34a407u0

theorem s34a408u15 : After 34 408 15 18 :=
  after_end 408 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a408u15)

theorem s34a408u9 : After 34 408 9 24 :=
  after_step 408 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a408u9) s34a408u15

theorem s34a408u4 : After 34 408 4 29 :=
  after_step 408 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a408u4) s34a408u9

theorem s34a408u0 : After 34 408 0 33 :=
  after_step 408 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a408u0) s34a408u4

theorem row34a408n1 : Block 34 408 1 :=
  after_row 408 33 (by decide) s34a408u0

theorem row34a407n2 : Block 34 407 2 :=
  @merge 34 407 1 1 row34a407n1 row34a408n1

theorem row34a406n3 : Block 34 406 3 :=
  @merge 34 406 1 2 row34a406n1 row34a407n2

theorem s34a409u15 : After 34 409 15 18 :=
  after_end 409 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a409u15)

theorem s34a409u9 : After 34 409 9 24 :=
  after_step 409 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a409u9) s34a409u15

theorem s34a409u4 : After 34 409 4 29 :=
  after_step 409 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a409u4) s34a409u9

theorem s34a409u0 : After 34 409 0 33 :=
  after_step 409 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a409u0) s34a409u4

theorem row34a409n1 : Block 34 409 1 :=
  after_row 409 33 (by decide) s34a409u0

theorem s34a410u15 : After 34 410 15 18 :=
  after_end 410 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a410u15)

theorem s34a410u9 : After 34 410 9 24 :=
  after_step 410 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a410u9) s34a410u15

theorem s34a410u4 : After 34 410 4 29 :=
  after_step 410 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a410u4) s34a410u9

theorem s34a410u0 : After 34 410 0 33 :=
  after_step 410 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a410u0) s34a410u4

theorem row34a410n1 : Block 34 410 1 :=
  after_row 410 33 (by decide) s34a410u0

theorem s34a411u15 : After 34 411 15 18 :=
  after_end 411 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a411u15)

theorem s34a411u9 : After 34 411 9 24 :=
  after_step 411 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a411u9) s34a411u15

theorem s34a411u4 : After 34 411 4 29 :=
  after_step 411 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a411u4) s34a411u9

theorem s34a411u0 : After 34 411 0 33 :=
  after_step 411 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a411u0) s34a411u4

theorem row34a411n1 : Block 34 411 1 :=
  after_row 411 33 (by decide) s34a411u0

theorem row34a410n2 : Block 34 410 2 :=
  @merge 34 410 1 1 row34a410n1 row34a411n1

theorem row34a409n3 : Block 34 409 3 :=
  @merge 34 409 1 2 row34a409n1 row34a410n2

theorem row34a406n6 : Block 34 406 6 :=
  @merge 34 406 3 3 row34a406n3 row34a409n3

theorem s34a412u15 : After 34 412 15 18 :=
  after_end 412 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a412u15)

theorem s34a412u9 : After 34 412 9 24 :=
  after_step 412 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a412u9) s34a412u15

theorem s34a412u4 : After 34 412 4 29 :=
  after_step 412 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a412u4) s34a412u9

theorem s34a412u0 : After 34 412 0 33 :=
  after_step 412 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a412u0) s34a412u4

theorem row34a412n1 : Block 34 412 1 :=
  after_row 412 33 (by decide) s34a412u0

theorem s34a413u15 : After 34 413 15 18 :=
  after_end 413 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a413u15)

theorem s34a413u9 : After 34 413 9 24 :=
  after_step 413 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a413u9) s34a413u15

theorem s34a413u4 : After 34 413 4 29 :=
  after_step 413 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a413u4) s34a413u9

theorem s34a413u0 : After 34 413 0 33 :=
  after_step 413 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a413u0) s34a413u4

theorem row34a413n1 : Block 34 413 1 :=
  after_row 413 33 (by decide) s34a413u0

theorem s34a414u15 : After 34 414 15 18 :=
  after_end 414 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a414u15)

theorem s34a414u9 : After 34 414 9 24 :=
  after_step 414 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a414u9) s34a414u15

theorem s34a414u4 : After 34 414 4 29 :=
  after_step 414 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a414u4) s34a414u9

theorem s34a414u0 : After 34 414 0 33 :=
  after_step 414 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a414u0) s34a414u4

theorem row34a414n1 : Block 34 414 1 :=
  after_row 414 33 (by decide) s34a414u0

theorem row34a413n2 : Block 34 413 2 :=
  @merge 34 413 1 1 row34a413n1 row34a414n1

theorem row34a412n3 : Block 34 412 3 :=
  @merge 34 412 1 2 row34a412n1 row34a413n2

theorem s34a415u15 : After 34 415 15 18 :=
  after_end 415 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a415u15)

theorem s34a415u9 : After 34 415 9 24 :=
  after_step 415 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a415u9) s34a415u15

theorem s34a415u4 : After 34 415 4 29 :=
  after_step 415 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a415u4) s34a415u9

theorem s34a415u0 : After 34 415 0 33 :=
  after_step 415 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a415u0) s34a415u4

theorem row34a415n1 : Block 34 415 1 :=
  after_row 415 33 (by decide) s34a415u0

theorem s34a416u15 : After 34 416 15 18 :=
  after_end 416 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a416u15)

theorem s34a416u9 : After 34 416 9 24 :=
  after_step 416 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a416u9) s34a416u15

theorem s34a416u4 : After 34 416 4 29 :=
  after_step 416 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a416u4) s34a416u9

theorem s34a416u0 : After 34 416 0 33 :=
  after_step 416 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a416u0) s34a416u4

theorem row34a416n1 : Block 34 416 1 :=
  after_row 416 33 (by decide) s34a416u0

theorem s34a417u15 : After 34 417 15 18 :=
  after_end 417 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a417u15)

theorem s34a417u9 : After 34 417 9 24 :=
  after_step 417 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a417u9) s34a417u15

theorem s34a417u4 : After 34 417 4 29 :=
  after_step 417 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a417u4) s34a417u9

theorem s34a417u0 : After 34 417 0 33 :=
  after_step 417 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a417u0) s34a417u4

theorem row34a417n1 : Block 34 417 1 :=
  after_row 417 33 (by decide) s34a417u0

theorem row34a416n2 : Block 34 416 2 :=
  @merge 34 416 1 1 row34a416n1 row34a417n1

theorem row34a415n3 : Block 34 415 3 :=
  @merge 34 415 1 2 row34a415n1 row34a416n2

theorem row34a412n6 : Block 34 412 6 :=
  @merge 34 412 3 3 row34a412n3 row34a415n3

theorem row34a406n12 : Block 34 406 12 :=
  @merge 34 406 6 6 row34a406n6 row34a412n6

theorem s34a418u15 : After 34 418 15 18 :=
  after_end 418 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a418u15)

theorem s34a418u9 : After 34 418 9 24 :=
  after_step 418 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a418u9) s34a418u15

theorem s34a418u4 : After 34 418 4 29 :=
  after_step 418 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a418u4) s34a418u9

theorem s34a418u0 : After 34 418 0 33 :=
  after_step 418 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a418u0) s34a418u4

theorem row34a418n1 : Block 34 418 1 :=
  after_row 418 33 (by decide) s34a418u0

theorem s34a419u15 : After 34 419 15 18 :=
  after_end 419 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a419u15)

theorem s34a419u9 : After 34 419 9 24 :=
  after_step 419 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a419u9) s34a419u15

theorem s34a419u4 : After 34 419 4 29 :=
  after_step 419 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a419u4) s34a419u9

theorem s34a419u0 : After 34 419 0 33 :=
  after_step 419 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a419u0) s34a419u4

theorem row34a419n1 : Block 34 419 1 :=
  after_row 419 33 (by decide) s34a419u0

theorem s34a420u15 : After 34 420 15 18 :=
  after_end 420 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a420u15)

theorem s34a420u9 : After 34 420 9 24 :=
  after_step 420 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a420u9) s34a420u15

theorem s34a420u4 : After 34 420 4 29 :=
  after_step 420 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a420u4) s34a420u9

theorem s34a420u0 : After 34 420 0 33 :=
  after_step 420 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a420u0) s34a420u4

theorem row34a420n1 : Block 34 420 1 :=
  after_row 420 33 (by decide) s34a420u0

theorem row34a419n2 : Block 34 419 2 :=
  @merge 34 419 1 1 row34a419n1 row34a420n1

theorem row34a418n3 : Block 34 418 3 :=
  @merge 34 418 1 2 row34a418n1 row34a419n2

theorem s34a421u15 : After 34 421 15 18 :=
  after_end 421 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a421u15)

theorem s34a421u9 : After 34 421 9 24 :=
  after_step 421 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a421u9) s34a421u15

theorem s34a421u4 : After 34 421 4 29 :=
  after_step 421 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a421u4) s34a421u9

theorem s34a421u0 : After 34 421 0 33 :=
  after_step 421 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a421u0) s34a421u4

theorem row34a421n1 : Block 34 421 1 :=
  after_row 421 33 (by decide) s34a421u0

theorem s34a422u15 : After 34 422 15 18 :=
  after_end 422 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a422u15)

theorem s34a422u9 : After 34 422 9 24 :=
  after_step 422 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a422u9) s34a422u15

theorem s34a422u4 : After 34 422 4 29 :=
  after_step 422 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a422u4) s34a422u9

theorem s34a422u0 : After 34 422 0 33 :=
  after_step 422 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a422u0) s34a422u4

theorem row34a422n1 : Block 34 422 1 :=
  after_row 422 33 (by decide) s34a422u0

theorem s34a423u15 : After 34 423 15 18 :=
  after_end 423 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a423u15)

theorem s34a423u9 : After 34 423 9 24 :=
  after_step 423 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a423u9) s34a423u15

theorem s34a423u4 : After 34 423 4 29 :=
  after_step 423 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a423u4) s34a423u9

theorem s34a423u0 : After 34 423 0 33 :=
  after_step 423 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a423u0) s34a423u4

theorem row34a423n1 : Block 34 423 1 :=
  after_row 423 33 (by decide) s34a423u0

theorem row34a422n2 : Block 34 422 2 :=
  @merge 34 422 1 1 row34a422n1 row34a423n1

theorem row34a421n3 : Block 34 421 3 :=
  @merge 34 421 1 2 row34a421n1 row34a422n2

theorem row34a418n6 : Block 34 418 6 :=
  @merge 34 418 3 3 row34a418n3 row34a421n3

theorem s34a424u15 : After 34 424 15 18 :=
  after_end 424 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a424u15)

theorem s34a424u9 : After 34 424 9 24 :=
  after_step 424 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a424u9) s34a424u15

theorem s34a424u4 : After 34 424 4 29 :=
  after_step 424 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a424u4) s34a424u9

theorem s34a424u0 : After 34 424 0 33 :=
  after_step 424 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a424u0) s34a424u4

theorem row34a424n1 : Block 34 424 1 :=
  after_row 424 33 (by decide) s34a424u0

theorem s34a425u15 : After 34 425 15 18 :=
  after_end 425 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a425u15)

theorem s34a425u9 : After 34 425 9 24 :=
  after_step 425 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a425u9) s34a425u15

theorem s34a425u4 : After 34 425 4 29 :=
  after_step 425 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a425u4) s34a425u9

theorem s34a425u0 : After 34 425 0 33 :=
  after_step 425 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a425u0) s34a425u4

theorem row34a425n1 : Block 34 425 1 :=
  after_row 425 33 (by decide) s34a425u0

theorem s34a426u15 : After 34 426 15 18 :=
  after_end 426 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a426u15)

theorem s34a426u9 : After 34 426 9 24 :=
  after_step 426 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a426u9) s34a426u15

theorem s34a426u4 : After 34 426 4 29 :=
  after_step 426 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a426u4) s34a426u9

theorem s34a426u0 : After 34 426 0 33 :=
  after_step 426 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a426u0) s34a426u4

theorem row34a426n1 : Block 34 426 1 :=
  after_row 426 33 (by decide) s34a426u0

theorem row34a425n2 : Block 34 425 2 :=
  @merge 34 425 1 1 row34a425n1 row34a426n1

theorem row34a424n3 : Block 34 424 3 :=
  @merge 34 424 1 2 row34a424n1 row34a425n2

theorem s34a427u15 : After 34 427 15 18 :=
  after_end 427 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a427u15)

theorem s34a427u9 : After 34 427 9 24 :=
  after_step 427 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a427u9) s34a427u15

theorem s34a427u4 : After 34 427 4 29 :=
  after_step 427 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a427u4) s34a427u9

theorem s34a427u0 : After 34 427 0 33 :=
  after_step 427 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a427u0) s34a427u4

theorem row34a427n1 : Block 34 427 1 :=
  after_row 427 33 (by decide) s34a427u0

theorem s34a428u15 : After 34 428 15 18 :=
  after_end 428 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a428u15)

theorem s34a428u9 : After 34 428 9 24 :=
  after_step 428 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a428u9) s34a428u15

theorem s34a428u4 : After 34 428 4 29 :=
  after_step 428 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a428u4) s34a428u9

theorem s34a428u0 : After 34 428 0 33 :=
  after_step 428 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a428u0) s34a428u4

theorem row34a428n1 : Block 34 428 1 :=
  after_row 428 33 (by decide) s34a428u0

theorem s34a429u15 : After 34 429 15 18 :=
  after_end 429 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a429u15)

theorem s34a429u9 : After 34 429 9 24 :=
  after_step 429 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a429u9) s34a429u15

theorem s34a429u4 : After 34 429 4 29 :=
  after_step 429 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a429u4) s34a429u9

theorem s34a429u0 : After 34 429 0 33 :=
  after_step 429 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a429u0) s34a429u4

theorem row34a429n1 : Block 34 429 1 :=
  after_row 429 33 (by decide) s34a429u0

theorem row34a428n2 : Block 34 428 2 :=
  @merge 34 428 1 1 row34a428n1 row34a429n1

theorem row34a427n3 : Block 34 427 3 :=
  @merge 34 427 1 2 row34a427n1 row34a428n2

theorem row34a424n6 : Block 34 424 6 :=
  @merge 34 424 3 3 row34a424n3 row34a427n3

theorem row34a418n12 : Block 34 418 12 :=
  @merge 34 418 6 6 row34a418n6 row34a424n6

theorem row34a406n24 : Block 34 406 24 :=
  @merge 34 406 12 12 row34a406n12 row34a418n12

theorem s34a430u15 : After 34 430 15 18 :=
  after_end 430 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a430u15)

theorem s34a430u9 : After 34 430 9 24 :=
  after_step 430 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a430u9) s34a430u15

theorem s34a430u4 : After 34 430 4 29 :=
  after_step 430 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a430u4) s34a430u9

theorem s34a430u0 : After 34 430 0 33 :=
  after_step 430 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a430u0) s34a430u4

theorem row34a430n1 : Block 34 430 1 :=
  after_row 430 33 (by decide) s34a430u0

theorem s34a431u15 : After 34 431 15 18 :=
  after_end 431 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a431u15)

theorem s34a431u9 : After 34 431 9 24 :=
  after_step 431 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a431u9) s34a431u15

theorem s34a431u4 : After 34 431 4 29 :=
  after_step 431 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a431u4) s34a431u9

theorem s34a431u0 : After 34 431 0 33 :=
  after_step 431 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a431u0) s34a431u4

theorem row34a431n1 : Block 34 431 1 :=
  after_row 431 33 (by decide) s34a431u0

theorem s34a432u15 : After 34 432 15 18 :=
  after_end 432 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a432u15)

theorem s34a432u9 : After 34 432 9 24 :=
  after_step 432 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a432u9) s34a432u15

theorem s34a432u4 : After 34 432 4 29 :=
  after_step 432 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a432u4) s34a432u9

theorem s34a432u0 : After 34 432 0 33 :=
  after_step 432 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a432u0) s34a432u4

theorem row34a432n1 : Block 34 432 1 :=
  after_row 432 33 (by decide) s34a432u0

theorem row34a431n2 : Block 34 431 2 :=
  @merge 34 431 1 1 row34a431n1 row34a432n1

theorem row34a430n3 : Block 34 430 3 :=
  @merge 34 430 1 2 row34a430n1 row34a431n2

theorem s34a433u15 : After 34 433 15 18 :=
  after_end 433 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a433u15)

theorem s34a433u9 : After 34 433 9 24 :=
  after_step 433 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a433u9) s34a433u15

theorem s34a433u4 : After 34 433 4 29 :=
  after_step 433 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a433u4) s34a433u9

theorem s34a433u0 : After 34 433 0 33 :=
  after_step 433 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a433u0) s34a433u4

theorem row34a433n1 : Block 34 433 1 :=
  after_row 433 33 (by decide) s34a433u0

theorem s34a434u15 : After 34 434 15 18 :=
  after_end 434 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a434u15)

theorem s34a434u9 : After 34 434 9 24 :=
  after_step 434 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a434u9) s34a434u15

theorem s34a434u4 : After 34 434 4 29 :=
  after_step 434 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a434u4) s34a434u9

theorem s34a434u0 : After 34 434 0 33 :=
  after_step 434 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a434u0) s34a434u4

theorem row34a434n1 : Block 34 434 1 :=
  after_row 434 33 (by decide) s34a434u0

theorem s34a435u15 : After 34 435 15 18 :=
  after_end 435 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a435u15)

theorem s34a435u9 : After 34 435 9 24 :=
  after_step 435 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a435u9) s34a435u15

theorem s34a435u4 : After 34 435 4 29 :=
  after_step 435 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a435u4) s34a435u9

theorem s34a435u0 : After 34 435 0 33 :=
  after_step 435 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a435u0) s34a435u4

theorem row34a435n1 : Block 34 435 1 :=
  after_row 435 33 (by decide) s34a435u0

theorem row34a434n2 : Block 34 434 2 :=
  @merge 34 434 1 1 row34a434n1 row34a435n1

theorem row34a433n3 : Block 34 433 3 :=
  @merge 34 433 1 2 row34a433n1 row34a434n2

theorem row34a430n6 : Block 34 430 6 :=
  @merge 34 430 3 3 row34a430n3 row34a433n3

theorem s34a436u15 : After 34 436 15 18 :=
  after_end 436 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a436u15)

theorem s34a436u9 : After 34 436 9 24 :=
  after_step 436 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a436u9) s34a436u15

theorem s34a436u4 : After 34 436 4 29 :=
  after_step 436 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a436u4) s34a436u9

theorem s34a436u0 : After 34 436 0 33 :=
  after_step 436 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a436u0) s34a436u4

theorem row34a436n1 : Block 34 436 1 :=
  after_row 436 33 (by decide) s34a436u0

theorem s34a437u15 : After 34 437 15 18 :=
  after_end 437 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a437u15)

theorem s34a437u9 : After 34 437 9 24 :=
  after_step 437 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a437u9) s34a437u15

theorem s34a437u4 : After 34 437 4 29 :=
  after_step 437 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a437u4) s34a437u9

theorem s34a437u0 : After 34 437 0 33 :=
  after_step 437 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a437u0) s34a437u4

theorem row34a437n1 : Block 34 437 1 :=
  after_row 437 33 (by decide) s34a437u0

theorem s34a438u15 : After 34 438 15 18 :=
  after_end 438 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a438u15)

theorem s34a438u9 : After 34 438 9 24 :=
  after_step 438 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a438u9) s34a438u15

theorem s34a438u4 : After 34 438 4 29 :=
  after_step 438 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a438u4) s34a438u9

theorem s34a438u0 : After 34 438 0 33 :=
  after_step 438 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a438u0) s34a438u4

theorem row34a438n1 : Block 34 438 1 :=
  after_row 438 33 (by decide) s34a438u0

theorem row34a437n2 : Block 34 437 2 :=
  @merge 34 437 1 1 row34a437n1 row34a438n1

theorem row34a436n3 : Block 34 436 3 :=
  @merge 34 436 1 2 row34a436n1 row34a437n2

theorem s34a439u15 : After 34 439 15 18 :=
  after_end 439 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a439u15)

theorem s34a439u9 : After 34 439 9 24 :=
  after_step 439 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a439u9) s34a439u15

theorem s34a439u4 : After 34 439 4 29 :=
  after_step 439 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a439u4) s34a439u9

theorem s34a439u0 : After 34 439 0 33 :=
  after_step 439 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a439u0) s34a439u4

theorem row34a439n1 : Block 34 439 1 :=
  after_row 439 33 (by decide) s34a439u0

theorem s34a440u15 : After 34 440 15 18 :=
  after_end 440 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a440u15)

theorem s34a440u9 : After 34 440 9 24 :=
  after_step 440 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a440u9) s34a440u15

theorem s34a440u4 : After 34 440 4 29 :=
  after_step 440 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a440u4) s34a440u9

theorem s34a440u0 : After 34 440 0 33 :=
  after_step 440 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a440u0) s34a440u4

theorem row34a440n1 : Block 34 440 1 :=
  after_row 440 33 (by decide) s34a440u0

theorem s34a441u15 : After 34 441 15 18 :=
  after_end 441 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a441u15)

theorem s34a441u9 : After 34 441 9 24 :=
  after_step 441 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a441u9) s34a441u15

theorem s34a441u4 : After 34 441 4 29 :=
  after_step 441 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a441u4) s34a441u9

theorem s34a441u0 : After 34 441 0 33 :=
  after_step 441 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a441u0) s34a441u4

theorem row34a441n1 : Block 34 441 1 :=
  after_row 441 33 (by decide) s34a441u0

theorem row34a440n2 : Block 34 440 2 :=
  @merge 34 440 1 1 row34a440n1 row34a441n1

theorem row34a439n3 : Block 34 439 3 :=
  @merge 34 439 1 2 row34a439n1 row34a440n2

theorem row34a436n6 : Block 34 436 6 :=
  @merge 34 436 3 3 row34a436n3 row34a439n3

theorem row34a430n12 : Block 34 430 12 :=
  @merge 34 430 6 6 row34a430n6 row34a436n6

theorem s34a442u15 : After 34 442 15 18 :=
  after_end 442 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a442u15)

theorem s34a442u9 : After 34 442 9 24 :=
  after_step 442 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a442u9) s34a442u15

theorem s34a442u4 : After 34 442 4 29 :=
  after_step 442 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a442u4) s34a442u9

theorem s34a442u0 : After 34 442 0 33 :=
  after_step 442 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a442u0) s34a442u4

theorem row34a442n1 : Block 34 442 1 :=
  after_row 442 33 (by decide) s34a442u0

theorem s34a443u15 : After 34 443 15 18 :=
  after_end 443 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a443u15)

theorem s34a443u9 : After 34 443 9 24 :=
  after_step 443 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a443u9) s34a443u15

theorem s34a443u4 : After 34 443 4 29 :=
  after_step 443 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a443u4) s34a443u9

theorem s34a443u0 : After 34 443 0 33 :=
  after_step 443 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a443u0) s34a443u4

theorem row34a443n1 : Block 34 443 1 :=
  after_row 443 33 (by decide) s34a443u0

theorem s34a444u15 : After 34 444 15 18 :=
  after_end 444 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a444u15)

theorem s34a444u9 : After 34 444 9 24 :=
  after_step 444 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a444u9) s34a444u15

theorem s34a444u4 : After 34 444 4 29 :=
  after_step 444 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a444u4) s34a444u9

theorem s34a444u0 : After 34 444 0 33 :=
  after_step 444 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a444u0) s34a444u4

theorem row34a444n1 : Block 34 444 1 :=
  after_row 444 33 (by decide) s34a444u0

theorem row34a443n2 : Block 34 443 2 :=
  @merge 34 443 1 1 row34a443n1 row34a444n1

theorem row34a442n3 : Block 34 442 3 :=
  @merge 34 442 1 2 row34a442n1 row34a443n2

theorem s34a445u15 : After 34 445 15 18 :=
  after_end 445 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a445u15)

theorem s34a445u9 : After 34 445 9 24 :=
  after_step 445 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a445u9) s34a445u15

theorem s34a445u4 : After 34 445 4 29 :=
  after_step 445 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a445u4) s34a445u9

theorem s34a445u0 : After 34 445 0 33 :=
  after_step 445 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a445u0) s34a445u4

theorem row34a445n1 : Block 34 445 1 :=
  after_row 445 33 (by decide) s34a445u0

theorem s34a446u15 : After 34 446 15 18 :=
  after_end 446 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a446u15)

theorem s34a446u9 : After 34 446 9 24 :=
  after_step 446 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a446u9) s34a446u15

theorem s34a446u4 : After 34 446 4 29 :=
  after_step 446 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a446u4) s34a446u9

theorem s34a446u0 : After 34 446 0 33 :=
  after_step 446 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a446u0) s34a446u4

theorem row34a446n1 : Block 34 446 1 :=
  after_row 446 33 (by decide) s34a446u0

theorem s34a447u15 : After 34 447 15 18 :=
  after_end 447 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a447u15)

theorem s34a447u9 : After 34 447 9 24 :=
  after_step 447 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a447u9) s34a447u15

theorem s34a447u4 : After 34 447 4 29 :=
  after_step 447 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a447u4) s34a447u9

theorem s34a447u0 : After 34 447 0 33 :=
  after_step 447 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a447u0) s34a447u4

theorem row34a447n1 : Block 34 447 1 :=
  after_row 447 33 (by decide) s34a447u0

theorem row34a446n2 : Block 34 446 2 :=
  @merge 34 446 1 1 row34a446n1 row34a447n1

theorem row34a445n3 : Block 34 445 3 :=
  @merge 34 445 1 2 row34a445n1 row34a446n2

theorem row34a442n6 : Block 34 442 6 :=
  @merge 34 442 3 3 row34a442n3 row34a445n3

theorem s34a448u15 : After 34 448 15 18 :=
  after_end 448 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a448u15)

theorem s34a448u9 : After 34 448 9 24 :=
  after_step 448 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a448u9) s34a448u15

theorem s34a448u4 : After 34 448 4 29 :=
  after_step 448 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a448u4) s34a448u9

theorem s34a448u0 : After 34 448 0 33 :=
  after_step 448 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a448u0) s34a448u4

theorem row34a448n1 : Block 34 448 1 :=
  after_row 448 33 (by decide) s34a448u0

theorem s34a449u15 : After 34 449 15 18 :=
  after_end 449 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a449u15)

theorem s34a449u9 : After 34 449 9 24 :=
  after_step 449 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a449u9) s34a449u15

theorem s34a449u4 : After 34 449 4 29 :=
  after_step 449 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a449u4) s34a449u9

theorem s34a449u0 : After 34 449 0 33 :=
  after_step 449 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a449u0) s34a449u4

theorem row34a449n1 : Block 34 449 1 :=
  after_row 449 33 (by decide) s34a449u0

theorem s34a450u15 : After 34 450 15 18 :=
  after_end 450 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a450u15)

theorem s34a450u9 : After 34 450 9 24 :=
  after_step 450 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a450u9) s34a450u15

theorem s34a450u4 : After 34 450 4 29 :=
  after_step 450 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a450u4) s34a450u9

theorem s34a450u0 : After 34 450 0 33 :=
  after_step 450 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a450u0) s34a450u4

theorem row34a450n1 : Block 34 450 1 :=
  after_row 450 33 (by decide) s34a450u0

theorem row34a449n2 : Block 34 449 2 :=
  @merge 34 449 1 1 row34a449n1 row34a450n1

theorem row34a448n3 : Block 34 448 3 :=
  @merge 34 448 1 2 row34a448n1 row34a449n2

theorem s34a451u15 : After 34 451 15 18 :=
  after_end 451 15 18 (by decide) (by decide) (Light.liftFew Light.cs34a451u15)

theorem s34a451u9 : After 34 451 9 24 :=
  after_step 451 9 18 5 (by decide) (by decide) (Light.liftEarly Light.cs34a451u9) s34a451u15

theorem s34a451u4 : After 34 451 4 29 :=
  after_step 451 4 24 4 (by decide) (by decide) (Light.liftEarly Light.cs34a451u4) s34a451u9

theorem s34a451u0 : After 34 451 0 33 :=
  after_step 451 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a451u0) s34a451u4

theorem row34a451n1 : Block 34 451 1 :=
  after_row 451 33 (by decide) s34a451u0

theorem s34a452u20 : After 34 452 20 13 :=
  after_end 452 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a452u20)

theorem s34a452u13 : After 34 452 13 20 :=
  after_step 452 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a452u13) s34a452u20

theorem s34a452u8 : After 34 452 8 25 :=
  after_step 452 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a452u8) s34a452u13

theorem s34a452u4 : After 34 452 4 29 :=
  after_step 452 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a452u4) s34a452u8

theorem s34a452u0 : After 34 452 0 33 :=
  after_step 452 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a452u0) s34a452u4

theorem row34a452n1 : Block 34 452 1 :=
  after_row 452 33 (by decide) s34a452u0

theorem s34a453u20 : After 34 453 20 13 :=
  after_end 453 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a453u20)

theorem s34a453u13 : After 34 453 13 20 :=
  after_step 453 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a453u13) s34a453u20

theorem s34a453u8 : After 34 453 8 25 :=
  after_step 453 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a453u8) s34a453u13

theorem s34a453u4 : After 34 453 4 29 :=
  after_step 453 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a453u4) s34a453u8

theorem s34a453u0 : After 34 453 0 33 :=
  after_step 453 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a453u0) s34a453u4

theorem row34a453n1 : Block 34 453 1 :=
  after_row 453 33 (by decide) s34a453u0

theorem row34a452n2 : Block 34 452 2 :=
  @merge 34 452 1 1 row34a452n1 row34a453n1

theorem row34a451n3 : Block 34 451 3 :=
  @merge 34 451 1 2 row34a451n1 row34a452n2

theorem row34a448n6 : Block 34 448 6 :=
  @merge 34 448 3 3 row34a448n3 row34a451n3

theorem row34a442n12 : Block 34 442 12 :=
  @merge 34 442 6 6 row34a442n6 row34a448n6

theorem row34a430n24 : Block 34 430 24 :=
  @merge 34 430 12 12 row34a430n12 row34a442n12

theorem s34a454u20 : After 34 454 20 13 :=
  after_end 454 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a454u20)

theorem s34a454u13 : After 34 454 13 20 :=
  after_step 454 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a454u13) s34a454u20

theorem s34a454u8 : After 34 454 8 25 :=
  after_step 454 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a454u8) s34a454u13

theorem s34a454u4 : After 34 454 4 29 :=
  after_step 454 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a454u4) s34a454u8

theorem s34a454u0 : After 34 454 0 33 :=
  after_step 454 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a454u0) s34a454u4

theorem row34a454n1 : Block 34 454 1 :=
  after_row 454 33 (by decide) s34a454u0

theorem s34a455u20 : After 34 455 20 13 :=
  after_end 455 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a455u20)

theorem s34a455u13 : After 34 455 13 20 :=
  after_step 455 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a455u13) s34a455u20

theorem s34a455u8 : After 34 455 8 25 :=
  after_step 455 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a455u8) s34a455u13

theorem s34a455u4 : After 34 455 4 29 :=
  after_step 455 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a455u4) s34a455u8

theorem s34a455u0 : After 34 455 0 33 :=
  after_step 455 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a455u0) s34a455u4

theorem row34a455n1 : Block 34 455 1 :=
  after_row 455 33 (by decide) s34a455u0

theorem row34a454n2 : Block 34 454 2 :=
  @merge 34 454 1 1 row34a454n1 row34a455n1

theorem s34a456u20 : After 34 456 20 13 :=
  after_end 456 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a456u20)

theorem s34a456u13 : After 34 456 13 20 :=
  after_step 456 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a456u13) s34a456u20

theorem s34a456u8 : After 34 456 8 25 :=
  after_step 456 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a456u8) s34a456u13

theorem s34a456u4 : After 34 456 4 29 :=
  after_step 456 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a456u4) s34a456u8

theorem s34a456u0 : After 34 456 0 33 :=
  after_step 456 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a456u0) s34a456u4

theorem row34a456n1 : Block 34 456 1 :=
  after_row 456 33 (by decide) s34a456u0

theorem s34a457u20 : After 34 457 20 13 :=
  after_end 457 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a457u20)

theorem s34a457u13 : After 34 457 13 20 :=
  after_step 457 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a457u13) s34a457u20

theorem s34a457u8 : After 34 457 8 25 :=
  after_step 457 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a457u8) s34a457u13

theorem s34a457u4 : After 34 457 4 29 :=
  after_step 457 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a457u4) s34a457u8

theorem s34a457u0 : After 34 457 0 33 :=
  after_step 457 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a457u0) s34a457u4

theorem row34a457n1 : Block 34 457 1 :=
  after_row 457 33 (by decide) s34a457u0

theorem s34a458u20 : After 34 458 20 13 :=
  after_end 458 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a458u20)

theorem s34a458u13 : After 34 458 13 20 :=
  after_step 458 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a458u13) s34a458u20

theorem s34a458u8 : After 34 458 8 25 :=
  after_step 458 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a458u8) s34a458u13

theorem s34a458u4 : After 34 458 4 29 :=
  after_step 458 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a458u4) s34a458u8

theorem s34a458u0 : After 34 458 0 33 :=
  after_step 458 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a458u0) s34a458u4

theorem row34a458n1 : Block 34 458 1 :=
  after_row 458 33 (by decide) s34a458u0

theorem row34a457n2 : Block 34 457 2 :=
  @merge 34 457 1 1 row34a457n1 row34a458n1

theorem row34a456n3 : Block 34 456 3 :=
  @merge 34 456 1 2 row34a456n1 row34a457n2

theorem row34a454n5 : Block 34 454 5 :=
  @merge 34 454 2 3 row34a454n2 row34a456n3

theorem s34a459u20 : After 34 459 20 13 :=
  after_end 459 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a459u20)

theorem s34a459u13 : After 34 459 13 20 :=
  after_step 459 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a459u13) s34a459u20

theorem s34a459u8 : After 34 459 8 25 :=
  after_step 459 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a459u8) s34a459u13

theorem s34a459u4 : After 34 459 4 29 :=
  after_step 459 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a459u4) s34a459u8

theorem s34a459u0 : After 34 459 0 33 :=
  after_step 459 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a459u0) s34a459u4

theorem row34a459n1 : Block 34 459 1 :=
  after_row 459 33 (by decide) s34a459u0

theorem s34a460u20 : After 34 460 20 13 :=
  after_end 460 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a460u20)

theorem s34a460u13 : After 34 460 13 20 :=
  after_step 460 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a460u13) s34a460u20

theorem s34a460u8 : After 34 460 8 25 :=
  after_step 460 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a460u8) s34a460u13

theorem s34a460u4 : After 34 460 4 29 :=
  after_step 460 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a460u4) s34a460u8

theorem s34a460u0 : After 34 460 0 33 :=
  after_step 460 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a460u0) s34a460u4

theorem row34a460n1 : Block 34 460 1 :=
  after_row 460 33 (by decide) s34a460u0

theorem s34a461u20 : After 34 461 20 13 :=
  after_end 461 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a461u20)

theorem s34a461u13 : After 34 461 13 20 :=
  after_step 461 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a461u13) s34a461u20

theorem s34a461u8 : After 34 461 8 25 :=
  after_step 461 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a461u8) s34a461u13

theorem s34a461u4 : After 34 461 4 29 :=
  after_step 461 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a461u4) s34a461u8

theorem s34a461u0 : After 34 461 0 33 :=
  after_step 461 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a461u0) s34a461u4

theorem row34a461n1 : Block 34 461 1 :=
  after_row 461 33 (by decide) s34a461u0

theorem row34a460n2 : Block 34 460 2 :=
  @merge 34 460 1 1 row34a460n1 row34a461n1

theorem row34a459n3 : Block 34 459 3 :=
  @merge 34 459 1 2 row34a459n1 row34a460n2

theorem s34a462u20 : After 34 462 20 13 :=
  after_end 462 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a462u20)

theorem s34a462u13 : After 34 462 13 20 :=
  after_step 462 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a462u13) s34a462u20

theorem s34a462u8 : After 34 462 8 25 :=
  after_step 462 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a462u8) s34a462u13

theorem s34a462u4 : After 34 462 4 29 :=
  after_step 462 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a462u4) s34a462u8

theorem s34a462u0 : After 34 462 0 33 :=
  after_step 462 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a462u0) s34a462u4

theorem row34a462n1 : Block 34 462 1 :=
  after_row 462 33 (by decide) s34a462u0

theorem s34a463u20 : After 34 463 20 13 :=
  after_end 463 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a463u20)

theorem s34a463u13 : After 34 463 13 20 :=
  after_step 463 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a463u13) s34a463u20

theorem s34a463u8 : After 34 463 8 25 :=
  after_step 463 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a463u8) s34a463u13

theorem s34a463u4 : After 34 463 4 29 :=
  after_step 463 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a463u4) s34a463u8

theorem s34a463u0 : After 34 463 0 33 :=
  after_step 463 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a463u0) s34a463u4

theorem row34a463n1 : Block 34 463 1 :=
  after_row 463 33 (by decide) s34a463u0

theorem s34a464u20 : After 34 464 20 13 :=
  after_end 464 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a464u20)

theorem s34a464u13 : After 34 464 13 20 :=
  after_step 464 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a464u13) s34a464u20

theorem s34a464u8 : After 34 464 8 25 :=
  after_step 464 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a464u8) s34a464u13

theorem s34a464u4 : After 34 464 4 29 :=
  after_step 464 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a464u4) s34a464u8

theorem s34a464u0 : After 34 464 0 33 :=
  after_step 464 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a464u0) s34a464u4

theorem row34a464n1 : Block 34 464 1 :=
  after_row 464 33 (by decide) s34a464u0

theorem row34a463n2 : Block 34 463 2 :=
  @merge 34 463 1 1 row34a463n1 row34a464n1

theorem row34a462n3 : Block 34 462 3 :=
  @merge 34 462 1 2 row34a462n1 row34a463n2

theorem row34a459n6 : Block 34 459 6 :=
  @merge 34 459 3 3 row34a459n3 row34a462n3

theorem row34a454n11 : Block 34 454 11 :=
  @merge 34 454 5 6 row34a454n5 row34a459n6

theorem s34a465u20 : After 34 465 20 13 :=
  after_end 465 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a465u20)

theorem s34a465u13 : After 34 465 13 20 :=
  after_step 465 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a465u13) s34a465u20

theorem s34a465u8 : After 34 465 8 25 :=
  after_step 465 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a465u8) s34a465u13

theorem s34a465u4 : After 34 465 4 29 :=
  after_step 465 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a465u4) s34a465u8

theorem s34a465u0 : After 34 465 0 33 :=
  after_step 465 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a465u0) s34a465u4

theorem row34a465n1 : Block 34 465 1 :=
  after_row 465 33 (by decide) s34a465u0

theorem s34a466u20 : After 34 466 20 13 :=
  after_end 466 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a466u20)

theorem s34a466u13 : After 34 466 13 20 :=
  after_step 466 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a466u13) s34a466u20

theorem s34a466u8 : After 34 466 8 25 :=
  after_step 466 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a466u8) s34a466u13

theorem s34a466u4 : After 34 466 4 29 :=
  after_step 466 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a466u4) s34a466u8

theorem s34a466u0 : After 34 466 0 33 :=
  after_step 466 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a466u0) s34a466u4

theorem row34a466n1 : Block 34 466 1 :=
  after_row 466 33 (by decide) s34a466u0

theorem s34a467u20 : After 34 467 20 13 :=
  after_end 467 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a467u20)

theorem s34a467u13 : After 34 467 13 20 :=
  after_step 467 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a467u13) s34a467u20

theorem s34a467u8 : After 34 467 8 25 :=
  after_step 467 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a467u8) s34a467u13

theorem s34a467u4 : After 34 467 4 29 :=
  after_step 467 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a467u4) s34a467u8

theorem s34a467u0 : After 34 467 0 33 :=
  after_step 467 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a467u0) s34a467u4

theorem row34a467n1 : Block 34 467 1 :=
  after_row 467 33 (by decide) s34a467u0

theorem row34a466n2 : Block 34 466 2 :=
  @merge 34 466 1 1 row34a466n1 row34a467n1

theorem row34a465n3 : Block 34 465 3 :=
  @merge 34 465 1 2 row34a465n1 row34a466n2

theorem s34a468u20 : After 34 468 20 13 :=
  after_end 468 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a468u20)

theorem s34a468u13 : After 34 468 13 20 :=
  after_step 468 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a468u13) s34a468u20

theorem s34a468u8 : After 34 468 8 25 :=
  after_step 468 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a468u8) s34a468u13

theorem s34a468u4 : After 34 468 4 29 :=
  after_step 468 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a468u4) s34a468u8

theorem s34a468u0 : After 34 468 0 33 :=
  after_step 468 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a468u0) s34a468u4

theorem row34a468n1 : Block 34 468 1 :=
  after_row 468 33 (by decide) s34a468u0

theorem s34a469u20 : After 34 469 20 13 :=
  after_end 469 20 13 (by decide) (by decide) (Light.liftFew Light.cs34a469u20)

theorem s34a469u13 : After 34 469 13 20 :=
  after_step 469 13 13 6 (by decide) (by decide) (Light.liftEarly Light.cs34a469u13) s34a469u20

theorem s34a469u8 : After 34 469 8 25 :=
  after_step 469 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a469u8) s34a469u13

theorem s34a469u4 : After 34 469 4 29 :=
  after_step 469 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a469u4) s34a469u8

theorem s34a469u0 : After 34 469 0 33 :=
  after_step 469 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a469u0) s34a469u4

theorem row34a469n1 : Block 34 469 1 :=
  after_row 469 33 (by decide) s34a469u0

theorem s34a470u19 : After 34 470 19 14 :=
  after_end 470 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a470u19)

theorem s34a470u13 : After 34 470 13 20 :=
  after_step 470 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a470u13) s34a470u19

theorem s34a470u8 : After 34 470 8 25 :=
  after_step 470 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a470u8) s34a470u13

theorem s34a470u4 : After 34 470 4 29 :=
  after_step 470 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a470u4) s34a470u8

theorem s34a470u0 : After 34 470 0 33 :=
  after_step 470 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a470u0) s34a470u4

theorem row34a470n1 : Block 34 470 1 :=
  after_row 470 33 (by decide) s34a470u0

theorem row34a469n2 : Block 34 469 2 :=
  @merge 34 469 1 1 row34a469n1 row34a470n1

theorem row34a468n3 : Block 34 468 3 :=
  @merge 34 468 1 2 row34a468n1 row34a469n2

theorem row34a465n6 : Block 34 465 6 :=
  @merge 34 465 3 3 row34a465n3 row34a468n3

theorem s34a471u19 : After 34 471 19 14 :=
  after_end 471 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a471u19)

theorem s34a471u13 : After 34 471 13 20 :=
  after_step 471 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a471u13) s34a471u19

theorem s34a471u8 : After 34 471 8 25 :=
  after_step 471 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a471u8) s34a471u13

theorem s34a471u4 : After 34 471 4 29 :=
  after_step 471 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a471u4) s34a471u8

theorem s34a471u0 : After 34 471 0 33 :=
  after_step 471 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a471u0) s34a471u4

theorem row34a471n1 : Block 34 471 1 :=
  after_row 471 33 (by decide) s34a471u0

theorem s34a472u19 : After 34 472 19 14 :=
  after_end 472 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a472u19)

theorem s34a472u13 : After 34 472 13 20 :=
  after_step 472 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a472u13) s34a472u19

theorem s34a472u8 : After 34 472 8 25 :=
  after_step 472 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a472u8) s34a472u13

theorem s34a472u4 : After 34 472 4 29 :=
  after_step 472 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a472u4) s34a472u8

theorem s34a472u0 : After 34 472 0 33 :=
  after_step 472 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a472u0) s34a472u4

theorem row34a472n1 : Block 34 472 1 :=
  after_row 472 33 (by decide) s34a472u0

theorem s34a473u19 : After 34 473 19 14 :=
  after_end 473 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a473u19)

theorem s34a473u13 : After 34 473 13 20 :=
  after_step 473 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a473u13) s34a473u19

theorem s34a473u8 : After 34 473 8 25 :=
  after_step 473 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a473u8) s34a473u13

theorem s34a473u4 : After 34 473 4 29 :=
  after_step 473 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a473u4) s34a473u8

theorem s34a473u0 : After 34 473 0 33 :=
  after_step 473 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a473u0) s34a473u4

theorem row34a473n1 : Block 34 473 1 :=
  after_row 473 33 (by decide) s34a473u0

theorem row34a472n2 : Block 34 472 2 :=
  @merge 34 472 1 1 row34a472n1 row34a473n1

theorem row34a471n3 : Block 34 471 3 :=
  @merge 34 471 1 2 row34a471n1 row34a472n2

theorem s34a474u19 : After 34 474 19 14 :=
  after_end 474 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a474u19)

theorem s34a474u13 : After 34 474 13 20 :=
  after_step 474 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a474u13) s34a474u19

theorem s34a474u8 : After 34 474 8 25 :=
  after_step 474 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a474u8) s34a474u13

theorem s34a474u4 : After 34 474 4 29 :=
  after_step 474 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a474u4) s34a474u8

theorem s34a474u0 : After 34 474 0 33 :=
  after_step 474 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a474u0) s34a474u4

theorem row34a474n1 : Block 34 474 1 :=
  after_row 474 33 (by decide) s34a474u0

theorem s34a475u19 : After 34 475 19 14 :=
  after_end 475 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a475u19)

theorem s34a475u13 : After 34 475 13 20 :=
  after_step 475 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a475u13) s34a475u19

theorem s34a475u8 : After 34 475 8 25 :=
  after_step 475 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a475u8) s34a475u13

theorem s34a475u4 : After 34 475 4 29 :=
  after_step 475 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a475u4) s34a475u8

theorem s34a475u0 : After 34 475 0 33 :=
  after_step 475 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a475u0) s34a475u4

theorem row34a475n1 : Block 34 475 1 :=
  after_row 475 33 (by decide) s34a475u0

theorem s34a476u19 : After 34 476 19 14 :=
  after_end 476 19 14 (by decide) (by decide) (Light.liftFew Light.cs34a476u19)

theorem s34a476u13 : After 34 476 13 20 :=
  after_step 476 13 14 5 (by decide) (by decide) (Light.liftEarly Light.cs34a476u13) s34a476u19

theorem s34a476u8 : After 34 476 8 25 :=
  after_step 476 8 20 4 (by decide) (by decide) (Light.liftEarly Light.cs34a476u8) s34a476u13

theorem s34a476u4 : After 34 476 4 29 :=
  after_step 476 4 25 3 (by decide) (by decide) (Light.liftEarly Light.cs34a476u4) s34a476u8

theorem s34a476u0 : After 34 476 0 33 :=
  after_step 476 0 29 3 (by decide) (by decide) (Light.liftEarly Light.cs34a476u0) s34a476u4

theorem row34a476n1 : Block 34 476 1 :=
  after_row 476 33 (by decide) s34a476u0

theorem row34a475n2 : Block 34 475 2 :=
  @merge 34 475 1 1 row34a475n1 row34a476n1

theorem row34a474n3 : Block 34 474 3 :=
  @merge 34 474 1 2 row34a474n1 row34a475n2

theorem row34a471n6 : Block 34 471 6 :=
  @merge 34 471 3 3 row34a471n3 row34a474n3

theorem row34a465n12 : Block 34 465 12 :=
  @merge 34 465 6 6 row34a465n6 row34a471n6

theorem row34a454n23 : Block 34 454 23 :=
  @merge 34 454 11 12 row34a454n11 row34a465n12

theorem row34a70n48 : Block 34 70 48 :=
  @merge 34 70 24 24 row34a70n24 row34a94n24

theorem row34a118n48 : Block 34 118 48 :=
  @merge 34 118 24 24 row34a118n24 row34a142n24

theorem row34a70n96 : Block 34 70 96 :=
  @merge 34 70 48 48 row34a70n48 row34a118n48

theorem row34a166n48 : Block 34 166 48 :=
  @merge 34 166 24 24 row34a166n24 row34a190n24

theorem row34a214n48 : Block 34 214 48 :=
  @merge 34 214 24 24 row34a214n24 row34a238n24

theorem row34a166n96 : Block 34 166 96 :=
  @merge 34 166 48 48 row34a166n48 row34a214n48

theorem row34a70n192 : Block 34 70 192 :=
  @merge 34 70 96 96 row34a70n96 row34a166n96

theorem row34a262n48 : Block 34 262 48 :=
  @merge 34 262 24 24 row34a262n24 row34a286n24

theorem row34a310n48 : Block 34 310 48 :=
  @merge 34 310 24 24 row34a310n24 row34a334n24

theorem row34a262n96 : Block 34 262 96 :=
  @merge 34 262 48 48 row34a262n48 row34a310n48

theorem row34a358n48 : Block 34 358 48 :=
  @merge 34 358 24 24 row34a358n24 row34a382n24

theorem row34a430n47 : Block 34 430 47 :=
  @merge 34 430 24 23 row34a430n24 row34a454n23

theorem row34a406n71 : Block 34 406 71 :=
  @merge 34 406 24 47 row34a406n24 row34a430n47

theorem row34a358n119 : Block 34 358 119 :=
  @merge 34 358 48 71 row34a358n48 row34a406n71

theorem row34a262n215 : Block 34 262 215 :=
  @merge 34 262 96 119 row34a262n96 row34a358n119

theorem row34a70n407 : Block 34 70 407 :=
  @merge 34 70 192 215 row34a70n192 row34a262n215

end PathPeriods.SearchBatch
