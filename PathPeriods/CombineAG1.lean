module

public import PathPeriods.LightProof
public import PathPeriods.DataM32A66N35
public import PathPeriods.DataM32A101N35
public import PathPeriods.DataM32A136N35
public import PathPeriods.DataM32A171N35
public import PathPeriods.DataM32A206N35
public import PathPeriods.DataM32A241N35
public import PathPeriods.DataM32A276N35
public import PathPeriods.DataM32A311N35
public import PathPeriods.DataM32A346N35
public import PathPeriods.DataM32A381N35
public import PathPeriods.DataM32A416N33

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s32a66u0 : After 32 66 0 31 :=
  after_end 66 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a66u0)

theorem row32a66n1 : Block 32 66 1 :=
  after_row 66 31 (by decide) s32a66u0

theorem s32a67u0 : After 32 67 0 31 :=
  after_end 67 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a67u0)

theorem row32a67n1 : Block 32 67 1 :=
  after_row 67 31 (by decide) s32a67u0

theorem row32a66n2 : Block 32 66 2 :=
  @merge 32 66 1 1 row32a66n1 row32a67n1

theorem s32a68u0 : After 32 68 0 31 :=
  after_end 68 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a68u0)

theorem row32a68n1 : Block 32 68 1 :=
  after_row 68 31 (by decide) s32a68u0

theorem s32a69u0 : After 32 69 0 31 :=
  after_end 69 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a69u0)

theorem row32a69n1 : Block 32 69 1 :=
  after_row 69 31 (by decide) s32a69u0

theorem row32a68n2 : Block 32 68 2 :=
  @merge 32 68 1 1 row32a68n1 row32a69n1

theorem row32a66n4 : Block 32 66 4 :=
  @merge 32 66 2 2 row32a66n2 row32a68n2

theorem s32a70u0 : After 32 70 0 31 :=
  after_end 70 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a70u0)

theorem row32a70n1 : Block 32 70 1 :=
  after_row 70 31 (by decide) s32a70u0

theorem s32a71u0 : After 32 71 0 31 :=
  after_end 71 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a71u0)

theorem row32a71n1 : Block 32 71 1 :=
  after_row 71 31 (by decide) s32a71u0

theorem row32a70n2 : Block 32 70 2 :=
  @merge 32 70 1 1 row32a70n1 row32a71n1

theorem s32a72u0 : After 32 72 0 31 :=
  after_end 72 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a72u0)

theorem row32a72n1 : Block 32 72 1 :=
  after_row 72 31 (by decide) s32a72u0

theorem s32a73u0 : After 32 73 0 31 :=
  after_end 73 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a73u0)

theorem row32a73n1 : Block 32 73 1 :=
  after_row 73 31 (by decide) s32a73u0

theorem row32a72n2 : Block 32 72 2 :=
  @merge 32 72 1 1 row32a72n1 row32a73n1

theorem row32a70n4 : Block 32 70 4 :=
  @merge 32 70 2 2 row32a70n2 row32a72n2

theorem row32a66n8 : Block 32 66 8 :=
  @merge 32 66 4 4 row32a66n4 row32a70n4

theorem s32a74u0 : After 32 74 0 31 :=
  after_end 74 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a74u0)

theorem row32a74n1 : Block 32 74 1 :=
  after_row 74 31 (by decide) s32a74u0

theorem s32a75u0 : After 32 75 0 31 :=
  after_end 75 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a75u0)

theorem row32a75n1 : Block 32 75 1 :=
  after_row 75 31 (by decide) s32a75u0

theorem row32a74n2 : Block 32 74 2 :=
  @merge 32 74 1 1 row32a74n1 row32a75n1

theorem s32a76u0 : After 32 76 0 31 :=
  after_end 76 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a76u0)

theorem row32a76n1 : Block 32 76 1 :=
  after_row 76 31 (by decide) s32a76u0

theorem s32a77u0 : After 32 77 0 31 :=
  after_end 77 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a77u0)

theorem row32a77n1 : Block 32 77 1 :=
  after_row 77 31 (by decide) s32a77u0

theorem row32a76n2 : Block 32 76 2 :=
  @merge 32 76 1 1 row32a76n1 row32a77n1

theorem row32a74n4 : Block 32 74 4 :=
  @merge 32 74 2 2 row32a74n2 row32a76n2

theorem s32a78u0 : After 32 78 0 31 :=
  after_end 78 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a78u0)

theorem row32a78n1 : Block 32 78 1 :=
  after_row 78 31 (by decide) s32a78u0

theorem s32a79u0 : After 32 79 0 31 :=
  after_end 79 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a79u0)

theorem row32a79n1 : Block 32 79 1 :=
  after_row 79 31 (by decide) s32a79u0

theorem row32a78n2 : Block 32 78 2 :=
  @merge 32 78 1 1 row32a78n1 row32a79n1

theorem s32a80u0 : After 32 80 0 31 :=
  after_end 80 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a80u0)

theorem row32a80n1 : Block 32 80 1 :=
  after_row 80 31 (by decide) s32a80u0

theorem s32a81u0 : After 32 81 0 31 :=
  after_end 81 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a81u0)

theorem row32a81n1 : Block 32 81 1 :=
  after_row 81 31 (by decide) s32a81u0

theorem s32a82u0 : After 32 82 0 31 :=
  after_end 82 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a82u0)

theorem row32a82n1 : Block 32 82 1 :=
  after_row 82 31 (by decide) s32a82u0

theorem row32a81n2 : Block 32 81 2 :=
  @merge 32 81 1 1 row32a81n1 row32a82n1

theorem row32a80n3 : Block 32 80 3 :=
  @merge 32 80 1 2 row32a80n1 row32a81n2

theorem row32a78n5 : Block 32 78 5 :=
  @merge 32 78 2 3 row32a78n2 row32a80n3

theorem row32a74n9 : Block 32 74 9 :=
  @merge 32 74 4 5 row32a74n4 row32a78n5

theorem row32a66n17 : Block 32 66 17 :=
  @merge 32 66 8 9 row32a66n8 row32a74n9

theorem s32a83u0 : After 32 83 0 31 :=
  after_end 83 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a83u0)

theorem row32a83n1 : Block 32 83 1 :=
  after_row 83 31 (by decide) s32a83u0

theorem s32a84u0 : After 32 84 0 31 :=
  after_end 84 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a84u0)

theorem row32a84n1 : Block 32 84 1 :=
  after_row 84 31 (by decide) s32a84u0

theorem row32a83n2 : Block 32 83 2 :=
  @merge 32 83 1 1 row32a83n1 row32a84n1

theorem s32a85u0 : After 32 85 0 31 :=
  after_end 85 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a85u0)

theorem row32a85n1 : Block 32 85 1 :=
  after_row 85 31 (by decide) s32a85u0

theorem s32a86u0 : After 32 86 0 31 :=
  after_end 86 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a86u0)

theorem row32a86n1 : Block 32 86 1 :=
  after_row 86 31 (by decide) s32a86u0

theorem row32a85n2 : Block 32 85 2 :=
  @merge 32 85 1 1 row32a85n1 row32a86n1

theorem row32a83n4 : Block 32 83 4 :=
  @merge 32 83 2 2 row32a83n2 row32a85n2

theorem s32a87u0 : After 32 87 0 31 :=
  after_end 87 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a87u0)

theorem row32a87n1 : Block 32 87 1 :=
  after_row 87 31 (by decide) s32a87u0

theorem s32a88u0 : After 32 88 0 31 :=
  after_end 88 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a88u0)

theorem row32a88n1 : Block 32 88 1 :=
  after_row 88 31 (by decide) s32a88u0

theorem row32a87n2 : Block 32 87 2 :=
  @merge 32 87 1 1 row32a87n1 row32a88n1

theorem s32a89u0 : After 32 89 0 31 :=
  after_end 89 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a89u0)

theorem row32a89n1 : Block 32 89 1 :=
  after_row 89 31 (by decide) s32a89u0

theorem s32a90u0 : After 32 90 0 31 :=
  after_end 90 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a90u0)

theorem row32a90n1 : Block 32 90 1 :=
  after_row 90 31 (by decide) s32a90u0

theorem s32a91u0 : After 32 91 0 31 :=
  after_end 91 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a91u0)

theorem row32a91n1 : Block 32 91 1 :=
  after_row 91 31 (by decide) s32a91u0

theorem row32a90n2 : Block 32 90 2 :=
  @merge 32 90 1 1 row32a90n1 row32a91n1

theorem row32a89n3 : Block 32 89 3 :=
  @merge 32 89 1 2 row32a89n1 row32a90n2

theorem row32a87n5 : Block 32 87 5 :=
  @merge 32 87 2 3 row32a87n2 row32a89n3

theorem row32a83n9 : Block 32 83 9 :=
  @merge 32 83 4 5 row32a83n4 row32a87n5

theorem s32a92u0 : After 32 92 0 31 :=
  after_end 92 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a92u0)

theorem row32a92n1 : Block 32 92 1 :=
  after_row 92 31 (by decide) s32a92u0

theorem s32a93u0 : After 32 93 0 31 :=
  after_end 93 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a93u0)

theorem row32a93n1 : Block 32 93 1 :=
  after_row 93 31 (by decide) s32a93u0

theorem row32a92n2 : Block 32 92 2 :=
  @merge 32 92 1 1 row32a92n1 row32a93n1

theorem s32a94u0 : After 32 94 0 31 :=
  after_end 94 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a94u0)

theorem row32a94n1 : Block 32 94 1 :=
  after_row 94 31 (by decide) s32a94u0

theorem s32a95u0 : After 32 95 0 31 :=
  after_end 95 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a95u0)

theorem row32a95n1 : Block 32 95 1 :=
  after_row 95 31 (by decide) s32a95u0

theorem row32a94n2 : Block 32 94 2 :=
  @merge 32 94 1 1 row32a94n1 row32a95n1

theorem row32a92n4 : Block 32 92 4 :=
  @merge 32 92 2 2 row32a92n2 row32a94n2

theorem s32a96u0 : After 32 96 0 31 :=
  after_end 96 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a96u0)

theorem row32a96n1 : Block 32 96 1 :=
  after_row 96 31 (by decide) s32a96u0

theorem s32a97u0 : After 32 97 0 31 :=
  after_end 97 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a97u0)

theorem row32a97n1 : Block 32 97 1 :=
  after_row 97 31 (by decide) s32a97u0

theorem row32a96n2 : Block 32 96 2 :=
  @merge 32 96 1 1 row32a96n1 row32a97n1

theorem s32a98u0 : After 32 98 0 31 :=
  after_end 98 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a98u0)

theorem row32a98n1 : Block 32 98 1 :=
  after_row 98 31 (by decide) s32a98u0

theorem s32a99u0 : After 32 99 0 31 :=
  after_end 99 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a99u0)

theorem row32a99n1 : Block 32 99 1 :=
  after_row 99 31 (by decide) s32a99u0

theorem s32a100u0 : After 32 100 0 31 :=
  after_end 100 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a100u0)

theorem row32a100n1 : Block 32 100 1 :=
  after_row 100 31 (by decide) s32a100u0

theorem row32a99n2 : Block 32 99 2 :=
  @merge 32 99 1 1 row32a99n1 row32a100n1

theorem row32a98n3 : Block 32 98 3 :=
  @merge 32 98 1 2 row32a98n1 row32a99n2

theorem row32a96n5 : Block 32 96 5 :=
  @merge 32 96 2 3 row32a96n2 row32a98n3

theorem row32a92n9 : Block 32 92 9 :=
  @merge 32 92 4 5 row32a92n4 row32a96n5

theorem row32a83n18 : Block 32 83 18 :=
  @merge 32 83 9 9 row32a83n9 row32a92n9

theorem row32a66n35 : Block 32 66 35 :=
  @merge 32 66 17 18 row32a66n17 row32a83n18

theorem s32a101u0 : After 32 101 0 31 :=
  after_end 101 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a101u0)

theorem row32a101n1 : Block 32 101 1 :=
  after_row 101 31 (by decide) s32a101u0

theorem s32a102u0 : After 32 102 0 31 :=
  after_end 102 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a102u0)

theorem row32a102n1 : Block 32 102 1 :=
  after_row 102 31 (by decide) s32a102u0

theorem row32a101n2 : Block 32 101 2 :=
  @merge 32 101 1 1 row32a101n1 row32a102n1

theorem s32a103u0 : After 32 103 0 31 :=
  after_end 103 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a103u0)

theorem row32a103n1 : Block 32 103 1 :=
  after_row 103 31 (by decide) s32a103u0

theorem s32a104u0 : After 32 104 0 31 :=
  after_end 104 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a104u0)

theorem row32a104n1 : Block 32 104 1 :=
  after_row 104 31 (by decide) s32a104u0

theorem row32a103n2 : Block 32 103 2 :=
  @merge 32 103 1 1 row32a103n1 row32a104n1

theorem row32a101n4 : Block 32 101 4 :=
  @merge 32 101 2 2 row32a101n2 row32a103n2

theorem s32a105u0 : After 32 105 0 31 :=
  after_end 105 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a105u0)

theorem row32a105n1 : Block 32 105 1 :=
  after_row 105 31 (by decide) s32a105u0

theorem s32a106u0 : After 32 106 0 31 :=
  after_end 106 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a106u0)

theorem row32a106n1 : Block 32 106 1 :=
  after_row 106 31 (by decide) s32a106u0

theorem row32a105n2 : Block 32 105 2 :=
  @merge 32 105 1 1 row32a105n1 row32a106n1

theorem s32a107u0 : After 32 107 0 31 :=
  after_end 107 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a107u0)

theorem row32a107n1 : Block 32 107 1 :=
  after_row 107 31 (by decide) s32a107u0

theorem s32a108u0 : After 32 108 0 31 :=
  after_end 108 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a108u0)

theorem row32a108n1 : Block 32 108 1 :=
  after_row 108 31 (by decide) s32a108u0

theorem row32a107n2 : Block 32 107 2 :=
  @merge 32 107 1 1 row32a107n1 row32a108n1

theorem row32a105n4 : Block 32 105 4 :=
  @merge 32 105 2 2 row32a105n2 row32a107n2

theorem row32a101n8 : Block 32 101 8 :=
  @merge 32 101 4 4 row32a101n4 row32a105n4

theorem s32a109u0 : After 32 109 0 31 :=
  after_end 109 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a109u0)

theorem row32a109n1 : Block 32 109 1 :=
  after_row 109 31 (by decide) s32a109u0

theorem s32a110u0 : After 32 110 0 31 :=
  after_end 110 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a110u0)

theorem row32a110n1 : Block 32 110 1 :=
  after_row 110 31 (by decide) s32a110u0

theorem row32a109n2 : Block 32 109 2 :=
  @merge 32 109 1 1 row32a109n1 row32a110n1

theorem s32a111u0 : After 32 111 0 31 :=
  after_end 111 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a111u0)

theorem row32a111n1 : Block 32 111 1 :=
  after_row 111 31 (by decide) s32a111u0

theorem s32a112u0 : After 32 112 0 31 :=
  after_end 112 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a112u0)

theorem row32a112n1 : Block 32 112 1 :=
  after_row 112 31 (by decide) s32a112u0

theorem row32a111n2 : Block 32 111 2 :=
  @merge 32 111 1 1 row32a111n1 row32a112n1

theorem row32a109n4 : Block 32 109 4 :=
  @merge 32 109 2 2 row32a109n2 row32a111n2

theorem s32a113u0 : After 32 113 0 31 :=
  after_end 113 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a113u0)

theorem row32a113n1 : Block 32 113 1 :=
  after_row 113 31 (by decide) s32a113u0

theorem s32a114u0 : After 32 114 0 31 :=
  after_end 114 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a114u0)

theorem row32a114n1 : Block 32 114 1 :=
  after_row 114 31 (by decide) s32a114u0

theorem row32a113n2 : Block 32 113 2 :=
  @merge 32 113 1 1 row32a113n1 row32a114n1

theorem s32a115u0 : After 32 115 0 31 :=
  after_end 115 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a115u0)

theorem row32a115n1 : Block 32 115 1 :=
  after_row 115 31 (by decide) s32a115u0

theorem s32a116u0 : After 32 116 0 31 :=
  after_end 116 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a116u0)

theorem row32a116n1 : Block 32 116 1 :=
  after_row 116 31 (by decide) s32a116u0

theorem s32a117u0 : After 32 117 0 31 :=
  after_end 117 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a117u0)

theorem row32a117n1 : Block 32 117 1 :=
  after_row 117 31 (by decide) s32a117u0

theorem row32a116n2 : Block 32 116 2 :=
  @merge 32 116 1 1 row32a116n1 row32a117n1

theorem row32a115n3 : Block 32 115 3 :=
  @merge 32 115 1 2 row32a115n1 row32a116n2

theorem row32a113n5 : Block 32 113 5 :=
  @merge 32 113 2 3 row32a113n2 row32a115n3

theorem row32a109n9 : Block 32 109 9 :=
  @merge 32 109 4 5 row32a109n4 row32a113n5

theorem row32a101n17 : Block 32 101 17 :=
  @merge 32 101 8 9 row32a101n8 row32a109n9

theorem s32a118u0 : After 32 118 0 31 :=
  after_end 118 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a118u0)

theorem row32a118n1 : Block 32 118 1 :=
  after_row 118 31 (by decide) s32a118u0

theorem s32a119u0 : After 32 119 0 31 :=
  after_end 119 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a119u0)

theorem row32a119n1 : Block 32 119 1 :=
  after_row 119 31 (by decide) s32a119u0

theorem row32a118n2 : Block 32 118 2 :=
  @merge 32 118 1 1 row32a118n1 row32a119n1

theorem s32a120u0 : After 32 120 0 31 :=
  after_end 120 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a120u0)

theorem row32a120n1 : Block 32 120 1 :=
  after_row 120 31 (by decide) s32a120u0

theorem s32a121u0 : After 32 121 0 31 :=
  after_end 121 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a121u0)

theorem row32a121n1 : Block 32 121 1 :=
  after_row 121 31 (by decide) s32a121u0

theorem row32a120n2 : Block 32 120 2 :=
  @merge 32 120 1 1 row32a120n1 row32a121n1

theorem row32a118n4 : Block 32 118 4 :=
  @merge 32 118 2 2 row32a118n2 row32a120n2

theorem s32a122u0 : After 32 122 0 31 :=
  after_end 122 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a122u0)

theorem row32a122n1 : Block 32 122 1 :=
  after_row 122 31 (by decide) s32a122u0

theorem s32a123u0 : After 32 123 0 31 :=
  after_end 123 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a123u0)

theorem row32a123n1 : Block 32 123 1 :=
  after_row 123 31 (by decide) s32a123u0

theorem row32a122n2 : Block 32 122 2 :=
  @merge 32 122 1 1 row32a122n1 row32a123n1

theorem s32a124u0 : After 32 124 0 31 :=
  after_end 124 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a124u0)

theorem row32a124n1 : Block 32 124 1 :=
  after_row 124 31 (by decide) s32a124u0

theorem s32a125u0 : After 32 125 0 31 :=
  after_end 125 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a125u0)

theorem row32a125n1 : Block 32 125 1 :=
  after_row 125 31 (by decide) s32a125u0

theorem s32a126u0 : After 32 126 0 31 :=
  after_end 126 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a126u0)

theorem row32a126n1 : Block 32 126 1 :=
  after_row 126 31 (by decide) s32a126u0

theorem row32a125n2 : Block 32 125 2 :=
  @merge 32 125 1 1 row32a125n1 row32a126n1

theorem row32a124n3 : Block 32 124 3 :=
  @merge 32 124 1 2 row32a124n1 row32a125n2

theorem row32a122n5 : Block 32 122 5 :=
  @merge 32 122 2 3 row32a122n2 row32a124n3

theorem row32a118n9 : Block 32 118 9 :=
  @merge 32 118 4 5 row32a118n4 row32a122n5

theorem s32a127u0 : After 32 127 0 31 :=
  after_end 127 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a127u0)

theorem row32a127n1 : Block 32 127 1 :=
  after_row 127 31 (by decide) s32a127u0

theorem s32a128u0 : After 32 128 0 31 :=
  after_end 128 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a128u0)

theorem row32a128n1 : Block 32 128 1 :=
  after_row 128 31 (by decide) s32a128u0

theorem row32a127n2 : Block 32 127 2 :=
  @merge 32 127 1 1 row32a127n1 row32a128n1

theorem s32a129u0 : After 32 129 0 31 :=
  after_end 129 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a129u0)

theorem row32a129n1 : Block 32 129 1 :=
  after_row 129 31 (by decide) s32a129u0

theorem s32a130u0 : After 32 130 0 31 :=
  after_end 130 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a130u0)

theorem row32a130n1 : Block 32 130 1 :=
  after_row 130 31 (by decide) s32a130u0

theorem row32a129n2 : Block 32 129 2 :=
  @merge 32 129 1 1 row32a129n1 row32a130n1

theorem row32a127n4 : Block 32 127 4 :=
  @merge 32 127 2 2 row32a127n2 row32a129n2

theorem s32a131u0 : After 32 131 0 31 :=
  after_end 131 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a131u0)

theorem row32a131n1 : Block 32 131 1 :=
  after_row 131 31 (by decide) s32a131u0

theorem s32a132u0 : After 32 132 0 31 :=
  after_end 132 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a132u0)

theorem row32a132n1 : Block 32 132 1 :=
  after_row 132 31 (by decide) s32a132u0

theorem row32a131n2 : Block 32 131 2 :=
  @merge 32 131 1 1 row32a131n1 row32a132n1

theorem s32a133u0 : After 32 133 0 31 :=
  after_end 133 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a133u0)

theorem row32a133n1 : Block 32 133 1 :=
  after_row 133 31 (by decide) s32a133u0

theorem s32a134u0 : After 32 134 0 31 :=
  after_end 134 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a134u0)

theorem row32a134n1 : Block 32 134 1 :=
  after_row 134 31 (by decide) s32a134u0

theorem s32a135u0 : After 32 135 0 31 :=
  after_end 135 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a135u0)

theorem row32a135n1 : Block 32 135 1 :=
  after_row 135 31 (by decide) s32a135u0

theorem row32a134n2 : Block 32 134 2 :=
  @merge 32 134 1 1 row32a134n1 row32a135n1

theorem row32a133n3 : Block 32 133 3 :=
  @merge 32 133 1 2 row32a133n1 row32a134n2

theorem row32a131n5 : Block 32 131 5 :=
  @merge 32 131 2 3 row32a131n2 row32a133n3

theorem row32a127n9 : Block 32 127 9 :=
  @merge 32 127 4 5 row32a127n4 row32a131n5

theorem row32a118n18 : Block 32 118 18 :=
  @merge 32 118 9 9 row32a118n9 row32a127n9

theorem row32a101n35 : Block 32 101 35 :=
  @merge 32 101 17 18 row32a101n17 row32a118n18

theorem s32a136u0 : After 32 136 0 31 :=
  after_end 136 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a136u0)

theorem row32a136n1 : Block 32 136 1 :=
  after_row 136 31 (by decide) s32a136u0

theorem s32a137u0 : After 32 137 0 31 :=
  after_end 137 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a137u0)

theorem row32a137n1 : Block 32 137 1 :=
  after_row 137 31 (by decide) s32a137u0

theorem row32a136n2 : Block 32 136 2 :=
  @merge 32 136 1 1 row32a136n1 row32a137n1

theorem s32a138u0 : After 32 138 0 31 :=
  after_end 138 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a138u0)

theorem row32a138n1 : Block 32 138 1 :=
  after_row 138 31 (by decide) s32a138u0

theorem s32a139u0 : After 32 139 0 31 :=
  after_end 139 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a139u0)

theorem row32a139n1 : Block 32 139 1 :=
  after_row 139 31 (by decide) s32a139u0

theorem row32a138n2 : Block 32 138 2 :=
  @merge 32 138 1 1 row32a138n1 row32a139n1

theorem row32a136n4 : Block 32 136 4 :=
  @merge 32 136 2 2 row32a136n2 row32a138n2

theorem s32a140u0 : After 32 140 0 31 :=
  after_end 140 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a140u0)

theorem row32a140n1 : Block 32 140 1 :=
  after_row 140 31 (by decide) s32a140u0

theorem s32a141u0 : After 32 141 0 31 :=
  after_end 141 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a141u0)

theorem row32a141n1 : Block 32 141 1 :=
  after_row 141 31 (by decide) s32a141u0

theorem row32a140n2 : Block 32 140 2 :=
  @merge 32 140 1 1 row32a140n1 row32a141n1

theorem s32a142u0 : After 32 142 0 31 :=
  after_end 142 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a142u0)

theorem row32a142n1 : Block 32 142 1 :=
  after_row 142 31 (by decide) s32a142u0

theorem s32a143u0 : After 32 143 0 31 :=
  after_end 143 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a143u0)

theorem row32a143n1 : Block 32 143 1 :=
  after_row 143 31 (by decide) s32a143u0

theorem row32a142n2 : Block 32 142 2 :=
  @merge 32 142 1 1 row32a142n1 row32a143n1

theorem row32a140n4 : Block 32 140 4 :=
  @merge 32 140 2 2 row32a140n2 row32a142n2

theorem row32a136n8 : Block 32 136 8 :=
  @merge 32 136 4 4 row32a136n4 row32a140n4

theorem s32a144u0 : After 32 144 0 31 :=
  after_end 144 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a144u0)

theorem row32a144n1 : Block 32 144 1 :=
  after_row 144 31 (by decide) s32a144u0

theorem s32a145u0 : After 32 145 0 31 :=
  after_end 145 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a145u0)

theorem row32a145n1 : Block 32 145 1 :=
  after_row 145 31 (by decide) s32a145u0

theorem row32a144n2 : Block 32 144 2 :=
  @merge 32 144 1 1 row32a144n1 row32a145n1

theorem s32a146u0 : After 32 146 0 31 :=
  after_end 146 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a146u0)

theorem row32a146n1 : Block 32 146 1 :=
  after_row 146 31 (by decide) s32a146u0

theorem s32a147u0 : After 32 147 0 31 :=
  after_end 147 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a147u0)

theorem row32a147n1 : Block 32 147 1 :=
  after_row 147 31 (by decide) s32a147u0

theorem row32a146n2 : Block 32 146 2 :=
  @merge 32 146 1 1 row32a146n1 row32a147n1

theorem row32a144n4 : Block 32 144 4 :=
  @merge 32 144 2 2 row32a144n2 row32a146n2

theorem s32a148u0 : After 32 148 0 31 :=
  after_end 148 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a148u0)

theorem row32a148n1 : Block 32 148 1 :=
  after_row 148 31 (by decide) s32a148u0

theorem s32a149u0 : After 32 149 0 31 :=
  after_end 149 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a149u0)

theorem row32a149n1 : Block 32 149 1 :=
  after_row 149 31 (by decide) s32a149u0

theorem row32a148n2 : Block 32 148 2 :=
  @merge 32 148 1 1 row32a148n1 row32a149n1

theorem s32a150u0 : After 32 150 0 31 :=
  after_end 150 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a150u0)

theorem row32a150n1 : Block 32 150 1 :=
  after_row 150 31 (by decide) s32a150u0

theorem s32a151u0 : After 32 151 0 31 :=
  after_end 151 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a151u0)

theorem row32a151n1 : Block 32 151 1 :=
  after_row 151 31 (by decide) s32a151u0

theorem s32a152u0 : After 32 152 0 31 :=
  after_end 152 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a152u0)

theorem row32a152n1 : Block 32 152 1 :=
  after_row 152 31 (by decide) s32a152u0

theorem row32a151n2 : Block 32 151 2 :=
  @merge 32 151 1 1 row32a151n1 row32a152n1

theorem row32a150n3 : Block 32 150 3 :=
  @merge 32 150 1 2 row32a150n1 row32a151n2

theorem row32a148n5 : Block 32 148 5 :=
  @merge 32 148 2 3 row32a148n2 row32a150n3

theorem row32a144n9 : Block 32 144 9 :=
  @merge 32 144 4 5 row32a144n4 row32a148n5

theorem row32a136n17 : Block 32 136 17 :=
  @merge 32 136 8 9 row32a136n8 row32a144n9

theorem s32a153u0 : After 32 153 0 31 :=
  after_end 153 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a153u0)

theorem row32a153n1 : Block 32 153 1 :=
  after_row 153 31 (by decide) s32a153u0

theorem s32a154u0 : After 32 154 0 31 :=
  after_end 154 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a154u0)

theorem row32a154n1 : Block 32 154 1 :=
  after_row 154 31 (by decide) s32a154u0

theorem row32a153n2 : Block 32 153 2 :=
  @merge 32 153 1 1 row32a153n1 row32a154n1

theorem s32a155u0 : After 32 155 0 31 :=
  after_end 155 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a155u0)

theorem row32a155n1 : Block 32 155 1 :=
  after_row 155 31 (by decide) s32a155u0

theorem s32a156u0 : After 32 156 0 31 :=
  after_end 156 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a156u0)

theorem row32a156n1 : Block 32 156 1 :=
  after_row 156 31 (by decide) s32a156u0

theorem row32a155n2 : Block 32 155 2 :=
  @merge 32 155 1 1 row32a155n1 row32a156n1

theorem row32a153n4 : Block 32 153 4 :=
  @merge 32 153 2 2 row32a153n2 row32a155n2

theorem s32a157u0 : After 32 157 0 31 :=
  after_end 157 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a157u0)

theorem row32a157n1 : Block 32 157 1 :=
  after_row 157 31 (by decide) s32a157u0

theorem s32a158u0 : After 32 158 0 31 :=
  after_end 158 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a158u0)

theorem row32a158n1 : Block 32 158 1 :=
  after_row 158 31 (by decide) s32a158u0

theorem row32a157n2 : Block 32 157 2 :=
  @merge 32 157 1 1 row32a157n1 row32a158n1

theorem s32a159u0 : After 32 159 0 31 :=
  after_end 159 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a159u0)

theorem row32a159n1 : Block 32 159 1 :=
  after_row 159 31 (by decide) s32a159u0

theorem s32a160u0 : After 32 160 0 31 :=
  after_end 160 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a160u0)

theorem row32a160n1 : Block 32 160 1 :=
  after_row 160 31 (by decide) s32a160u0

theorem s32a161u0 : After 32 161 0 31 :=
  after_end 161 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a161u0)

theorem row32a161n1 : Block 32 161 1 :=
  after_row 161 31 (by decide) s32a161u0

theorem row32a160n2 : Block 32 160 2 :=
  @merge 32 160 1 1 row32a160n1 row32a161n1

theorem row32a159n3 : Block 32 159 3 :=
  @merge 32 159 1 2 row32a159n1 row32a160n2

theorem row32a157n5 : Block 32 157 5 :=
  @merge 32 157 2 3 row32a157n2 row32a159n3

theorem row32a153n9 : Block 32 153 9 :=
  @merge 32 153 4 5 row32a153n4 row32a157n5

theorem s32a162u0 : After 32 162 0 31 :=
  after_end 162 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a162u0)

theorem row32a162n1 : Block 32 162 1 :=
  after_row 162 31 (by decide) s32a162u0

theorem s32a163u0 : After 32 163 0 31 :=
  after_end 163 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a163u0)

theorem row32a163n1 : Block 32 163 1 :=
  after_row 163 31 (by decide) s32a163u0

theorem row32a162n2 : Block 32 162 2 :=
  @merge 32 162 1 1 row32a162n1 row32a163n1

theorem s32a164u0 : After 32 164 0 31 :=
  after_end 164 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a164u0)

theorem row32a164n1 : Block 32 164 1 :=
  after_row 164 31 (by decide) s32a164u0

theorem s32a165u0 : After 32 165 0 31 :=
  after_end 165 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a165u0)

theorem row32a165n1 : Block 32 165 1 :=
  after_row 165 31 (by decide) s32a165u0

theorem row32a164n2 : Block 32 164 2 :=
  @merge 32 164 1 1 row32a164n1 row32a165n1

theorem row32a162n4 : Block 32 162 4 :=
  @merge 32 162 2 2 row32a162n2 row32a164n2

theorem s32a166u0 : After 32 166 0 31 :=
  after_end 166 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a166u0)

theorem row32a166n1 : Block 32 166 1 :=
  after_row 166 31 (by decide) s32a166u0

theorem s32a167u0 : After 32 167 0 31 :=
  after_end 167 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a167u0)

theorem row32a167n1 : Block 32 167 1 :=
  after_row 167 31 (by decide) s32a167u0

theorem row32a166n2 : Block 32 166 2 :=
  @merge 32 166 1 1 row32a166n1 row32a167n1

theorem s32a168u0 : After 32 168 0 31 :=
  after_end 168 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a168u0)

theorem row32a168n1 : Block 32 168 1 :=
  after_row 168 31 (by decide) s32a168u0

theorem s32a169u0 : After 32 169 0 31 :=
  after_end 169 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a169u0)

theorem row32a169n1 : Block 32 169 1 :=
  after_row 169 31 (by decide) s32a169u0

theorem s32a170u0 : After 32 170 0 31 :=
  after_end 170 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a170u0)

theorem row32a170n1 : Block 32 170 1 :=
  after_row 170 31 (by decide) s32a170u0

theorem row32a169n2 : Block 32 169 2 :=
  @merge 32 169 1 1 row32a169n1 row32a170n1

theorem row32a168n3 : Block 32 168 3 :=
  @merge 32 168 1 2 row32a168n1 row32a169n2

theorem row32a166n5 : Block 32 166 5 :=
  @merge 32 166 2 3 row32a166n2 row32a168n3

theorem row32a162n9 : Block 32 162 9 :=
  @merge 32 162 4 5 row32a162n4 row32a166n5

theorem row32a153n18 : Block 32 153 18 :=
  @merge 32 153 9 9 row32a153n9 row32a162n9

theorem row32a136n35 : Block 32 136 35 :=
  @merge 32 136 17 18 row32a136n17 row32a153n18

theorem s32a171u0 : After 32 171 0 31 :=
  after_end 171 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a171u0)

theorem row32a171n1 : Block 32 171 1 :=
  after_row 171 31 (by decide) s32a171u0

theorem s32a172u0 : After 32 172 0 31 :=
  after_end 172 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a172u0)

theorem row32a172n1 : Block 32 172 1 :=
  after_row 172 31 (by decide) s32a172u0

theorem row32a171n2 : Block 32 171 2 :=
  @merge 32 171 1 1 row32a171n1 row32a172n1

theorem s32a173u0 : After 32 173 0 31 :=
  after_end 173 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a173u0)

theorem row32a173n1 : Block 32 173 1 :=
  after_row 173 31 (by decide) s32a173u0

theorem s32a174u0 : After 32 174 0 31 :=
  after_end 174 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a174u0)

theorem row32a174n1 : Block 32 174 1 :=
  after_row 174 31 (by decide) s32a174u0

theorem row32a173n2 : Block 32 173 2 :=
  @merge 32 173 1 1 row32a173n1 row32a174n1

theorem row32a171n4 : Block 32 171 4 :=
  @merge 32 171 2 2 row32a171n2 row32a173n2

theorem s32a175u0 : After 32 175 0 31 :=
  after_end 175 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a175u0)

theorem row32a175n1 : Block 32 175 1 :=
  after_row 175 31 (by decide) s32a175u0

theorem s32a176u0 : After 32 176 0 31 :=
  after_end 176 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a176u0)

theorem row32a176n1 : Block 32 176 1 :=
  after_row 176 31 (by decide) s32a176u0

theorem row32a175n2 : Block 32 175 2 :=
  @merge 32 175 1 1 row32a175n1 row32a176n1

theorem s32a177u0 : After 32 177 0 31 :=
  after_end 177 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a177u0)

theorem row32a177n1 : Block 32 177 1 :=
  after_row 177 31 (by decide) s32a177u0

theorem s32a178u0 : After 32 178 0 31 :=
  after_end 178 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a178u0)

theorem row32a178n1 : Block 32 178 1 :=
  after_row 178 31 (by decide) s32a178u0

theorem row32a177n2 : Block 32 177 2 :=
  @merge 32 177 1 1 row32a177n1 row32a178n1

theorem row32a175n4 : Block 32 175 4 :=
  @merge 32 175 2 2 row32a175n2 row32a177n2

theorem row32a171n8 : Block 32 171 8 :=
  @merge 32 171 4 4 row32a171n4 row32a175n4

theorem s32a179u0 : After 32 179 0 31 :=
  after_end 179 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a179u0)

theorem row32a179n1 : Block 32 179 1 :=
  after_row 179 31 (by decide) s32a179u0

theorem s32a180u0 : After 32 180 0 31 :=
  after_end 180 0 31 (by decide) (by decide) (Light.liftFew Light.cs32a180u0)

theorem row32a180n1 : Block 32 180 1 :=
  after_row 180 31 (by decide) s32a180u0

theorem row32a179n2 : Block 32 179 2 :=
  @merge 32 179 1 1 row32a179n1 row32a180n1

theorem s32a181u11 : After 32 181 11 20 :=
  after_end 181 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a181u11)

theorem s32a181u0 : After 32 181 0 31 :=
  after_step 181 0 20 10 (by decide) (by decide) (Light.liftEarly Light.cs32a181u0) s32a181u11

theorem row32a181n1 : Block 32 181 1 :=
  after_row 181 31 (by decide) s32a181u0

theorem s32a182u11 : After 32 182 11 20 :=
  after_end 182 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a182u11)

theorem s32a182u0 : After 32 182 0 31 :=
  after_step 182 0 20 10 (by decide) (by decide) (Light.liftEarly Light.cs32a182u0) s32a182u11

theorem row32a182n1 : Block 32 182 1 :=
  after_row 182 31 (by decide) s32a182u0

theorem row32a181n2 : Block 32 181 2 :=
  @merge 32 181 1 1 row32a181n1 row32a182n1

theorem row32a179n4 : Block 32 179 4 :=
  @merge 32 179 2 2 row32a179n2 row32a181n2

theorem s32a183u11 : After 32 183 11 20 :=
  after_end 183 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a183u11)

theorem s32a183u0 : After 32 183 0 31 :=
  after_step 183 0 20 10 (by decide) (by decide) (Light.liftEarly Light.cs32a183u0) s32a183u11

theorem row32a183n1 : Block 32 183 1 :=
  after_row 183 31 (by decide) s32a183u0

theorem s32a184u11 : After 32 184 11 20 :=
  after_end 184 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a184u11)

theorem s32a184u0 : After 32 184 0 31 :=
  after_step 184 0 20 10 (by decide) (by decide) (Light.liftEarly Light.cs32a184u0) s32a184u11

theorem row32a184n1 : Block 32 184 1 :=
  after_row 184 31 (by decide) s32a184u0

theorem row32a183n2 : Block 32 183 2 :=
  @merge 32 183 1 1 row32a183n1 row32a184n1

theorem s32a185u11 : After 32 185 11 20 :=
  after_end 185 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a185u11)

theorem s32a185u0 : After 32 185 0 31 :=
  after_step 185 0 20 10 (by decide) (by decide) (Light.liftEarly Light.cs32a185u0) s32a185u11

theorem row32a185n1 : Block 32 185 1 :=
  after_row 185 31 (by decide) s32a185u0

theorem s32a186u11 : After 32 186 11 20 :=
  after_end 186 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a186u11)

theorem s32a186u0 : After 32 186 0 31 :=
  after_step 186 0 20 10 (by decide) (by decide) (Light.liftEarly Light.cs32a186u0) s32a186u11

theorem row32a186n1 : Block 32 186 1 :=
  after_row 186 31 (by decide) s32a186u0

theorem s32a187u10 : After 32 187 10 21 :=
  after_end 187 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a187u10)

theorem s32a187u0 : After 32 187 0 31 :=
  after_step 187 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a187u0) s32a187u10

theorem row32a187n1 : Block 32 187 1 :=
  after_row 187 31 (by decide) s32a187u0

theorem row32a186n2 : Block 32 186 2 :=
  @merge 32 186 1 1 row32a186n1 row32a187n1

theorem row32a185n3 : Block 32 185 3 :=
  @merge 32 185 1 2 row32a185n1 row32a186n2

theorem row32a183n5 : Block 32 183 5 :=
  @merge 32 183 2 3 row32a183n2 row32a185n3

theorem row32a179n9 : Block 32 179 9 :=
  @merge 32 179 4 5 row32a179n4 row32a183n5

theorem row32a171n17 : Block 32 171 17 :=
  @merge 32 171 8 9 row32a171n8 row32a179n9

theorem s32a188u10 : After 32 188 10 21 :=
  after_end 188 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a188u10)

theorem s32a188u0 : After 32 188 0 31 :=
  after_step 188 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a188u0) s32a188u10

theorem row32a188n1 : Block 32 188 1 :=
  after_row 188 31 (by decide) s32a188u0

theorem s32a189u10 : After 32 189 10 21 :=
  after_end 189 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a189u10)

theorem s32a189u0 : After 32 189 0 31 :=
  after_step 189 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a189u0) s32a189u10

theorem row32a189n1 : Block 32 189 1 :=
  after_row 189 31 (by decide) s32a189u0

theorem row32a188n2 : Block 32 188 2 :=
  @merge 32 188 1 1 row32a188n1 row32a189n1

theorem s32a190u10 : After 32 190 10 21 :=
  after_end 190 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a190u10)

theorem s32a190u0 : After 32 190 0 31 :=
  after_step 190 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a190u0) s32a190u10

theorem row32a190n1 : Block 32 190 1 :=
  after_row 190 31 (by decide) s32a190u0

theorem s32a191u10 : After 32 191 10 21 :=
  after_end 191 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a191u10)

theorem s32a191u0 : After 32 191 0 31 :=
  after_step 191 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a191u0) s32a191u10

theorem row32a191n1 : Block 32 191 1 :=
  after_row 191 31 (by decide) s32a191u0

theorem row32a190n2 : Block 32 190 2 :=
  @merge 32 190 1 1 row32a190n1 row32a191n1

theorem row32a188n4 : Block 32 188 4 :=
  @merge 32 188 2 2 row32a188n2 row32a190n2

theorem s32a192u10 : After 32 192 10 21 :=
  after_end 192 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a192u10)

theorem s32a192u0 : After 32 192 0 31 :=
  after_step 192 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a192u0) s32a192u10

theorem row32a192n1 : Block 32 192 1 :=
  after_row 192 31 (by decide) s32a192u0

theorem s32a193u10 : After 32 193 10 21 :=
  after_end 193 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a193u10)

theorem s32a193u0 : After 32 193 0 31 :=
  after_step 193 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a193u0) s32a193u10

theorem row32a193n1 : Block 32 193 1 :=
  after_row 193 31 (by decide) s32a193u0

theorem row32a192n2 : Block 32 192 2 :=
  @merge 32 192 1 1 row32a192n1 row32a193n1

theorem s32a194u10 : After 32 194 10 21 :=
  after_end 194 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a194u10)

theorem s32a194u0 : After 32 194 0 31 :=
  after_step 194 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a194u0) s32a194u10

theorem row32a194n1 : Block 32 194 1 :=
  after_row 194 31 (by decide) s32a194u0

theorem s32a195u10 : After 32 195 10 21 :=
  after_end 195 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a195u10)

theorem s32a195u0 : After 32 195 0 31 :=
  after_step 195 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a195u0) s32a195u10

theorem row32a195n1 : Block 32 195 1 :=
  after_row 195 31 (by decide) s32a195u0

theorem s32a196u10 : After 32 196 10 21 :=
  after_end 196 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a196u10)

theorem s32a196u0 : After 32 196 0 31 :=
  after_step 196 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a196u0) s32a196u10

theorem row32a196n1 : Block 32 196 1 :=
  after_row 196 31 (by decide) s32a196u0

theorem row32a195n2 : Block 32 195 2 :=
  @merge 32 195 1 1 row32a195n1 row32a196n1

theorem row32a194n3 : Block 32 194 3 :=
  @merge 32 194 1 2 row32a194n1 row32a195n2

theorem row32a192n5 : Block 32 192 5 :=
  @merge 32 192 2 3 row32a192n2 row32a194n3

theorem row32a188n9 : Block 32 188 9 :=
  @merge 32 188 4 5 row32a188n4 row32a192n5

theorem s32a197u10 : After 32 197 10 21 :=
  after_end 197 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a197u10)

theorem s32a197u0 : After 32 197 0 31 :=
  after_step 197 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a197u0) s32a197u10

theorem row32a197n1 : Block 32 197 1 :=
  after_row 197 31 (by decide) s32a197u0

theorem s32a198u10 : After 32 198 10 21 :=
  after_end 198 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a198u10)

theorem s32a198u0 : After 32 198 0 31 :=
  after_step 198 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a198u0) s32a198u10

theorem row32a198n1 : Block 32 198 1 :=
  after_row 198 31 (by decide) s32a198u0

theorem row32a197n2 : Block 32 197 2 :=
  @merge 32 197 1 1 row32a197n1 row32a198n1

theorem s32a199u10 : After 32 199 10 21 :=
  after_end 199 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a199u10)

theorem s32a199u0 : After 32 199 0 31 :=
  after_step 199 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a199u0) s32a199u10

theorem row32a199n1 : Block 32 199 1 :=
  after_row 199 31 (by decide) s32a199u0

theorem s32a200u10 : After 32 200 10 21 :=
  after_end 200 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a200u10)

theorem s32a200u0 : After 32 200 0 31 :=
  after_step 200 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a200u0) s32a200u10

theorem row32a200n1 : Block 32 200 1 :=
  after_row 200 31 (by decide) s32a200u0

theorem row32a199n2 : Block 32 199 2 :=
  @merge 32 199 1 1 row32a199n1 row32a200n1

theorem row32a197n4 : Block 32 197 4 :=
  @merge 32 197 2 2 row32a197n2 row32a199n2

theorem s32a201u10 : After 32 201 10 21 :=
  after_end 201 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a201u10)

theorem s32a201u0 : After 32 201 0 31 :=
  after_step 201 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a201u0) s32a201u10

theorem row32a201n1 : Block 32 201 1 :=
  after_row 201 31 (by decide) s32a201u0

theorem s32a202u10 : After 32 202 10 21 :=
  after_end 202 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a202u10)

theorem s32a202u0 : After 32 202 0 31 :=
  after_step 202 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a202u0) s32a202u10

theorem row32a202n1 : Block 32 202 1 :=
  after_row 202 31 (by decide) s32a202u0

theorem row32a201n2 : Block 32 201 2 :=
  @merge 32 201 1 1 row32a201n1 row32a202n1

theorem s32a203u10 : After 32 203 10 21 :=
  after_end 203 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a203u10)

theorem s32a203u0 : After 32 203 0 31 :=
  after_step 203 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a203u0) s32a203u10

theorem row32a203n1 : Block 32 203 1 :=
  after_row 203 31 (by decide) s32a203u0

theorem s32a204u10 : After 32 204 10 21 :=
  after_end 204 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a204u10)

theorem s32a204u0 : After 32 204 0 31 :=
  after_step 204 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a204u0) s32a204u10

theorem row32a204n1 : Block 32 204 1 :=
  after_row 204 31 (by decide) s32a204u0

theorem s32a205u10 : After 32 205 10 21 :=
  after_end 205 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a205u10)

theorem s32a205u0 : After 32 205 0 31 :=
  after_step 205 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a205u0) s32a205u10

theorem row32a205n1 : Block 32 205 1 :=
  after_row 205 31 (by decide) s32a205u0

theorem row32a204n2 : Block 32 204 2 :=
  @merge 32 204 1 1 row32a204n1 row32a205n1

theorem row32a203n3 : Block 32 203 3 :=
  @merge 32 203 1 2 row32a203n1 row32a204n2

theorem row32a201n5 : Block 32 201 5 :=
  @merge 32 201 2 3 row32a201n2 row32a203n3

theorem row32a197n9 : Block 32 197 9 :=
  @merge 32 197 4 5 row32a197n4 row32a201n5

theorem row32a188n18 : Block 32 188 18 :=
  @merge 32 188 9 9 row32a188n9 row32a197n9

theorem row32a171n35 : Block 32 171 35 :=
  @merge 32 171 17 18 row32a171n17 row32a188n18

theorem s32a206u10 : After 32 206 10 21 :=
  after_end 206 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a206u10)

theorem s32a206u0 : After 32 206 0 31 :=
  after_step 206 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a206u0) s32a206u10

theorem row32a206n1 : Block 32 206 1 :=
  after_row 206 31 (by decide) s32a206u0

theorem s32a207u10 : After 32 207 10 21 :=
  after_end 207 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a207u10)

theorem s32a207u0 : After 32 207 0 31 :=
  after_step 207 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a207u0) s32a207u10

theorem row32a207n1 : Block 32 207 1 :=
  after_row 207 31 (by decide) s32a207u0

theorem row32a206n2 : Block 32 206 2 :=
  @merge 32 206 1 1 row32a206n1 row32a207n1

theorem s32a208u10 : After 32 208 10 21 :=
  after_end 208 10 21 (by decide) (by decide) (Light.liftFew Light.cs32a208u10)

theorem s32a208u0 : After 32 208 0 31 :=
  after_step 208 0 21 9 (by decide) (by decide) (Light.liftEarly Light.cs32a208u0) s32a208u10

theorem row32a208n1 : Block 32 208 1 :=
  after_row 208 31 (by decide) s32a208u0

theorem s32a209u9 : After 32 209 9 22 :=
  after_end 209 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a209u9)

theorem s32a209u0 : After 32 209 0 31 :=
  after_step 209 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a209u0) s32a209u9

theorem row32a209n1 : Block 32 209 1 :=
  after_row 209 31 (by decide) s32a209u0

theorem row32a208n2 : Block 32 208 2 :=
  @merge 32 208 1 1 row32a208n1 row32a209n1

theorem row32a206n4 : Block 32 206 4 :=
  @merge 32 206 2 2 row32a206n2 row32a208n2

theorem s32a210u9 : After 32 210 9 22 :=
  after_end 210 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a210u9)

theorem s32a210u0 : After 32 210 0 31 :=
  after_step 210 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a210u0) s32a210u9

theorem row32a210n1 : Block 32 210 1 :=
  after_row 210 31 (by decide) s32a210u0

theorem s32a211u9 : After 32 211 9 22 :=
  after_end 211 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a211u9)

theorem s32a211u0 : After 32 211 0 31 :=
  after_step 211 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a211u0) s32a211u9

theorem row32a211n1 : Block 32 211 1 :=
  after_row 211 31 (by decide) s32a211u0

theorem row32a210n2 : Block 32 210 2 :=
  @merge 32 210 1 1 row32a210n1 row32a211n1

theorem s32a212u9 : After 32 212 9 22 :=
  after_end 212 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a212u9)

theorem s32a212u0 : After 32 212 0 31 :=
  after_step 212 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a212u0) s32a212u9

theorem row32a212n1 : Block 32 212 1 :=
  after_row 212 31 (by decide) s32a212u0

theorem s32a213u9 : After 32 213 9 22 :=
  after_end 213 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a213u9)

theorem s32a213u0 : After 32 213 0 31 :=
  after_step 213 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a213u0) s32a213u9

theorem row32a213n1 : Block 32 213 1 :=
  after_row 213 31 (by decide) s32a213u0

theorem row32a212n2 : Block 32 212 2 :=
  @merge 32 212 1 1 row32a212n1 row32a213n1

theorem row32a210n4 : Block 32 210 4 :=
  @merge 32 210 2 2 row32a210n2 row32a212n2

theorem row32a206n8 : Block 32 206 8 :=
  @merge 32 206 4 4 row32a206n4 row32a210n4

theorem s32a214u9 : After 32 214 9 22 :=
  after_end 214 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a214u9)

theorem s32a214u0 : After 32 214 0 31 :=
  after_step 214 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a214u0) s32a214u9

theorem row32a214n1 : Block 32 214 1 :=
  after_row 214 31 (by decide) s32a214u0

theorem s32a215u9 : After 32 215 9 22 :=
  after_end 215 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a215u9)

theorem s32a215u0 : After 32 215 0 31 :=
  after_step 215 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a215u0) s32a215u9

theorem row32a215n1 : Block 32 215 1 :=
  after_row 215 31 (by decide) s32a215u0

theorem row32a214n2 : Block 32 214 2 :=
  @merge 32 214 1 1 row32a214n1 row32a215n1

theorem s32a216u9 : After 32 216 9 22 :=
  after_end 216 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a216u9)

theorem s32a216u0 : After 32 216 0 31 :=
  after_step 216 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a216u0) s32a216u9

theorem row32a216n1 : Block 32 216 1 :=
  after_row 216 31 (by decide) s32a216u0

theorem s32a217u9 : After 32 217 9 22 :=
  after_end 217 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a217u9)

theorem s32a217u0 : After 32 217 0 31 :=
  after_step 217 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a217u0) s32a217u9

theorem row32a217n1 : Block 32 217 1 :=
  after_row 217 31 (by decide) s32a217u0

theorem row32a216n2 : Block 32 216 2 :=
  @merge 32 216 1 1 row32a216n1 row32a217n1

theorem row32a214n4 : Block 32 214 4 :=
  @merge 32 214 2 2 row32a214n2 row32a216n2

theorem s32a218u9 : After 32 218 9 22 :=
  after_end 218 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a218u9)

theorem s32a218u0 : After 32 218 0 31 :=
  after_step 218 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a218u0) s32a218u9

theorem row32a218n1 : Block 32 218 1 :=
  after_row 218 31 (by decide) s32a218u0

theorem s32a219u9 : After 32 219 9 22 :=
  after_end 219 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a219u9)

theorem s32a219u0 : After 32 219 0 31 :=
  after_step 219 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a219u0) s32a219u9

theorem row32a219n1 : Block 32 219 1 :=
  after_row 219 31 (by decide) s32a219u0

theorem row32a218n2 : Block 32 218 2 :=
  @merge 32 218 1 1 row32a218n1 row32a219n1

theorem s32a220u9 : After 32 220 9 22 :=
  after_end 220 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a220u9)

theorem s32a220u0 : After 32 220 0 31 :=
  after_step 220 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a220u0) s32a220u9

theorem row32a220n1 : Block 32 220 1 :=
  after_row 220 31 (by decide) s32a220u0

theorem s32a221u9 : After 32 221 9 22 :=
  after_end 221 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a221u9)

theorem s32a221u0 : After 32 221 0 31 :=
  after_step 221 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a221u0) s32a221u9

theorem row32a221n1 : Block 32 221 1 :=
  after_row 221 31 (by decide) s32a221u0

theorem s32a222u9 : After 32 222 9 22 :=
  after_end 222 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a222u9)

theorem s32a222u0 : After 32 222 0 31 :=
  after_step 222 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a222u0) s32a222u9

theorem row32a222n1 : Block 32 222 1 :=
  after_row 222 31 (by decide) s32a222u0

theorem row32a221n2 : Block 32 221 2 :=
  @merge 32 221 1 1 row32a221n1 row32a222n1

theorem row32a220n3 : Block 32 220 3 :=
  @merge 32 220 1 2 row32a220n1 row32a221n2

theorem row32a218n5 : Block 32 218 5 :=
  @merge 32 218 2 3 row32a218n2 row32a220n3

theorem row32a214n9 : Block 32 214 9 :=
  @merge 32 214 4 5 row32a214n4 row32a218n5

theorem row32a206n17 : Block 32 206 17 :=
  @merge 32 206 8 9 row32a206n8 row32a214n9

theorem s32a223u9 : After 32 223 9 22 :=
  after_end 223 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a223u9)

theorem s32a223u0 : After 32 223 0 31 :=
  after_step 223 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a223u0) s32a223u9

theorem row32a223n1 : Block 32 223 1 :=
  after_row 223 31 (by decide) s32a223u0

theorem s32a224u9 : After 32 224 9 22 :=
  after_end 224 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a224u9)

theorem s32a224u0 : After 32 224 0 31 :=
  after_step 224 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a224u0) s32a224u9

theorem row32a224n1 : Block 32 224 1 :=
  after_row 224 31 (by decide) s32a224u0

theorem row32a223n2 : Block 32 223 2 :=
  @merge 32 223 1 1 row32a223n1 row32a224n1

theorem s32a225u9 : After 32 225 9 22 :=
  after_end 225 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a225u9)

theorem s32a225u0 : After 32 225 0 31 :=
  after_step 225 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a225u0) s32a225u9

theorem row32a225n1 : Block 32 225 1 :=
  after_row 225 31 (by decide) s32a225u0

theorem s32a226u9 : After 32 226 9 22 :=
  after_end 226 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a226u9)

theorem s32a226u0 : After 32 226 0 31 :=
  after_step 226 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a226u0) s32a226u9

theorem row32a226n1 : Block 32 226 1 :=
  after_row 226 31 (by decide) s32a226u0

theorem row32a225n2 : Block 32 225 2 :=
  @merge 32 225 1 1 row32a225n1 row32a226n1

theorem row32a223n4 : Block 32 223 4 :=
  @merge 32 223 2 2 row32a223n2 row32a225n2

theorem s32a227u9 : After 32 227 9 22 :=
  after_end 227 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a227u9)

theorem s32a227u0 : After 32 227 0 31 :=
  after_step 227 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a227u0) s32a227u9

theorem row32a227n1 : Block 32 227 1 :=
  after_row 227 31 (by decide) s32a227u0

theorem s32a228u9 : After 32 228 9 22 :=
  after_end 228 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a228u9)

theorem s32a228u0 : After 32 228 0 31 :=
  after_step 228 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a228u0) s32a228u9

theorem row32a228n1 : Block 32 228 1 :=
  after_row 228 31 (by decide) s32a228u0

theorem row32a227n2 : Block 32 227 2 :=
  @merge 32 227 1 1 row32a227n1 row32a228n1

theorem s32a229u9 : After 32 229 9 22 :=
  after_end 229 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a229u9)

theorem s32a229u0 : After 32 229 0 31 :=
  after_step 229 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a229u0) s32a229u9

theorem row32a229n1 : Block 32 229 1 :=
  after_row 229 31 (by decide) s32a229u0

theorem s32a230u9 : After 32 230 9 22 :=
  after_end 230 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a230u9)

theorem s32a230u0 : After 32 230 0 31 :=
  after_step 230 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a230u0) s32a230u9

theorem row32a230n1 : Block 32 230 1 :=
  after_row 230 31 (by decide) s32a230u0

theorem s32a231u9 : After 32 231 9 22 :=
  after_end 231 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a231u9)

theorem s32a231u0 : After 32 231 0 31 :=
  after_step 231 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a231u0) s32a231u9

theorem row32a231n1 : Block 32 231 1 :=
  after_row 231 31 (by decide) s32a231u0

theorem row32a230n2 : Block 32 230 2 :=
  @merge 32 230 1 1 row32a230n1 row32a231n1

theorem row32a229n3 : Block 32 229 3 :=
  @merge 32 229 1 2 row32a229n1 row32a230n2

theorem row32a227n5 : Block 32 227 5 :=
  @merge 32 227 2 3 row32a227n2 row32a229n3

theorem row32a223n9 : Block 32 223 9 :=
  @merge 32 223 4 5 row32a223n4 row32a227n5

theorem s32a232u9 : After 32 232 9 22 :=
  after_end 232 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a232u9)

theorem s32a232u0 : After 32 232 0 31 :=
  after_step 232 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a232u0) s32a232u9

theorem row32a232n1 : Block 32 232 1 :=
  after_row 232 31 (by decide) s32a232u0

theorem s32a233u9 : After 32 233 9 22 :=
  after_end 233 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a233u9)

theorem s32a233u0 : After 32 233 0 31 :=
  after_step 233 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a233u0) s32a233u9

theorem row32a233n1 : Block 32 233 1 :=
  after_row 233 31 (by decide) s32a233u0

theorem row32a232n2 : Block 32 232 2 :=
  @merge 32 232 1 1 row32a232n1 row32a233n1

theorem s32a234u9 : After 32 234 9 22 :=
  after_end 234 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a234u9)

theorem s32a234u0 : After 32 234 0 31 :=
  after_step 234 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a234u0) s32a234u9

theorem row32a234n1 : Block 32 234 1 :=
  after_row 234 31 (by decide) s32a234u0

theorem s32a235u9 : After 32 235 9 22 :=
  after_end 235 9 22 (by decide) (by decide) (Light.liftFew Light.cs32a235u9)

theorem s32a235u0 : After 32 235 0 31 :=
  after_step 235 0 22 8 (by decide) (by decide) (Light.liftEarly Light.cs32a235u0) s32a235u9

theorem row32a235n1 : Block 32 235 1 :=
  after_row 235 31 (by decide) s32a235u0

theorem row32a234n2 : Block 32 234 2 :=
  @merge 32 234 1 1 row32a234n1 row32a235n1

theorem row32a232n4 : Block 32 232 4 :=
  @merge 32 232 2 2 row32a232n2 row32a234n2

theorem s32a236u8 : After 32 236 8 23 :=
  after_end 236 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a236u8)

theorem s32a236u0 : After 32 236 0 31 :=
  after_step 236 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a236u0) s32a236u8

theorem row32a236n1 : Block 32 236 1 :=
  after_row 236 31 (by decide) s32a236u0

theorem s32a237u8 : After 32 237 8 23 :=
  after_end 237 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a237u8)

theorem s32a237u0 : After 32 237 0 31 :=
  after_step 237 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a237u0) s32a237u8

theorem row32a237n1 : Block 32 237 1 :=
  after_row 237 31 (by decide) s32a237u0

theorem row32a236n2 : Block 32 236 2 :=
  @merge 32 236 1 1 row32a236n1 row32a237n1

theorem s32a238u8 : After 32 238 8 23 :=
  after_end 238 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a238u8)

theorem s32a238u0 : After 32 238 0 31 :=
  after_step 238 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a238u0) s32a238u8

theorem row32a238n1 : Block 32 238 1 :=
  after_row 238 31 (by decide) s32a238u0

theorem s32a239u8 : After 32 239 8 23 :=
  after_end 239 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a239u8)

theorem s32a239u0 : After 32 239 0 31 :=
  after_step 239 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a239u0) s32a239u8

theorem row32a239n1 : Block 32 239 1 :=
  after_row 239 31 (by decide) s32a239u0

theorem s32a240u8 : After 32 240 8 23 :=
  after_end 240 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a240u8)

theorem s32a240u0 : After 32 240 0 31 :=
  after_step 240 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a240u0) s32a240u8

theorem row32a240n1 : Block 32 240 1 :=
  after_row 240 31 (by decide) s32a240u0

theorem row32a239n2 : Block 32 239 2 :=
  @merge 32 239 1 1 row32a239n1 row32a240n1

theorem row32a238n3 : Block 32 238 3 :=
  @merge 32 238 1 2 row32a238n1 row32a239n2

theorem row32a236n5 : Block 32 236 5 :=
  @merge 32 236 2 3 row32a236n2 row32a238n3

theorem row32a232n9 : Block 32 232 9 :=
  @merge 32 232 4 5 row32a232n4 row32a236n5

theorem row32a223n18 : Block 32 223 18 :=
  @merge 32 223 9 9 row32a223n9 row32a232n9

theorem row32a206n35 : Block 32 206 35 :=
  @merge 32 206 17 18 row32a206n17 row32a223n18

theorem s32a241u8 : After 32 241 8 23 :=
  after_end 241 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a241u8)

theorem s32a241u0 : After 32 241 0 31 :=
  after_step 241 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a241u0) s32a241u8

theorem row32a241n1 : Block 32 241 1 :=
  after_row 241 31 (by decide) s32a241u0

theorem s32a242u8 : After 32 242 8 23 :=
  after_end 242 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a242u8)

theorem s32a242u0 : After 32 242 0 31 :=
  after_step 242 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a242u0) s32a242u8

theorem row32a242n1 : Block 32 242 1 :=
  after_row 242 31 (by decide) s32a242u0

theorem row32a241n2 : Block 32 241 2 :=
  @merge 32 241 1 1 row32a241n1 row32a242n1

theorem s32a243u8 : After 32 243 8 23 :=
  after_end 243 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a243u8)

theorem s32a243u0 : After 32 243 0 31 :=
  after_step 243 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a243u0) s32a243u8

theorem row32a243n1 : Block 32 243 1 :=
  after_row 243 31 (by decide) s32a243u0

theorem s32a244u8 : After 32 244 8 23 :=
  after_end 244 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a244u8)

theorem s32a244u0 : After 32 244 0 31 :=
  after_step 244 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a244u0) s32a244u8

theorem row32a244n1 : Block 32 244 1 :=
  after_row 244 31 (by decide) s32a244u0

theorem row32a243n2 : Block 32 243 2 :=
  @merge 32 243 1 1 row32a243n1 row32a244n1

theorem row32a241n4 : Block 32 241 4 :=
  @merge 32 241 2 2 row32a241n2 row32a243n2

theorem s32a245u8 : After 32 245 8 23 :=
  after_end 245 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a245u8)

theorem s32a245u0 : After 32 245 0 31 :=
  after_step 245 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a245u0) s32a245u8

theorem row32a245n1 : Block 32 245 1 :=
  after_row 245 31 (by decide) s32a245u0

theorem s32a246u8 : After 32 246 8 23 :=
  after_end 246 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a246u8)

theorem s32a246u0 : After 32 246 0 31 :=
  after_step 246 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a246u0) s32a246u8

theorem row32a246n1 : Block 32 246 1 :=
  after_row 246 31 (by decide) s32a246u0

theorem row32a245n2 : Block 32 245 2 :=
  @merge 32 245 1 1 row32a245n1 row32a246n1

theorem s32a247u8 : After 32 247 8 23 :=
  after_end 247 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a247u8)

theorem s32a247u0 : After 32 247 0 31 :=
  after_step 247 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a247u0) s32a247u8

theorem row32a247n1 : Block 32 247 1 :=
  after_row 247 31 (by decide) s32a247u0

theorem s32a248u8 : After 32 248 8 23 :=
  after_end 248 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a248u8)

theorem s32a248u0 : After 32 248 0 31 :=
  after_step 248 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a248u0) s32a248u8

theorem row32a248n1 : Block 32 248 1 :=
  after_row 248 31 (by decide) s32a248u0

theorem row32a247n2 : Block 32 247 2 :=
  @merge 32 247 1 1 row32a247n1 row32a248n1

theorem row32a245n4 : Block 32 245 4 :=
  @merge 32 245 2 2 row32a245n2 row32a247n2

theorem row32a241n8 : Block 32 241 8 :=
  @merge 32 241 4 4 row32a241n4 row32a245n4

theorem s32a249u8 : After 32 249 8 23 :=
  after_end 249 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a249u8)

theorem s32a249u0 : After 32 249 0 31 :=
  after_step 249 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a249u0) s32a249u8

theorem row32a249n1 : Block 32 249 1 :=
  after_row 249 31 (by decide) s32a249u0

theorem s32a250u8 : After 32 250 8 23 :=
  after_end 250 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a250u8)

theorem s32a250u0 : After 32 250 0 31 :=
  after_step 250 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a250u0) s32a250u8

theorem row32a250n1 : Block 32 250 1 :=
  after_row 250 31 (by decide) s32a250u0

theorem row32a249n2 : Block 32 249 2 :=
  @merge 32 249 1 1 row32a249n1 row32a250n1

theorem s32a251u8 : After 32 251 8 23 :=
  after_end 251 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a251u8)

theorem s32a251u0 : After 32 251 0 31 :=
  after_step 251 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a251u0) s32a251u8

theorem row32a251n1 : Block 32 251 1 :=
  after_row 251 31 (by decide) s32a251u0

theorem s32a252u8 : After 32 252 8 23 :=
  after_end 252 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a252u8)

theorem s32a252u0 : After 32 252 0 31 :=
  after_step 252 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a252u0) s32a252u8

theorem row32a252n1 : Block 32 252 1 :=
  after_row 252 31 (by decide) s32a252u0

theorem row32a251n2 : Block 32 251 2 :=
  @merge 32 251 1 1 row32a251n1 row32a252n1

theorem row32a249n4 : Block 32 249 4 :=
  @merge 32 249 2 2 row32a249n2 row32a251n2

theorem s32a253u8 : After 32 253 8 23 :=
  after_end 253 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a253u8)

theorem s32a253u0 : After 32 253 0 31 :=
  after_step 253 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a253u0) s32a253u8

theorem row32a253n1 : Block 32 253 1 :=
  after_row 253 31 (by decide) s32a253u0

theorem s32a254u8 : After 32 254 8 23 :=
  after_end 254 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a254u8)

theorem s32a254u0 : After 32 254 0 31 :=
  after_step 254 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a254u0) s32a254u8

theorem row32a254n1 : Block 32 254 1 :=
  after_row 254 31 (by decide) s32a254u0

theorem row32a253n2 : Block 32 253 2 :=
  @merge 32 253 1 1 row32a253n1 row32a254n1

theorem s32a255u8 : After 32 255 8 23 :=
  after_end 255 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a255u8)

theorem s32a255u0 : After 32 255 0 31 :=
  after_step 255 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a255u0) s32a255u8

theorem row32a255n1 : Block 32 255 1 :=
  after_row 255 31 (by decide) s32a255u0

theorem s32a256u8 : After 32 256 8 23 :=
  after_end 256 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a256u8)

theorem s32a256u0 : After 32 256 0 31 :=
  after_step 256 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a256u0) s32a256u8

theorem row32a256n1 : Block 32 256 1 :=
  after_row 256 31 (by decide) s32a256u0

theorem s32a257u8 : After 32 257 8 23 :=
  after_end 257 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a257u8)

theorem s32a257u0 : After 32 257 0 31 :=
  after_step 257 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a257u0) s32a257u8

theorem row32a257n1 : Block 32 257 1 :=
  after_row 257 31 (by decide) s32a257u0

theorem row32a256n2 : Block 32 256 2 :=
  @merge 32 256 1 1 row32a256n1 row32a257n1

theorem row32a255n3 : Block 32 255 3 :=
  @merge 32 255 1 2 row32a255n1 row32a256n2

theorem row32a253n5 : Block 32 253 5 :=
  @merge 32 253 2 3 row32a253n2 row32a255n3

theorem row32a249n9 : Block 32 249 9 :=
  @merge 32 249 4 5 row32a249n4 row32a253n5

theorem row32a241n17 : Block 32 241 17 :=
  @merge 32 241 8 9 row32a241n8 row32a249n9

theorem s32a258u8 : After 32 258 8 23 :=
  after_end 258 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a258u8)

theorem s32a258u0 : After 32 258 0 31 :=
  after_step 258 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a258u0) s32a258u8

theorem row32a258n1 : Block 32 258 1 :=
  after_row 258 31 (by decide) s32a258u0

theorem s32a259u8 : After 32 259 8 23 :=
  after_end 259 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a259u8)

theorem s32a259u0 : After 32 259 0 31 :=
  after_step 259 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a259u0) s32a259u8

theorem row32a259n1 : Block 32 259 1 :=
  after_row 259 31 (by decide) s32a259u0

theorem row32a258n2 : Block 32 258 2 :=
  @merge 32 258 1 1 row32a258n1 row32a259n1

theorem s32a260u8 : After 32 260 8 23 :=
  after_end 260 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a260u8)

theorem s32a260u0 : After 32 260 0 31 :=
  after_step 260 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a260u0) s32a260u8

theorem row32a260n1 : Block 32 260 1 :=
  after_row 260 31 (by decide) s32a260u0

theorem s32a261u8 : After 32 261 8 23 :=
  after_end 261 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a261u8)

theorem s32a261u0 : After 32 261 0 31 :=
  after_step 261 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a261u0) s32a261u8

theorem row32a261n1 : Block 32 261 1 :=
  after_row 261 31 (by decide) s32a261u0

theorem row32a260n2 : Block 32 260 2 :=
  @merge 32 260 1 1 row32a260n1 row32a261n1

theorem row32a258n4 : Block 32 258 4 :=
  @merge 32 258 2 2 row32a258n2 row32a260n2

theorem s32a262u8 : After 32 262 8 23 :=
  after_end 262 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a262u8)

theorem s32a262u0 : After 32 262 0 31 :=
  after_step 262 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a262u0) s32a262u8

theorem row32a262n1 : Block 32 262 1 :=
  after_row 262 31 (by decide) s32a262u0

theorem s32a263u8 : After 32 263 8 23 :=
  after_end 263 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a263u8)

theorem s32a263u0 : After 32 263 0 31 :=
  after_step 263 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a263u0) s32a263u8

theorem row32a263n1 : Block 32 263 1 :=
  after_row 263 31 (by decide) s32a263u0

theorem row32a262n2 : Block 32 262 2 :=
  @merge 32 262 1 1 row32a262n1 row32a263n1

theorem s32a264u8 : After 32 264 8 23 :=
  after_end 264 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a264u8)

theorem s32a264u0 : After 32 264 0 31 :=
  after_step 264 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a264u0) s32a264u8

theorem row32a264n1 : Block 32 264 1 :=
  after_row 264 31 (by decide) s32a264u0

theorem s32a265u8 : After 32 265 8 23 :=
  after_end 265 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a265u8)

theorem s32a265u0 : After 32 265 0 31 :=
  after_step 265 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a265u0) s32a265u8

theorem row32a265n1 : Block 32 265 1 :=
  after_row 265 31 (by decide) s32a265u0

theorem s32a266u8 : After 32 266 8 23 :=
  after_end 266 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a266u8)

theorem s32a266u0 : After 32 266 0 31 :=
  after_step 266 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a266u0) s32a266u8

theorem row32a266n1 : Block 32 266 1 :=
  after_row 266 31 (by decide) s32a266u0

theorem row32a265n2 : Block 32 265 2 :=
  @merge 32 265 1 1 row32a265n1 row32a266n1

theorem row32a264n3 : Block 32 264 3 :=
  @merge 32 264 1 2 row32a264n1 row32a265n2

theorem row32a262n5 : Block 32 262 5 :=
  @merge 32 262 2 3 row32a262n2 row32a264n3

theorem row32a258n9 : Block 32 258 9 :=
  @merge 32 258 4 5 row32a258n4 row32a262n5

theorem s32a267u8 : After 32 267 8 23 :=
  after_end 267 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a267u8)

theorem s32a267u0 : After 32 267 0 31 :=
  after_step 267 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a267u0) s32a267u8

theorem row32a267n1 : Block 32 267 1 :=
  after_row 267 31 (by decide) s32a267u0

theorem s32a268u8 : After 32 268 8 23 :=
  after_end 268 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a268u8)

theorem s32a268u0 : After 32 268 0 31 :=
  after_step 268 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a268u0) s32a268u8

theorem row32a268n1 : Block 32 268 1 :=
  after_row 268 31 (by decide) s32a268u0

theorem row32a267n2 : Block 32 267 2 :=
  @merge 32 267 1 1 row32a267n1 row32a268n1

theorem s32a269u8 : After 32 269 8 23 :=
  after_end 269 8 23 (by decide) (by decide) (Light.liftFew Light.cs32a269u8)

theorem s32a269u0 : After 32 269 0 31 :=
  after_step 269 0 23 7 (by decide) (by decide) (Light.liftEarly Light.cs32a269u0) s32a269u8

theorem row32a269n1 : Block 32 269 1 :=
  after_row 269 31 (by decide) s32a269u0

theorem s32a270u7 : After 32 270 7 24 :=
  after_end 270 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a270u7)

theorem s32a270u0 : After 32 270 0 31 :=
  after_step 270 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a270u0) s32a270u7

theorem row32a270n1 : Block 32 270 1 :=
  after_row 270 31 (by decide) s32a270u0

theorem row32a269n2 : Block 32 269 2 :=
  @merge 32 269 1 1 row32a269n1 row32a270n1

theorem row32a267n4 : Block 32 267 4 :=
  @merge 32 267 2 2 row32a267n2 row32a269n2

theorem s32a271u7 : After 32 271 7 24 :=
  after_end 271 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a271u7)

theorem s32a271u0 : After 32 271 0 31 :=
  after_step 271 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a271u0) s32a271u7

theorem row32a271n1 : Block 32 271 1 :=
  after_row 271 31 (by decide) s32a271u0

theorem s32a272u7 : After 32 272 7 24 :=
  after_end 272 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a272u7)

theorem s32a272u0 : After 32 272 0 31 :=
  after_step 272 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a272u0) s32a272u7

theorem row32a272n1 : Block 32 272 1 :=
  after_row 272 31 (by decide) s32a272u0

theorem row32a271n2 : Block 32 271 2 :=
  @merge 32 271 1 1 row32a271n1 row32a272n1

theorem s32a273u7 : After 32 273 7 24 :=
  after_end 273 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a273u7)

theorem s32a273u0 : After 32 273 0 31 :=
  after_step 273 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a273u0) s32a273u7

theorem row32a273n1 : Block 32 273 1 :=
  after_row 273 31 (by decide) s32a273u0

theorem s32a274u7 : After 32 274 7 24 :=
  after_end 274 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a274u7)

theorem s32a274u0 : After 32 274 0 31 :=
  after_step 274 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a274u0) s32a274u7

theorem row32a274n1 : Block 32 274 1 :=
  after_row 274 31 (by decide) s32a274u0

theorem s32a275u7 : After 32 275 7 24 :=
  after_end 275 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a275u7)

theorem s32a275u0 : After 32 275 0 31 :=
  after_step 275 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a275u0) s32a275u7

theorem row32a275n1 : Block 32 275 1 :=
  after_row 275 31 (by decide) s32a275u0

theorem row32a274n2 : Block 32 274 2 :=
  @merge 32 274 1 1 row32a274n1 row32a275n1

theorem row32a273n3 : Block 32 273 3 :=
  @merge 32 273 1 2 row32a273n1 row32a274n2

theorem row32a271n5 : Block 32 271 5 :=
  @merge 32 271 2 3 row32a271n2 row32a273n3

theorem row32a267n9 : Block 32 267 9 :=
  @merge 32 267 4 5 row32a267n4 row32a271n5

theorem row32a258n18 : Block 32 258 18 :=
  @merge 32 258 9 9 row32a258n9 row32a267n9

theorem row32a241n35 : Block 32 241 35 :=
  @merge 32 241 17 18 row32a241n17 row32a258n18

theorem s32a276u7 : After 32 276 7 24 :=
  after_end 276 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a276u7)

theorem s32a276u0 : After 32 276 0 31 :=
  after_step 276 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a276u0) s32a276u7

theorem row32a276n1 : Block 32 276 1 :=
  after_row 276 31 (by decide) s32a276u0

theorem s32a277u7 : After 32 277 7 24 :=
  after_end 277 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a277u7)

theorem s32a277u0 : After 32 277 0 31 :=
  after_step 277 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a277u0) s32a277u7

theorem row32a277n1 : Block 32 277 1 :=
  after_row 277 31 (by decide) s32a277u0

theorem row32a276n2 : Block 32 276 2 :=
  @merge 32 276 1 1 row32a276n1 row32a277n1

theorem s32a278u7 : After 32 278 7 24 :=
  after_end 278 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a278u7)

theorem s32a278u0 : After 32 278 0 31 :=
  after_step 278 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a278u0) s32a278u7

theorem row32a278n1 : Block 32 278 1 :=
  after_row 278 31 (by decide) s32a278u0

theorem s32a279u7 : After 32 279 7 24 :=
  after_end 279 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a279u7)

theorem s32a279u0 : After 32 279 0 31 :=
  after_step 279 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a279u0) s32a279u7

theorem row32a279n1 : Block 32 279 1 :=
  after_row 279 31 (by decide) s32a279u0

theorem row32a278n2 : Block 32 278 2 :=
  @merge 32 278 1 1 row32a278n1 row32a279n1

theorem row32a276n4 : Block 32 276 4 :=
  @merge 32 276 2 2 row32a276n2 row32a278n2

theorem s32a280u7 : After 32 280 7 24 :=
  after_end 280 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a280u7)

theorem s32a280u0 : After 32 280 0 31 :=
  after_step 280 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a280u0) s32a280u7

theorem row32a280n1 : Block 32 280 1 :=
  after_row 280 31 (by decide) s32a280u0

theorem s32a281u7 : After 32 281 7 24 :=
  after_end 281 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a281u7)

theorem s32a281u0 : After 32 281 0 31 :=
  after_step 281 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a281u0) s32a281u7

theorem row32a281n1 : Block 32 281 1 :=
  after_row 281 31 (by decide) s32a281u0

theorem row32a280n2 : Block 32 280 2 :=
  @merge 32 280 1 1 row32a280n1 row32a281n1

theorem s32a282u7 : After 32 282 7 24 :=
  after_end 282 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a282u7)

theorem s32a282u0 : After 32 282 0 31 :=
  after_step 282 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a282u0) s32a282u7

theorem row32a282n1 : Block 32 282 1 :=
  after_row 282 31 (by decide) s32a282u0

theorem s32a283u7 : After 32 283 7 24 :=
  after_end 283 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a283u7)

theorem s32a283u0 : After 32 283 0 31 :=
  after_step 283 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a283u0) s32a283u7

theorem row32a283n1 : Block 32 283 1 :=
  after_row 283 31 (by decide) s32a283u0

theorem row32a282n2 : Block 32 282 2 :=
  @merge 32 282 1 1 row32a282n1 row32a283n1

theorem row32a280n4 : Block 32 280 4 :=
  @merge 32 280 2 2 row32a280n2 row32a282n2

theorem row32a276n8 : Block 32 276 8 :=
  @merge 32 276 4 4 row32a276n4 row32a280n4

theorem s32a284u7 : After 32 284 7 24 :=
  after_end 284 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a284u7)

theorem s32a284u0 : After 32 284 0 31 :=
  after_step 284 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a284u0) s32a284u7

theorem row32a284n1 : Block 32 284 1 :=
  after_row 284 31 (by decide) s32a284u0

theorem s32a285u7 : After 32 285 7 24 :=
  after_end 285 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a285u7)

theorem s32a285u0 : After 32 285 0 31 :=
  after_step 285 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a285u0) s32a285u7

theorem row32a285n1 : Block 32 285 1 :=
  after_row 285 31 (by decide) s32a285u0

theorem row32a284n2 : Block 32 284 2 :=
  @merge 32 284 1 1 row32a284n1 row32a285n1

theorem s32a286u7 : After 32 286 7 24 :=
  after_end 286 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a286u7)

theorem s32a286u0 : After 32 286 0 31 :=
  after_step 286 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a286u0) s32a286u7

theorem row32a286n1 : Block 32 286 1 :=
  after_row 286 31 (by decide) s32a286u0

theorem s32a287u7 : After 32 287 7 24 :=
  after_end 287 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a287u7)

theorem s32a287u0 : After 32 287 0 31 :=
  after_step 287 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a287u0) s32a287u7

theorem row32a287n1 : Block 32 287 1 :=
  after_row 287 31 (by decide) s32a287u0

theorem row32a286n2 : Block 32 286 2 :=
  @merge 32 286 1 1 row32a286n1 row32a287n1

theorem row32a284n4 : Block 32 284 4 :=
  @merge 32 284 2 2 row32a284n2 row32a286n2

theorem s32a288u7 : After 32 288 7 24 :=
  after_end 288 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a288u7)

theorem s32a288u0 : After 32 288 0 31 :=
  after_step 288 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a288u0) s32a288u7

theorem row32a288n1 : Block 32 288 1 :=
  after_row 288 31 (by decide) s32a288u0

theorem s32a289u7 : After 32 289 7 24 :=
  after_end 289 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a289u7)

theorem s32a289u0 : After 32 289 0 31 :=
  after_step 289 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a289u0) s32a289u7

theorem row32a289n1 : Block 32 289 1 :=
  after_row 289 31 (by decide) s32a289u0

theorem row32a288n2 : Block 32 288 2 :=
  @merge 32 288 1 1 row32a288n1 row32a289n1

theorem s32a290u7 : After 32 290 7 24 :=
  after_end 290 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a290u7)

theorem s32a290u0 : After 32 290 0 31 :=
  after_step 290 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a290u0) s32a290u7

theorem row32a290n1 : Block 32 290 1 :=
  after_row 290 31 (by decide) s32a290u0

theorem s32a291u7 : After 32 291 7 24 :=
  after_end 291 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a291u7)

theorem s32a291u0 : After 32 291 0 31 :=
  after_step 291 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a291u0) s32a291u7

theorem row32a291n1 : Block 32 291 1 :=
  after_row 291 31 (by decide) s32a291u0

theorem s32a292u7 : After 32 292 7 24 :=
  after_end 292 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a292u7)

theorem s32a292u0 : After 32 292 0 31 :=
  after_step 292 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a292u0) s32a292u7

theorem row32a292n1 : Block 32 292 1 :=
  after_row 292 31 (by decide) s32a292u0

theorem row32a291n2 : Block 32 291 2 :=
  @merge 32 291 1 1 row32a291n1 row32a292n1

theorem row32a290n3 : Block 32 290 3 :=
  @merge 32 290 1 2 row32a290n1 row32a291n2

theorem row32a288n5 : Block 32 288 5 :=
  @merge 32 288 2 3 row32a288n2 row32a290n3

theorem row32a284n9 : Block 32 284 9 :=
  @merge 32 284 4 5 row32a284n4 row32a288n5

theorem row32a276n17 : Block 32 276 17 :=
  @merge 32 276 8 9 row32a276n8 row32a284n9

theorem s32a293u7 : After 32 293 7 24 :=
  after_end 293 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a293u7)

theorem s32a293u0 : After 32 293 0 31 :=
  after_step 293 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a293u0) s32a293u7

theorem row32a293n1 : Block 32 293 1 :=
  after_row 293 31 (by decide) s32a293u0

theorem s32a294u7 : After 32 294 7 24 :=
  after_end 294 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a294u7)

theorem s32a294u0 : After 32 294 0 31 :=
  after_step 294 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a294u0) s32a294u7

theorem row32a294n1 : Block 32 294 1 :=
  after_row 294 31 (by decide) s32a294u0

theorem row32a293n2 : Block 32 293 2 :=
  @merge 32 293 1 1 row32a293n1 row32a294n1

theorem s32a295u7 : After 32 295 7 24 :=
  after_end 295 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a295u7)

theorem s32a295u0 : After 32 295 0 31 :=
  after_step 295 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a295u0) s32a295u7

theorem row32a295n1 : Block 32 295 1 :=
  after_row 295 31 (by decide) s32a295u0

theorem s32a296u7 : After 32 296 7 24 :=
  after_end 296 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a296u7)

theorem s32a296u0 : After 32 296 0 31 :=
  after_step 296 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a296u0) s32a296u7

theorem row32a296n1 : Block 32 296 1 :=
  after_row 296 31 (by decide) s32a296u0

theorem row32a295n2 : Block 32 295 2 :=
  @merge 32 295 1 1 row32a295n1 row32a296n1

theorem row32a293n4 : Block 32 293 4 :=
  @merge 32 293 2 2 row32a293n2 row32a295n2

theorem s32a297u7 : After 32 297 7 24 :=
  after_end 297 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a297u7)

theorem s32a297u0 : After 32 297 0 31 :=
  after_step 297 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a297u0) s32a297u7

theorem row32a297n1 : Block 32 297 1 :=
  after_row 297 31 (by decide) s32a297u0

theorem s32a298u7 : After 32 298 7 24 :=
  after_end 298 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a298u7)

theorem s32a298u0 : After 32 298 0 31 :=
  after_step 298 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a298u0) s32a298u7

theorem row32a298n1 : Block 32 298 1 :=
  after_row 298 31 (by decide) s32a298u0

theorem row32a297n2 : Block 32 297 2 :=
  @merge 32 297 1 1 row32a297n1 row32a298n1

theorem s32a299u7 : After 32 299 7 24 :=
  after_end 299 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a299u7)

theorem s32a299u0 : After 32 299 0 31 :=
  after_step 299 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a299u0) s32a299u7

theorem row32a299n1 : Block 32 299 1 :=
  after_row 299 31 (by decide) s32a299u0

theorem s32a300u7 : After 32 300 7 24 :=
  after_end 300 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a300u7)

theorem s32a300u0 : After 32 300 0 31 :=
  after_step 300 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a300u0) s32a300u7

theorem row32a300n1 : Block 32 300 1 :=
  after_row 300 31 (by decide) s32a300u0

theorem s32a301u7 : After 32 301 7 24 :=
  after_end 301 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a301u7)

theorem s32a301u0 : After 32 301 0 31 :=
  after_step 301 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a301u0) s32a301u7

theorem row32a301n1 : Block 32 301 1 :=
  after_row 301 31 (by decide) s32a301u0

theorem row32a300n2 : Block 32 300 2 :=
  @merge 32 300 1 1 row32a300n1 row32a301n1

theorem row32a299n3 : Block 32 299 3 :=
  @merge 32 299 1 2 row32a299n1 row32a300n2

theorem row32a297n5 : Block 32 297 5 :=
  @merge 32 297 2 3 row32a297n2 row32a299n3

theorem row32a293n9 : Block 32 293 9 :=
  @merge 32 293 4 5 row32a293n4 row32a297n5

theorem s32a302u7 : After 32 302 7 24 :=
  after_end 302 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a302u7)

theorem s32a302u0 : After 32 302 0 31 :=
  after_step 302 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a302u0) s32a302u7

theorem row32a302n1 : Block 32 302 1 :=
  after_row 302 31 (by decide) s32a302u0

theorem s32a303u7 : After 32 303 7 24 :=
  after_end 303 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a303u7)

theorem s32a303u0 : After 32 303 0 31 :=
  after_step 303 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a303u0) s32a303u7

theorem row32a303n1 : Block 32 303 1 :=
  after_row 303 31 (by decide) s32a303u0

theorem row32a302n2 : Block 32 302 2 :=
  @merge 32 302 1 1 row32a302n1 row32a303n1

theorem s32a304u7 : After 32 304 7 24 :=
  after_end 304 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a304u7)

theorem s32a304u0 : After 32 304 0 31 :=
  after_step 304 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a304u0) s32a304u7

theorem row32a304n1 : Block 32 304 1 :=
  after_row 304 31 (by decide) s32a304u0

theorem s32a305u7 : After 32 305 7 24 :=
  after_end 305 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a305u7)

theorem s32a305u0 : After 32 305 0 31 :=
  after_step 305 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a305u0) s32a305u7

theorem row32a305n1 : Block 32 305 1 :=
  after_row 305 31 (by decide) s32a305u0

theorem row32a304n2 : Block 32 304 2 :=
  @merge 32 304 1 1 row32a304n1 row32a305n1

theorem row32a302n4 : Block 32 302 4 :=
  @merge 32 302 2 2 row32a302n2 row32a304n2

theorem s32a306u7 : After 32 306 7 24 :=
  after_end 306 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a306u7)

theorem s32a306u0 : After 32 306 0 31 :=
  after_step 306 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a306u0) s32a306u7

theorem row32a306n1 : Block 32 306 1 :=
  after_row 306 31 (by decide) s32a306u0

theorem s32a307u7 : After 32 307 7 24 :=
  after_end 307 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a307u7)

theorem s32a307u0 : After 32 307 0 31 :=
  after_step 307 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a307u0) s32a307u7

theorem row32a307n1 : Block 32 307 1 :=
  after_row 307 31 (by decide) s32a307u0

theorem row32a306n2 : Block 32 306 2 :=
  @merge 32 306 1 1 row32a306n1 row32a307n1

theorem s32a308u7 : After 32 308 7 24 :=
  after_end 308 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a308u7)

theorem s32a308u0 : After 32 308 0 31 :=
  after_step 308 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a308u0) s32a308u7

theorem row32a308n1 : Block 32 308 1 :=
  after_row 308 31 (by decide) s32a308u0

theorem s32a309u7 : After 32 309 7 24 :=
  after_end 309 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a309u7)

theorem s32a309u0 : After 32 309 0 31 :=
  after_step 309 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a309u0) s32a309u7

theorem row32a309n1 : Block 32 309 1 :=
  after_row 309 31 (by decide) s32a309u0

theorem s32a310u7 : After 32 310 7 24 :=
  after_end 310 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a310u7)

theorem s32a310u0 : After 32 310 0 31 :=
  after_step 310 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a310u0) s32a310u7

theorem row32a310n1 : Block 32 310 1 :=
  after_row 310 31 (by decide) s32a310u0

theorem row32a309n2 : Block 32 309 2 :=
  @merge 32 309 1 1 row32a309n1 row32a310n1

theorem row32a308n3 : Block 32 308 3 :=
  @merge 32 308 1 2 row32a308n1 row32a309n2

theorem row32a306n5 : Block 32 306 5 :=
  @merge 32 306 2 3 row32a306n2 row32a308n3

theorem row32a302n9 : Block 32 302 9 :=
  @merge 32 302 4 5 row32a302n4 row32a306n5

theorem row32a293n18 : Block 32 293 18 :=
  @merge 32 293 9 9 row32a293n9 row32a302n9

theorem row32a276n35 : Block 32 276 35 :=
  @merge 32 276 17 18 row32a276n17 row32a293n18

theorem s32a311u7 : After 32 311 7 24 :=
  after_end 311 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a311u7)

theorem s32a311u0 : After 32 311 0 31 :=
  after_step 311 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a311u0) s32a311u7

theorem row32a311n1 : Block 32 311 1 :=
  after_row 311 31 (by decide) s32a311u0

theorem s32a312u7 : After 32 312 7 24 :=
  after_end 312 7 24 (by decide) (by decide) (Light.liftFew Light.cs32a312u7)

theorem s32a312u0 : After 32 312 0 31 :=
  after_step 312 0 24 6 (by decide) (by decide) (Light.liftEarly Light.cs32a312u0) s32a312u7

theorem row32a312n1 : Block 32 312 1 :=
  after_row 312 31 (by decide) s32a312u0

theorem row32a311n2 : Block 32 311 2 :=
  @merge 32 311 1 1 row32a311n1 row32a312n1

theorem s32a313u14 : After 32 313 14 17 :=
  after_end 313 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a313u14)

theorem s32a313u6 : After 32 313 6 25 :=
  after_step 313 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a313u6) s32a313u14

theorem s32a313u0 : After 32 313 0 31 :=
  after_step 313 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a313u0) s32a313u6

theorem row32a313n1 : Block 32 313 1 :=
  after_row 313 31 (by decide) s32a313u0

theorem s32a314u14 : After 32 314 14 17 :=
  after_end 314 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a314u14)

theorem s32a314u6 : After 32 314 6 25 :=
  after_step 314 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a314u6) s32a314u14

theorem s32a314u0 : After 32 314 0 31 :=
  after_step 314 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a314u0) s32a314u6

theorem row32a314n1 : Block 32 314 1 :=
  after_row 314 31 (by decide) s32a314u0

theorem row32a313n2 : Block 32 313 2 :=
  @merge 32 313 1 1 row32a313n1 row32a314n1

theorem row32a311n4 : Block 32 311 4 :=
  @merge 32 311 2 2 row32a311n2 row32a313n2

theorem s32a315u14 : After 32 315 14 17 :=
  after_end 315 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a315u14)

theorem s32a315u6 : After 32 315 6 25 :=
  after_step 315 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a315u6) s32a315u14

theorem s32a315u0 : After 32 315 0 31 :=
  after_step 315 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a315u0) s32a315u6

theorem row32a315n1 : Block 32 315 1 :=
  after_row 315 31 (by decide) s32a315u0

theorem s32a316u14 : After 32 316 14 17 :=
  after_end 316 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a316u14)

theorem s32a316u6 : After 32 316 6 25 :=
  after_step 316 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a316u6) s32a316u14

theorem s32a316u0 : After 32 316 0 31 :=
  after_step 316 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a316u0) s32a316u6

theorem row32a316n1 : Block 32 316 1 :=
  after_row 316 31 (by decide) s32a316u0

theorem row32a315n2 : Block 32 315 2 :=
  @merge 32 315 1 1 row32a315n1 row32a316n1

theorem s32a317u14 : After 32 317 14 17 :=
  after_end 317 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a317u14)

theorem s32a317u6 : After 32 317 6 25 :=
  after_step 317 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a317u6) s32a317u14

theorem s32a317u0 : After 32 317 0 31 :=
  after_step 317 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a317u0) s32a317u6

theorem row32a317n1 : Block 32 317 1 :=
  after_row 317 31 (by decide) s32a317u0

theorem s32a318u14 : After 32 318 14 17 :=
  after_end 318 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a318u14)

theorem s32a318u6 : After 32 318 6 25 :=
  after_step 318 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a318u6) s32a318u14

theorem s32a318u0 : After 32 318 0 31 :=
  after_step 318 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a318u0) s32a318u6

theorem row32a318n1 : Block 32 318 1 :=
  after_row 318 31 (by decide) s32a318u0

theorem row32a317n2 : Block 32 317 2 :=
  @merge 32 317 1 1 row32a317n1 row32a318n1

theorem row32a315n4 : Block 32 315 4 :=
  @merge 32 315 2 2 row32a315n2 row32a317n2

theorem row32a311n8 : Block 32 311 8 :=
  @merge 32 311 4 4 row32a311n4 row32a315n4

theorem s32a319u14 : After 32 319 14 17 :=
  after_end 319 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a319u14)

theorem s32a319u6 : After 32 319 6 25 :=
  after_step 319 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a319u6) s32a319u14

theorem s32a319u0 : After 32 319 0 31 :=
  after_step 319 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a319u0) s32a319u6

theorem row32a319n1 : Block 32 319 1 :=
  after_row 319 31 (by decide) s32a319u0

theorem s32a320u14 : After 32 320 14 17 :=
  after_end 320 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a320u14)

theorem s32a320u6 : After 32 320 6 25 :=
  after_step 320 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a320u6) s32a320u14

theorem s32a320u0 : After 32 320 0 31 :=
  after_step 320 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a320u0) s32a320u6

theorem row32a320n1 : Block 32 320 1 :=
  after_row 320 31 (by decide) s32a320u0

theorem row32a319n2 : Block 32 319 2 :=
  @merge 32 319 1 1 row32a319n1 row32a320n1

theorem s32a321u14 : After 32 321 14 17 :=
  after_end 321 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a321u14)

theorem s32a321u6 : After 32 321 6 25 :=
  after_step 321 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a321u6) s32a321u14

theorem s32a321u0 : After 32 321 0 31 :=
  after_step 321 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a321u0) s32a321u6

theorem row32a321n1 : Block 32 321 1 :=
  after_row 321 31 (by decide) s32a321u0

theorem s32a322u14 : After 32 322 14 17 :=
  after_end 322 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a322u14)

theorem s32a322u6 : After 32 322 6 25 :=
  after_step 322 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a322u6) s32a322u14

theorem s32a322u0 : After 32 322 0 31 :=
  after_step 322 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a322u0) s32a322u6

theorem row32a322n1 : Block 32 322 1 :=
  after_row 322 31 (by decide) s32a322u0

theorem row32a321n2 : Block 32 321 2 :=
  @merge 32 321 1 1 row32a321n1 row32a322n1

theorem row32a319n4 : Block 32 319 4 :=
  @merge 32 319 2 2 row32a319n2 row32a321n2

theorem s32a323u14 : After 32 323 14 17 :=
  after_end 323 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a323u14)

theorem s32a323u6 : After 32 323 6 25 :=
  after_step 323 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a323u6) s32a323u14

theorem s32a323u0 : After 32 323 0 31 :=
  after_step 323 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a323u0) s32a323u6

theorem row32a323n1 : Block 32 323 1 :=
  after_row 323 31 (by decide) s32a323u0

theorem s32a324u14 : After 32 324 14 17 :=
  after_end 324 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a324u14)

theorem s32a324u6 : After 32 324 6 25 :=
  after_step 324 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a324u6) s32a324u14

theorem s32a324u0 : After 32 324 0 31 :=
  after_step 324 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a324u0) s32a324u6

theorem row32a324n1 : Block 32 324 1 :=
  after_row 324 31 (by decide) s32a324u0

theorem row32a323n2 : Block 32 323 2 :=
  @merge 32 323 1 1 row32a323n1 row32a324n1

theorem s32a325u14 : After 32 325 14 17 :=
  after_end 325 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a325u14)

theorem s32a325u6 : After 32 325 6 25 :=
  after_step 325 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a325u6) s32a325u14

theorem s32a325u0 : After 32 325 0 31 :=
  after_step 325 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a325u0) s32a325u6

theorem row32a325n1 : Block 32 325 1 :=
  after_row 325 31 (by decide) s32a325u0

theorem s32a326u14 : After 32 326 14 17 :=
  after_end 326 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a326u14)

theorem s32a326u6 : After 32 326 6 25 :=
  after_step 326 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a326u6) s32a326u14

theorem s32a326u0 : After 32 326 0 31 :=
  after_step 326 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a326u0) s32a326u6

theorem row32a326n1 : Block 32 326 1 :=
  after_row 326 31 (by decide) s32a326u0

theorem s32a327u14 : After 32 327 14 17 :=
  after_end 327 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a327u14)

theorem s32a327u6 : After 32 327 6 25 :=
  after_step 327 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a327u6) s32a327u14

theorem s32a327u0 : After 32 327 0 31 :=
  after_step 327 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a327u0) s32a327u6

theorem row32a327n1 : Block 32 327 1 :=
  after_row 327 31 (by decide) s32a327u0

theorem row32a326n2 : Block 32 326 2 :=
  @merge 32 326 1 1 row32a326n1 row32a327n1

theorem row32a325n3 : Block 32 325 3 :=
  @merge 32 325 1 2 row32a325n1 row32a326n2

theorem row32a323n5 : Block 32 323 5 :=
  @merge 32 323 2 3 row32a323n2 row32a325n3

theorem row32a319n9 : Block 32 319 9 :=
  @merge 32 319 4 5 row32a319n4 row32a323n5

theorem row32a311n17 : Block 32 311 17 :=
  @merge 32 311 8 9 row32a311n8 row32a319n9

theorem s32a328u14 : After 32 328 14 17 :=
  after_end 328 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a328u14)

theorem s32a328u6 : After 32 328 6 25 :=
  after_step 328 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a328u6) s32a328u14

theorem s32a328u0 : After 32 328 0 31 :=
  after_step 328 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a328u0) s32a328u6

theorem row32a328n1 : Block 32 328 1 :=
  after_row 328 31 (by decide) s32a328u0

theorem s32a329u14 : After 32 329 14 17 :=
  after_end 329 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a329u14)

theorem s32a329u6 : After 32 329 6 25 :=
  after_step 329 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a329u6) s32a329u14

theorem s32a329u0 : After 32 329 0 31 :=
  after_step 329 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a329u0) s32a329u6

theorem row32a329n1 : Block 32 329 1 :=
  after_row 329 31 (by decide) s32a329u0

theorem row32a328n2 : Block 32 328 2 :=
  @merge 32 328 1 1 row32a328n1 row32a329n1

theorem s32a330u14 : After 32 330 14 17 :=
  after_end 330 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a330u14)

theorem s32a330u6 : After 32 330 6 25 :=
  after_step 330 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a330u6) s32a330u14

theorem s32a330u0 : After 32 330 0 31 :=
  after_step 330 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a330u0) s32a330u6

theorem row32a330n1 : Block 32 330 1 :=
  after_row 330 31 (by decide) s32a330u0

theorem s32a331u14 : After 32 331 14 17 :=
  after_end 331 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a331u14)

theorem s32a331u6 : After 32 331 6 25 :=
  after_step 331 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a331u6) s32a331u14

theorem s32a331u0 : After 32 331 0 31 :=
  after_step 331 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a331u0) s32a331u6

theorem row32a331n1 : Block 32 331 1 :=
  after_row 331 31 (by decide) s32a331u0

theorem row32a330n2 : Block 32 330 2 :=
  @merge 32 330 1 1 row32a330n1 row32a331n1

theorem row32a328n4 : Block 32 328 4 :=
  @merge 32 328 2 2 row32a328n2 row32a330n2

theorem s32a332u14 : After 32 332 14 17 :=
  after_end 332 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a332u14)

theorem s32a332u6 : After 32 332 6 25 :=
  after_step 332 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a332u6) s32a332u14

theorem s32a332u0 : After 32 332 0 31 :=
  after_step 332 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a332u0) s32a332u6

theorem row32a332n1 : Block 32 332 1 :=
  after_row 332 31 (by decide) s32a332u0

theorem s32a333u14 : After 32 333 14 17 :=
  after_end 333 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a333u14)

theorem s32a333u6 : After 32 333 6 25 :=
  after_step 333 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a333u6) s32a333u14

theorem s32a333u0 : After 32 333 0 31 :=
  after_step 333 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a333u0) s32a333u6

theorem row32a333n1 : Block 32 333 1 :=
  after_row 333 31 (by decide) s32a333u0

theorem row32a332n2 : Block 32 332 2 :=
  @merge 32 332 1 1 row32a332n1 row32a333n1

theorem s32a334u14 : After 32 334 14 17 :=
  after_end 334 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a334u14)

theorem s32a334u6 : After 32 334 6 25 :=
  after_step 334 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a334u6) s32a334u14

theorem s32a334u0 : After 32 334 0 31 :=
  after_step 334 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a334u0) s32a334u6

theorem row32a334n1 : Block 32 334 1 :=
  after_row 334 31 (by decide) s32a334u0

theorem s32a335u14 : After 32 335 14 17 :=
  after_end 335 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a335u14)

theorem s32a335u6 : After 32 335 6 25 :=
  after_step 335 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a335u6) s32a335u14

theorem s32a335u0 : After 32 335 0 31 :=
  after_step 335 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a335u0) s32a335u6

theorem row32a335n1 : Block 32 335 1 :=
  after_row 335 31 (by decide) s32a335u0

theorem s32a336u14 : After 32 336 14 17 :=
  after_end 336 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a336u14)

theorem s32a336u6 : After 32 336 6 25 :=
  after_step 336 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a336u6) s32a336u14

theorem s32a336u0 : After 32 336 0 31 :=
  after_step 336 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a336u0) s32a336u6

theorem row32a336n1 : Block 32 336 1 :=
  after_row 336 31 (by decide) s32a336u0

theorem row32a335n2 : Block 32 335 2 :=
  @merge 32 335 1 1 row32a335n1 row32a336n1

theorem row32a334n3 : Block 32 334 3 :=
  @merge 32 334 1 2 row32a334n1 row32a335n2

theorem row32a332n5 : Block 32 332 5 :=
  @merge 32 332 2 3 row32a332n2 row32a334n3

theorem row32a328n9 : Block 32 328 9 :=
  @merge 32 328 4 5 row32a328n4 row32a332n5

theorem s32a337u14 : After 32 337 14 17 :=
  after_end 337 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a337u14)

theorem s32a337u6 : After 32 337 6 25 :=
  after_step 337 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a337u6) s32a337u14

theorem s32a337u0 : After 32 337 0 31 :=
  after_step 337 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a337u0) s32a337u6

theorem row32a337n1 : Block 32 337 1 :=
  after_row 337 31 (by decide) s32a337u0

theorem s32a338u14 : After 32 338 14 17 :=
  after_end 338 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a338u14)

theorem s32a338u6 : After 32 338 6 25 :=
  after_step 338 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a338u6) s32a338u14

theorem s32a338u0 : After 32 338 0 31 :=
  after_step 338 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a338u0) s32a338u6

theorem row32a338n1 : Block 32 338 1 :=
  after_row 338 31 (by decide) s32a338u0

theorem row32a337n2 : Block 32 337 2 :=
  @merge 32 337 1 1 row32a337n1 row32a338n1

theorem s32a339u14 : After 32 339 14 17 :=
  after_end 339 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a339u14)

theorem s32a339u6 : After 32 339 6 25 :=
  after_step 339 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a339u6) s32a339u14

theorem s32a339u0 : After 32 339 0 31 :=
  after_step 339 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a339u0) s32a339u6

theorem row32a339n1 : Block 32 339 1 :=
  after_row 339 31 (by decide) s32a339u0

theorem s32a340u14 : After 32 340 14 17 :=
  after_end 340 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a340u14)

theorem s32a340u6 : After 32 340 6 25 :=
  after_step 340 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a340u6) s32a340u14

theorem s32a340u0 : After 32 340 0 31 :=
  after_step 340 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a340u0) s32a340u6

theorem row32a340n1 : Block 32 340 1 :=
  after_row 340 31 (by decide) s32a340u0

theorem row32a339n2 : Block 32 339 2 :=
  @merge 32 339 1 1 row32a339n1 row32a340n1

theorem row32a337n4 : Block 32 337 4 :=
  @merge 32 337 2 2 row32a337n2 row32a339n2

theorem s32a341u14 : After 32 341 14 17 :=
  after_end 341 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a341u14)

theorem s32a341u6 : After 32 341 6 25 :=
  after_step 341 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a341u6) s32a341u14

theorem s32a341u0 : After 32 341 0 31 :=
  after_step 341 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a341u0) s32a341u6

theorem row32a341n1 : Block 32 341 1 :=
  after_row 341 31 (by decide) s32a341u0

theorem s32a342u14 : After 32 342 14 17 :=
  after_end 342 14 17 (by decide) (by decide) (Light.liftFew Light.cs32a342u14)

theorem s32a342u6 : After 32 342 6 25 :=
  after_step 342 6 17 7 (by decide) (by decide) (Light.liftEarly Light.cs32a342u6) s32a342u14

theorem s32a342u0 : After 32 342 0 31 :=
  after_step 342 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a342u0) s32a342u6

theorem row32a342n1 : Block 32 342 1 :=
  after_row 342 31 (by decide) s32a342u0

theorem row32a341n2 : Block 32 341 2 :=
  @merge 32 341 1 1 row32a341n1 row32a342n1

theorem s32a343u13 : After 32 343 13 18 :=
  after_end 343 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a343u13)

theorem s32a343u6 : After 32 343 6 25 :=
  after_step 343 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a343u6) s32a343u13

theorem s32a343u0 : After 32 343 0 31 :=
  after_step 343 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a343u0) s32a343u6

theorem row32a343n1 : Block 32 343 1 :=
  after_row 343 31 (by decide) s32a343u0

theorem s32a344u13 : After 32 344 13 18 :=
  after_end 344 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a344u13)

theorem s32a344u6 : After 32 344 6 25 :=
  after_step 344 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a344u6) s32a344u13

theorem s32a344u0 : After 32 344 0 31 :=
  after_step 344 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a344u0) s32a344u6

theorem row32a344n1 : Block 32 344 1 :=
  after_row 344 31 (by decide) s32a344u0

theorem s32a345u13 : After 32 345 13 18 :=
  after_end 345 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a345u13)

theorem s32a345u6 : After 32 345 6 25 :=
  after_step 345 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a345u6) s32a345u13

theorem s32a345u0 : After 32 345 0 31 :=
  after_step 345 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a345u0) s32a345u6

theorem row32a345n1 : Block 32 345 1 :=
  after_row 345 31 (by decide) s32a345u0

theorem row32a344n2 : Block 32 344 2 :=
  @merge 32 344 1 1 row32a344n1 row32a345n1

theorem row32a343n3 : Block 32 343 3 :=
  @merge 32 343 1 2 row32a343n1 row32a344n2

theorem row32a341n5 : Block 32 341 5 :=
  @merge 32 341 2 3 row32a341n2 row32a343n3

theorem row32a337n9 : Block 32 337 9 :=
  @merge 32 337 4 5 row32a337n4 row32a341n5

theorem row32a328n18 : Block 32 328 18 :=
  @merge 32 328 9 9 row32a328n9 row32a337n9

theorem row32a311n35 : Block 32 311 35 :=
  @merge 32 311 17 18 row32a311n17 row32a328n18

theorem s32a346u13 : After 32 346 13 18 :=
  after_end 346 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a346u13)

theorem s32a346u6 : After 32 346 6 25 :=
  after_step 346 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a346u6) s32a346u13

theorem s32a346u0 : After 32 346 0 31 :=
  after_step 346 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a346u0) s32a346u6

theorem row32a346n1 : Block 32 346 1 :=
  after_row 346 31 (by decide) s32a346u0

theorem s32a347u13 : After 32 347 13 18 :=
  after_end 347 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a347u13)

theorem s32a347u6 : After 32 347 6 25 :=
  after_step 347 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a347u6) s32a347u13

theorem s32a347u0 : After 32 347 0 31 :=
  after_step 347 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a347u0) s32a347u6

theorem row32a347n1 : Block 32 347 1 :=
  after_row 347 31 (by decide) s32a347u0

theorem row32a346n2 : Block 32 346 2 :=
  @merge 32 346 1 1 row32a346n1 row32a347n1

theorem s32a348u13 : After 32 348 13 18 :=
  after_end 348 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a348u13)

theorem s32a348u6 : After 32 348 6 25 :=
  after_step 348 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a348u6) s32a348u13

theorem s32a348u0 : After 32 348 0 31 :=
  after_step 348 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a348u0) s32a348u6

theorem row32a348n1 : Block 32 348 1 :=
  after_row 348 31 (by decide) s32a348u0

theorem s32a349u13 : After 32 349 13 18 :=
  after_end 349 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a349u13)

theorem s32a349u6 : After 32 349 6 25 :=
  after_step 349 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a349u6) s32a349u13

theorem s32a349u0 : After 32 349 0 31 :=
  after_step 349 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a349u0) s32a349u6

theorem row32a349n1 : Block 32 349 1 :=
  after_row 349 31 (by decide) s32a349u0

theorem row32a348n2 : Block 32 348 2 :=
  @merge 32 348 1 1 row32a348n1 row32a349n1

theorem row32a346n4 : Block 32 346 4 :=
  @merge 32 346 2 2 row32a346n2 row32a348n2

theorem s32a350u13 : After 32 350 13 18 :=
  after_end 350 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a350u13)

theorem s32a350u6 : After 32 350 6 25 :=
  after_step 350 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a350u6) s32a350u13

theorem s32a350u0 : After 32 350 0 31 :=
  after_step 350 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a350u0) s32a350u6

theorem row32a350n1 : Block 32 350 1 :=
  after_row 350 31 (by decide) s32a350u0

theorem s32a351u13 : After 32 351 13 18 :=
  after_end 351 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a351u13)

theorem s32a351u6 : After 32 351 6 25 :=
  after_step 351 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a351u6) s32a351u13

theorem s32a351u0 : After 32 351 0 31 :=
  after_step 351 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a351u0) s32a351u6

theorem row32a351n1 : Block 32 351 1 :=
  after_row 351 31 (by decide) s32a351u0

theorem row32a350n2 : Block 32 350 2 :=
  @merge 32 350 1 1 row32a350n1 row32a351n1

theorem s32a352u13 : After 32 352 13 18 :=
  after_end 352 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a352u13)

theorem s32a352u6 : After 32 352 6 25 :=
  after_step 352 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a352u6) s32a352u13

theorem s32a352u0 : After 32 352 0 31 :=
  after_step 352 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a352u0) s32a352u6

theorem row32a352n1 : Block 32 352 1 :=
  after_row 352 31 (by decide) s32a352u0

theorem s32a353u13 : After 32 353 13 18 :=
  after_end 353 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a353u13)

theorem s32a353u6 : After 32 353 6 25 :=
  after_step 353 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a353u6) s32a353u13

theorem s32a353u0 : After 32 353 0 31 :=
  after_step 353 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a353u0) s32a353u6

theorem row32a353n1 : Block 32 353 1 :=
  after_row 353 31 (by decide) s32a353u0

theorem row32a352n2 : Block 32 352 2 :=
  @merge 32 352 1 1 row32a352n1 row32a353n1

theorem row32a350n4 : Block 32 350 4 :=
  @merge 32 350 2 2 row32a350n2 row32a352n2

theorem row32a346n8 : Block 32 346 8 :=
  @merge 32 346 4 4 row32a346n4 row32a350n4

theorem s32a354u13 : After 32 354 13 18 :=
  after_end 354 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a354u13)

theorem s32a354u6 : After 32 354 6 25 :=
  after_step 354 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a354u6) s32a354u13

theorem s32a354u0 : After 32 354 0 31 :=
  after_step 354 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a354u0) s32a354u6

theorem row32a354n1 : Block 32 354 1 :=
  after_row 354 31 (by decide) s32a354u0

theorem s32a355u13 : After 32 355 13 18 :=
  after_end 355 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a355u13)

theorem s32a355u6 : After 32 355 6 25 :=
  after_step 355 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a355u6) s32a355u13

theorem s32a355u0 : After 32 355 0 31 :=
  after_step 355 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a355u0) s32a355u6

theorem row32a355n1 : Block 32 355 1 :=
  after_row 355 31 (by decide) s32a355u0

theorem row32a354n2 : Block 32 354 2 :=
  @merge 32 354 1 1 row32a354n1 row32a355n1

theorem s32a356u13 : After 32 356 13 18 :=
  after_end 356 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a356u13)

theorem s32a356u6 : After 32 356 6 25 :=
  after_step 356 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a356u6) s32a356u13

theorem s32a356u0 : After 32 356 0 31 :=
  after_step 356 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a356u0) s32a356u6

theorem row32a356n1 : Block 32 356 1 :=
  after_row 356 31 (by decide) s32a356u0

theorem s32a357u13 : After 32 357 13 18 :=
  after_end 357 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a357u13)

theorem s32a357u6 : After 32 357 6 25 :=
  after_step 357 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a357u6) s32a357u13

theorem s32a357u0 : After 32 357 0 31 :=
  after_step 357 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a357u0) s32a357u6

theorem row32a357n1 : Block 32 357 1 :=
  after_row 357 31 (by decide) s32a357u0

theorem row32a356n2 : Block 32 356 2 :=
  @merge 32 356 1 1 row32a356n1 row32a357n1

theorem row32a354n4 : Block 32 354 4 :=
  @merge 32 354 2 2 row32a354n2 row32a356n2

theorem s32a358u13 : After 32 358 13 18 :=
  after_end 358 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a358u13)

theorem s32a358u6 : After 32 358 6 25 :=
  after_step 358 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a358u6) s32a358u13

theorem s32a358u0 : After 32 358 0 31 :=
  after_step 358 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a358u0) s32a358u6

theorem row32a358n1 : Block 32 358 1 :=
  after_row 358 31 (by decide) s32a358u0

theorem s32a359u13 : After 32 359 13 18 :=
  after_end 359 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a359u13)

theorem s32a359u6 : After 32 359 6 25 :=
  after_step 359 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a359u6) s32a359u13

theorem s32a359u0 : After 32 359 0 31 :=
  after_step 359 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a359u0) s32a359u6

theorem row32a359n1 : Block 32 359 1 :=
  after_row 359 31 (by decide) s32a359u0

theorem row32a358n2 : Block 32 358 2 :=
  @merge 32 358 1 1 row32a358n1 row32a359n1

theorem s32a360u13 : After 32 360 13 18 :=
  after_end 360 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a360u13)

theorem s32a360u6 : After 32 360 6 25 :=
  after_step 360 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a360u6) s32a360u13

theorem s32a360u0 : After 32 360 0 31 :=
  after_step 360 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a360u0) s32a360u6

theorem row32a360n1 : Block 32 360 1 :=
  after_row 360 31 (by decide) s32a360u0

theorem s32a361u13 : After 32 361 13 18 :=
  after_end 361 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a361u13)

theorem s32a361u6 : After 32 361 6 25 :=
  after_step 361 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a361u6) s32a361u13

theorem s32a361u0 : After 32 361 0 31 :=
  after_step 361 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a361u0) s32a361u6

theorem row32a361n1 : Block 32 361 1 :=
  after_row 361 31 (by decide) s32a361u0

theorem s32a362u13 : After 32 362 13 18 :=
  after_end 362 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a362u13)

theorem s32a362u6 : After 32 362 6 25 :=
  after_step 362 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a362u6) s32a362u13

theorem s32a362u0 : After 32 362 0 31 :=
  after_step 362 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a362u0) s32a362u6

theorem row32a362n1 : Block 32 362 1 :=
  after_row 362 31 (by decide) s32a362u0

theorem row32a361n2 : Block 32 361 2 :=
  @merge 32 361 1 1 row32a361n1 row32a362n1

theorem row32a360n3 : Block 32 360 3 :=
  @merge 32 360 1 2 row32a360n1 row32a361n2

theorem row32a358n5 : Block 32 358 5 :=
  @merge 32 358 2 3 row32a358n2 row32a360n3

theorem row32a354n9 : Block 32 354 9 :=
  @merge 32 354 4 5 row32a354n4 row32a358n5

theorem row32a346n17 : Block 32 346 17 :=
  @merge 32 346 8 9 row32a346n8 row32a354n9

theorem s32a363u13 : After 32 363 13 18 :=
  after_end 363 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a363u13)

theorem s32a363u6 : After 32 363 6 25 :=
  after_step 363 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a363u6) s32a363u13

theorem s32a363u0 : After 32 363 0 31 :=
  after_step 363 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a363u0) s32a363u6

theorem row32a363n1 : Block 32 363 1 :=
  after_row 363 31 (by decide) s32a363u0

theorem s32a364u13 : After 32 364 13 18 :=
  after_end 364 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a364u13)

theorem s32a364u6 : After 32 364 6 25 :=
  after_step 364 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a364u6) s32a364u13

theorem s32a364u0 : After 32 364 0 31 :=
  after_step 364 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a364u0) s32a364u6

theorem row32a364n1 : Block 32 364 1 :=
  after_row 364 31 (by decide) s32a364u0

theorem row32a363n2 : Block 32 363 2 :=
  @merge 32 363 1 1 row32a363n1 row32a364n1

theorem s32a365u13 : After 32 365 13 18 :=
  after_end 365 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a365u13)

theorem s32a365u6 : After 32 365 6 25 :=
  after_step 365 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a365u6) s32a365u13

theorem s32a365u0 : After 32 365 0 31 :=
  after_step 365 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a365u0) s32a365u6

theorem row32a365n1 : Block 32 365 1 :=
  after_row 365 31 (by decide) s32a365u0

theorem s32a366u13 : After 32 366 13 18 :=
  after_end 366 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a366u13)

theorem s32a366u6 : After 32 366 6 25 :=
  after_step 366 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a366u6) s32a366u13

theorem s32a366u0 : After 32 366 0 31 :=
  after_step 366 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a366u0) s32a366u6

theorem row32a366n1 : Block 32 366 1 :=
  after_row 366 31 (by decide) s32a366u0

theorem row32a365n2 : Block 32 365 2 :=
  @merge 32 365 1 1 row32a365n1 row32a366n1

theorem row32a363n4 : Block 32 363 4 :=
  @merge 32 363 2 2 row32a363n2 row32a365n2

theorem s32a367u13 : After 32 367 13 18 :=
  after_end 367 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a367u13)

theorem s32a367u6 : After 32 367 6 25 :=
  after_step 367 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a367u6) s32a367u13

theorem s32a367u0 : After 32 367 0 31 :=
  after_step 367 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a367u0) s32a367u6

theorem row32a367n1 : Block 32 367 1 :=
  after_row 367 31 (by decide) s32a367u0

theorem s32a368u13 : After 32 368 13 18 :=
  after_end 368 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a368u13)

theorem s32a368u6 : After 32 368 6 25 :=
  after_step 368 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a368u6) s32a368u13

theorem s32a368u0 : After 32 368 0 31 :=
  after_step 368 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a368u0) s32a368u6

theorem row32a368n1 : Block 32 368 1 :=
  after_row 368 31 (by decide) s32a368u0

theorem row32a367n2 : Block 32 367 2 :=
  @merge 32 367 1 1 row32a367n1 row32a368n1

theorem s32a369u13 : After 32 369 13 18 :=
  after_end 369 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a369u13)

theorem s32a369u6 : After 32 369 6 25 :=
  after_step 369 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a369u6) s32a369u13

theorem s32a369u0 : After 32 369 0 31 :=
  after_step 369 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a369u0) s32a369u6

theorem row32a369n1 : Block 32 369 1 :=
  after_row 369 31 (by decide) s32a369u0

theorem s32a370u13 : After 32 370 13 18 :=
  after_end 370 13 18 (by decide) (by decide) (Light.liftFew Light.cs32a370u13)

theorem s32a370u6 : After 32 370 6 25 :=
  after_step 370 6 18 6 (by decide) (by decide) (Light.liftEarly Light.cs32a370u6) s32a370u13

theorem s32a370u0 : After 32 370 0 31 :=
  after_step 370 0 25 5 (by decide) (by decide) (Light.liftEarly Light.cs32a370u0) s32a370u6

theorem row32a370n1 : Block 32 370 1 :=
  after_row 370 31 (by decide) s32a370u0

theorem s32a371u12 : After 32 371 12 19 :=
  after_end 371 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a371u12)

theorem s32a371u5 : After 32 371 5 26 :=
  after_step 371 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a371u5) s32a371u12

theorem s32a371u0 : After 32 371 0 31 :=
  after_step 371 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a371u0) s32a371u5

theorem row32a371n1 : Block 32 371 1 :=
  after_row 371 31 (by decide) s32a371u0

theorem row32a370n2 : Block 32 370 2 :=
  @merge 32 370 1 1 row32a370n1 row32a371n1

theorem row32a369n3 : Block 32 369 3 :=
  @merge 32 369 1 2 row32a369n1 row32a370n2

theorem row32a367n5 : Block 32 367 5 :=
  @merge 32 367 2 3 row32a367n2 row32a369n3

theorem row32a363n9 : Block 32 363 9 :=
  @merge 32 363 4 5 row32a363n4 row32a367n5

theorem s32a372u12 : After 32 372 12 19 :=
  after_end 372 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a372u12)

theorem s32a372u5 : After 32 372 5 26 :=
  after_step 372 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a372u5) s32a372u12

theorem s32a372u0 : After 32 372 0 31 :=
  after_step 372 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a372u0) s32a372u5

theorem row32a372n1 : Block 32 372 1 :=
  after_row 372 31 (by decide) s32a372u0

theorem s32a373u12 : After 32 373 12 19 :=
  after_end 373 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a373u12)

theorem s32a373u5 : After 32 373 5 26 :=
  after_step 373 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a373u5) s32a373u12

theorem s32a373u0 : After 32 373 0 31 :=
  after_step 373 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a373u0) s32a373u5

theorem row32a373n1 : Block 32 373 1 :=
  after_row 373 31 (by decide) s32a373u0

theorem row32a372n2 : Block 32 372 2 :=
  @merge 32 372 1 1 row32a372n1 row32a373n1

theorem s32a374u12 : After 32 374 12 19 :=
  after_end 374 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a374u12)

theorem s32a374u5 : After 32 374 5 26 :=
  after_step 374 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a374u5) s32a374u12

theorem s32a374u0 : After 32 374 0 31 :=
  after_step 374 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a374u0) s32a374u5

theorem row32a374n1 : Block 32 374 1 :=
  after_row 374 31 (by decide) s32a374u0

theorem s32a375u12 : After 32 375 12 19 :=
  after_end 375 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a375u12)

theorem s32a375u5 : After 32 375 5 26 :=
  after_step 375 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a375u5) s32a375u12

theorem s32a375u0 : After 32 375 0 31 :=
  after_step 375 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a375u0) s32a375u5

theorem row32a375n1 : Block 32 375 1 :=
  after_row 375 31 (by decide) s32a375u0

theorem row32a374n2 : Block 32 374 2 :=
  @merge 32 374 1 1 row32a374n1 row32a375n1

theorem row32a372n4 : Block 32 372 4 :=
  @merge 32 372 2 2 row32a372n2 row32a374n2

theorem s32a376u12 : After 32 376 12 19 :=
  after_end 376 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a376u12)

theorem s32a376u5 : After 32 376 5 26 :=
  after_step 376 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a376u5) s32a376u12

theorem s32a376u0 : After 32 376 0 31 :=
  after_step 376 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a376u0) s32a376u5

theorem row32a376n1 : Block 32 376 1 :=
  after_row 376 31 (by decide) s32a376u0

theorem s32a377u12 : After 32 377 12 19 :=
  after_end 377 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a377u12)

theorem s32a377u5 : After 32 377 5 26 :=
  after_step 377 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a377u5) s32a377u12

theorem s32a377u0 : After 32 377 0 31 :=
  after_step 377 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a377u0) s32a377u5

theorem row32a377n1 : Block 32 377 1 :=
  after_row 377 31 (by decide) s32a377u0

theorem row32a376n2 : Block 32 376 2 :=
  @merge 32 376 1 1 row32a376n1 row32a377n1

theorem s32a378u12 : After 32 378 12 19 :=
  after_end 378 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a378u12)

theorem s32a378u5 : After 32 378 5 26 :=
  after_step 378 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a378u5) s32a378u12

theorem s32a378u0 : After 32 378 0 31 :=
  after_step 378 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a378u0) s32a378u5

theorem row32a378n1 : Block 32 378 1 :=
  after_row 378 31 (by decide) s32a378u0

theorem s32a379u12 : After 32 379 12 19 :=
  after_end 379 12 19 (by decide) (by decide) (Light.liftFew Light.cs32a379u12)

theorem s32a379u5 : After 32 379 5 26 :=
  after_step 379 5 19 6 (by decide) (by decide) (Light.liftEarly Light.cs32a379u5) s32a379u12

theorem s32a379u0 : After 32 379 0 31 :=
  after_step 379 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a379u0) s32a379u5

theorem row32a379n1 : Block 32 379 1 :=
  after_row 379 31 (by decide) s32a379u0

theorem s32a380u11 : After 32 380 11 20 :=
  after_end 380 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a380u11)

theorem s32a380u5 : After 32 380 5 26 :=
  after_step 380 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a380u5) s32a380u11

theorem s32a380u0 : After 32 380 0 31 :=
  after_step 380 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a380u0) s32a380u5

theorem row32a380n1 : Block 32 380 1 :=
  after_row 380 31 (by decide) s32a380u0

theorem row32a379n2 : Block 32 379 2 :=
  @merge 32 379 1 1 row32a379n1 row32a380n1

theorem row32a378n3 : Block 32 378 3 :=
  @merge 32 378 1 2 row32a378n1 row32a379n2

theorem row32a376n5 : Block 32 376 5 :=
  @merge 32 376 2 3 row32a376n2 row32a378n3

theorem row32a372n9 : Block 32 372 9 :=
  @merge 32 372 4 5 row32a372n4 row32a376n5

theorem row32a363n18 : Block 32 363 18 :=
  @merge 32 363 9 9 row32a363n9 row32a372n9

theorem row32a346n35 : Block 32 346 35 :=
  @merge 32 346 17 18 row32a346n17 row32a363n18

theorem s32a381u11 : After 32 381 11 20 :=
  after_end 381 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a381u11)

theorem s32a381u5 : After 32 381 5 26 :=
  after_step 381 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a381u5) s32a381u11

theorem s32a381u0 : After 32 381 0 31 :=
  after_step 381 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a381u0) s32a381u5

theorem row32a381n1 : Block 32 381 1 :=
  after_row 381 31 (by decide) s32a381u0

theorem s32a382u11 : After 32 382 11 20 :=
  after_end 382 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a382u11)

theorem s32a382u5 : After 32 382 5 26 :=
  after_step 382 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a382u5) s32a382u11

theorem s32a382u0 : After 32 382 0 31 :=
  after_step 382 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a382u0) s32a382u5

theorem row32a382n1 : Block 32 382 1 :=
  after_row 382 31 (by decide) s32a382u0

theorem row32a381n2 : Block 32 381 2 :=
  @merge 32 381 1 1 row32a381n1 row32a382n1

theorem s32a383u11 : After 32 383 11 20 :=
  after_end 383 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a383u11)

theorem s32a383u5 : After 32 383 5 26 :=
  after_step 383 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a383u5) s32a383u11

theorem s32a383u0 : After 32 383 0 31 :=
  after_step 383 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a383u0) s32a383u5

theorem row32a383n1 : Block 32 383 1 :=
  after_row 383 31 (by decide) s32a383u0

theorem s32a384u11 : After 32 384 11 20 :=
  after_end 384 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a384u11)

theorem s32a384u5 : After 32 384 5 26 :=
  after_step 384 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a384u5) s32a384u11

theorem s32a384u0 : After 32 384 0 31 :=
  after_step 384 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a384u0) s32a384u5

theorem row32a384n1 : Block 32 384 1 :=
  after_row 384 31 (by decide) s32a384u0

theorem row32a383n2 : Block 32 383 2 :=
  @merge 32 383 1 1 row32a383n1 row32a384n1

theorem row32a381n4 : Block 32 381 4 :=
  @merge 32 381 2 2 row32a381n2 row32a383n2

theorem s32a385u11 : After 32 385 11 20 :=
  after_end 385 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a385u11)

theorem s32a385u5 : After 32 385 5 26 :=
  after_step 385 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a385u5) s32a385u11

theorem s32a385u0 : After 32 385 0 31 :=
  after_step 385 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a385u0) s32a385u5

theorem row32a385n1 : Block 32 385 1 :=
  after_row 385 31 (by decide) s32a385u0

theorem s32a386u11 : After 32 386 11 20 :=
  after_end 386 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a386u11)

theorem s32a386u5 : After 32 386 5 26 :=
  after_step 386 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a386u5) s32a386u11

theorem s32a386u0 : After 32 386 0 31 :=
  after_step 386 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a386u0) s32a386u5

theorem row32a386n1 : Block 32 386 1 :=
  after_row 386 31 (by decide) s32a386u0

theorem row32a385n2 : Block 32 385 2 :=
  @merge 32 385 1 1 row32a385n1 row32a386n1

theorem s32a387u11 : After 32 387 11 20 :=
  after_end 387 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a387u11)

theorem s32a387u5 : After 32 387 5 26 :=
  after_step 387 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a387u5) s32a387u11

theorem s32a387u0 : After 32 387 0 31 :=
  after_step 387 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a387u0) s32a387u5

theorem row32a387n1 : Block 32 387 1 :=
  after_row 387 31 (by decide) s32a387u0

theorem s32a388u11 : After 32 388 11 20 :=
  after_end 388 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a388u11)

theorem s32a388u5 : After 32 388 5 26 :=
  after_step 388 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a388u5) s32a388u11

theorem s32a388u0 : After 32 388 0 31 :=
  after_step 388 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a388u0) s32a388u5

theorem row32a388n1 : Block 32 388 1 :=
  after_row 388 31 (by decide) s32a388u0

theorem row32a387n2 : Block 32 387 2 :=
  @merge 32 387 1 1 row32a387n1 row32a388n1

theorem row32a385n4 : Block 32 385 4 :=
  @merge 32 385 2 2 row32a385n2 row32a387n2

theorem row32a381n8 : Block 32 381 8 :=
  @merge 32 381 4 4 row32a381n4 row32a385n4

theorem s32a389u11 : After 32 389 11 20 :=
  after_end 389 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a389u11)

theorem s32a389u5 : After 32 389 5 26 :=
  after_step 389 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a389u5) s32a389u11

theorem s32a389u0 : After 32 389 0 31 :=
  after_step 389 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a389u0) s32a389u5

theorem row32a389n1 : Block 32 389 1 :=
  after_row 389 31 (by decide) s32a389u0

theorem s32a390u11 : After 32 390 11 20 :=
  after_end 390 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a390u11)

theorem s32a390u5 : After 32 390 5 26 :=
  after_step 390 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a390u5) s32a390u11

theorem s32a390u0 : After 32 390 0 31 :=
  after_step 390 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a390u0) s32a390u5

theorem row32a390n1 : Block 32 390 1 :=
  after_row 390 31 (by decide) s32a390u0

theorem row32a389n2 : Block 32 389 2 :=
  @merge 32 389 1 1 row32a389n1 row32a390n1

theorem s32a391u11 : After 32 391 11 20 :=
  after_end 391 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a391u11)

theorem s32a391u5 : After 32 391 5 26 :=
  after_step 391 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a391u5) s32a391u11

theorem s32a391u0 : After 32 391 0 31 :=
  after_step 391 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a391u0) s32a391u5

theorem row32a391n1 : Block 32 391 1 :=
  after_row 391 31 (by decide) s32a391u0

theorem s32a392u11 : After 32 392 11 20 :=
  after_end 392 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a392u11)

theorem s32a392u5 : After 32 392 5 26 :=
  after_step 392 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a392u5) s32a392u11

theorem s32a392u0 : After 32 392 0 31 :=
  after_step 392 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a392u0) s32a392u5

theorem row32a392n1 : Block 32 392 1 :=
  after_row 392 31 (by decide) s32a392u0

theorem row32a391n2 : Block 32 391 2 :=
  @merge 32 391 1 1 row32a391n1 row32a392n1

theorem row32a389n4 : Block 32 389 4 :=
  @merge 32 389 2 2 row32a389n2 row32a391n2

theorem s32a393u11 : After 32 393 11 20 :=
  after_end 393 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a393u11)

theorem s32a393u5 : After 32 393 5 26 :=
  after_step 393 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a393u5) s32a393u11

theorem s32a393u0 : After 32 393 0 31 :=
  after_step 393 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a393u0) s32a393u5

theorem row32a393n1 : Block 32 393 1 :=
  after_row 393 31 (by decide) s32a393u0

theorem s32a394u11 : After 32 394 11 20 :=
  after_end 394 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a394u11)

theorem s32a394u5 : After 32 394 5 26 :=
  after_step 394 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a394u5) s32a394u11

theorem s32a394u0 : After 32 394 0 31 :=
  after_step 394 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a394u0) s32a394u5

theorem row32a394n1 : Block 32 394 1 :=
  after_row 394 31 (by decide) s32a394u0

theorem row32a393n2 : Block 32 393 2 :=
  @merge 32 393 1 1 row32a393n1 row32a394n1

theorem s32a395u11 : After 32 395 11 20 :=
  after_end 395 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a395u11)

theorem s32a395u5 : After 32 395 5 26 :=
  after_step 395 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a395u5) s32a395u11

theorem s32a395u0 : After 32 395 0 31 :=
  after_step 395 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a395u0) s32a395u5

theorem row32a395n1 : Block 32 395 1 :=
  after_row 395 31 (by decide) s32a395u0

theorem s32a396u11 : After 32 396 11 20 :=
  after_end 396 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a396u11)

theorem s32a396u5 : After 32 396 5 26 :=
  after_step 396 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a396u5) s32a396u11

theorem s32a396u0 : After 32 396 0 31 :=
  after_step 396 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a396u0) s32a396u5

theorem row32a396n1 : Block 32 396 1 :=
  after_row 396 31 (by decide) s32a396u0

theorem s32a397u11 : After 32 397 11 20 :=
  after_end 397 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a397u11)

theorem s32a397u5 : After 32 397 5 26 :=
  after_step 397 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a397u5) s32a397u11

theorem s32a397u0 : After 32 397 0 31 :=
  after_step 397 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a397u0) s32a397u5

theorem row32a397n1 : Block 32 397 1 :=
  after_row 397 31 (by decide) s32a397u0

theorem row32a396n2 : Block 32 396 2 :=
  @merge 32 396 1 1 row32a396n1 row32a397n1

theorem row32a395n3 : Block 32 395 3 :=
  @merge 32 395 1 2 row32a395n1 row32a396n2

theorem row32a393n5 : Block 32 393 5 :=
  @merge 32 393 2 3 row32a393n2 row32a395n3

theorem row32a389n9 : Block 32 389 9 :=
  @merge 32 389 4 5 row32a389n4 row32a393n5

theorem row32a381n17 : Block 32 381 17 :=
  @merge 32 381 8 9 row32a381n8 row32a389n9

theorem s32a398u11 : After 32 398 11 20 :=
  after_end 398 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a398u11)

theorem s32a398u5 : After 32 398 5 26 :=
  after_step 398 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a398u5) s32a398u11

theorem s32a398u0 : After 32 398 0 31 :=
  after_step 398 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a398u0) s32a398u5

theorem row32a398n1 : Block 32 398 1 :=
  after_row 398 31 (by decide) s32a398u0

theorem s32a399u11 : After 32 399 11 20 :=
  after_end 399 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a399u11)

theorem s32a399u5 : After 32 399 5 26 :=
  after_step 399 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a399u5) s32a399u11

theorem s32a399u0 : After 32 399 0 31 :=
  after_step 399 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a399u0) s32a399u5

theorem row32a399n1 : Block 32 399 1 :=
  after_row 399 31 (by decide) s32a399u0

theorem row32a398n2 : Block 32 398 2 :=
  @merge 32 398 1 1 row32a398n1 row32a399n1

theorem s32a400u11 : After 32 400 11 20 :=
  after_end 400 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a400u11)

theorem s32a400u5 : After 32 400 5 26 :=
  after_step 400 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a400u5) s32a400u11

theorem s32a400u0 : After 32 400 0 31 :=
  after_step 400 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a400u0) s32a400u5

theorem row32a400n1 : Block 32 400 1 :=
  after_row 400 31 (by decide) s32a400u0

theorem s32a401u11 : After 32 401 11 20 :=
  after_end 401 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a401u11)

theorem s32a401u5 : After 32 401 5 26 :=
  after_step 401 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a401u5) s32a401u11

theorem s32a401u0 : After 32 401 0 31 :=
  after_step 401 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a401u0) s32a401u5

theorem row32a401n1 : Block 32 401 1 :=
  after_row 401 31 (by decide) s32a401u0

theorem row32a400n2 : Block 32 400 2 :=
  @merge 32 400 1 1 row32a400n1 row32a401n1

theorem row32a398n4 : Block 32 398 4 :=
  @merge 32 398 2 2 row32a398n2 row32a400n2

theorem s32a402u11 : After 32 402 11 20 :=
  after_end 402 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a402u11)

theorem s32a402u5 : After 32 402 5 26 :=
  after_step 402 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a402u5) s32a402u11

theorem s32a402u0 : After 32 402 0 31 :=
  after_step 402 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a402u0) s32a402u5

theorem row32a402n1 : Block 32 402 1 :=
  after_row 402 31 (by decide) s32a402u0

theorem s32a403u11 : After 32 403 11 20 :=
  after_end 403 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a403u11)

theorem s32a403u5 : After 32 403 5 26 :=
  after_step 403 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a403u5) s32a403u11

theorem s32a403u0 : After 32 403 0 31 :=
  after_step 403 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a403u0) s32a403u5

theorem row32a403n1 : Block 32 403 1 :=
  after_row 403 31 (by decide) s32a403u0

theorem row32a402n2 : Block 32 402 2 :=
  @merge 32 402 1 1 row32a402n1 row32a403n1

theorem s32a404u11 : After 32 404 11 20 :=
  after_end 404 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a404u11)

theorem s32a404u5 : After 32 404 5 26 :=
  after_step 404 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a404u5) s32a404u11

theorem s32a404u0 : After 32 404 0 31 :=
  after_step 404 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a404u0) s32a404u5

theorem row32a404n1 : Block 32 404 1 :=
  after_row 404 31 (by decide) s32a404u0

theorem s32a405u11 : After 32 405 11 20 :=
  after_end 405 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a405u11)

theorem s32a405u5 : After 32 405 5 26 :=
  after_step 405 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a405u5) s32a405u11

theorem s32a405u0 : After 32 405 0 31 :=
  after_step 405 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a405u0) s32a405u5

theorem row32a405n1 : Block 32 405 1 :=
  after_row 405 31 (by decide) s32a405u0

theorem s32a406u11 : After 32 406 11 20 :=
  after_end 406 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a406u11)

theorem s32a406u5 : After 32 406 5 26 :=
  after_step 406 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a406u5) s32a406u11

theorem s32a406u0 : After 32 406 0 31 :=
  after_step 406 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a406u0) s32a406u5

theorem row32a406n1 : Block 32 406 1 :=
  after_row 406 31 (by decide) s32a406u0

theorem row32a405n2 : Block 32 405 2 :=
  @merge 32 405 1 1 row32a405n1 row32a406n1

theorem row32a404n3 : Block 32 404 3 :=
  @merge 32 404 1 2 row32a404n1 row32a405n2

theorem row32a402n5 : Block 32 402 5 :=
  @merge 32 402 2 3 row32a402n2 row32a404n3

theorem row32a398n9 : Block 32 398 9 :=
  @merge 32 398 4 5 row32a398n4 row32a402n5

theorem s32a407u11 : After 32 407 11 20 :=
  after_end 407 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a407u11)

theorem s32a407u5 : After 32 407 5 26 :=
  after_step 407 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a407u5) s32a407u11

theorem s32a407u0 : After 32 407 0 31 :=
  after_step 407 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a407u0) s32a407u5

theorem row32a407n1 : Block 32 407 1 :=
  after_row 407 31 (by decide) s32a407u0

theorem s32a408u11 : After 32 408 11 20 :=
  after_end 408 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a408u11)

theorem s32a408u5 : After 32 408 5 26 :=
  after_step 408 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a408u5) s32a408u11

theorem s32a408u0 : After 32 408 0 31 :=
  after_step 408 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a408u0) s32a408u5

theorem row32a408n1 : Block 32 408 1 :=
  after_row 408 31 (by decide) s32a408u0

theorem row32a407n2 : Block 32 407 2 :=
  @merge 32 407 1 1 row32a407n1 row32a408n1

theorem s32a409u11 : After 32 409 11 20 :=
  after_end 409 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a409u11)

theorem s32a409u5 : After 32 409 5 26 :=
  after_step 409 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a409u5) s32a409u11

theorem s32a409u0 : After 32 409 0 31 :=
  after_step 409 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a409u0) s32a409u5

theorem row32a409n1 : Block 32 409 1 :=
  after_row 409 31 (by decide) s32a409u0

theorem s32a410u11 : After 32 410 11 20 :=
  after_end 410 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a410u11)

theorem s32a410u5 : After 32 410 5 26 :=
  after_step 410 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a410u5) s32a410u11

theorem s32a410u0 : After 32 410 0 31 :=
  after_step 410 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a410u0) s32a410u5

theorem row32a410n1 : Block 32 410 1 :=
  after_row 410 31 (by decide) s32a410u0

theorem row32a409n2 : Block 32 409 2 :=
  @merge 32 409 1 1 row32a409n1 row32a410n1

theorem row32a407n4 : Block 32 407 4 :=
  @merge 32 407 2 2 row32a407n2 row32a409n2

theorem s32a411u11 : After 32 411 11 20 :=
  after_end 411 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a411u11)

theorem s32a411u5 : After 32 411 5 26 :=
  after_step 411 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a411u5) s32a411u11

theorem s32a411u0 : After 32 411 0 31 :=
  after_step 411 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a411u0) s32a411u5

theorem row32a411n1 : Block 32 411 1 :=
  after_row 411 31 (by decide) s32a411u0

theorem s32a412u11 : After 32 412 11 20 :=
  after_end 412 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a412u11)

theorem s32a412u5 : After 32 412 5 26 :=
  after_step 412 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a412u5) s32a412u11

theorem s32a412u0 : After 32 412 0 31 :=
  after_step 412 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a412u0) s32a412u5

theorem row32a412n1 : Block 32 412 1 :=
  after_row 412 31 (by decide) s32a412u0

theorem row32a411n2 : Block 32 411 2 :=
  @merge 32 411 1 1 row32a411n1 row32a412n1

theorem s32a413u11 : After 32 413 11 20 :=
  after_end 413 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a413u11)

theorem s32a413u5 : After 32 413 5 26 :=
  after_step 413 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a413u5) s32a413u11

theorem s32a413u0 : After 32 413 0 31 :=
  after_step 413 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a413u0) s32a413u5

theorem row32a413n1 : Block 32 413 1 :=
  after_row 413 31 (by decide) s32a413u0

theorem s32a414u11 : After 32 414 11 20 :=
  after_end 414 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a414u11)

theorem s32a414u5 : After 32 414 5 26 :=
  after_step 414 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a414u5) s32a414u11

theorem s32a414u0 : After 32 414 0 31 :=
  after_step 414 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a414u0) s32a414u5

theorem row32a414n1 : Block 32 414 1 :=
  after_row 414 31 (by decide) s32a414u0

theorem s32a415u11 : After 32 415 11 20 :=
  after_end 415 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a415u11)

theorem s32a415u5 : After 32 415 5 26 :=
  after_step 415 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a415u5) s32a415u11

theorem s32a415u0 : After 32 415 0 31 :=
  after_step 415 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a415u0) s32a415u5

theorem row32a415n1 : Block 32 415 1 :=
  after_row 415 31 (by decide) s32a415u0

theorem row32a414n2 : Block 32 414 2 :=
  @merge 32 414 1 1 row32a414n1 row32a415n1

theorem row32a413n3 : Block 32 413 3 :=
  @merge 32 413 1 2 row32a413n1 row32a414n2

theorem row32a411n5 : Block 32 411 5 :=
  @merge 32 411 2 3 row32a411n2 row32a413n3

theorem row32a407n9 : Block 32 407 9 :=
  @merge 32 407 4 5 row32a407n4 row32a411n5

theorem row32a398n18 : Block 32 398 18 :=
  @merge 32 398 9 9 row32a398n9 row32a407n9

theorem row32a381n35 : Block 32 381 35 :=
  @merge 32 381 17 18 row32a381n17 row32a398n18

theorem s32a416u11 : After 32 416 11 20 :=
  after_end 416 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a416u11)

theorem s32a416u5 : After 32 416 5 26 :=
  after_step 416 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a416u5) s32a416u11

theorem s32a416u0 : After 32 416 0 31 :=
  after_step 416 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a416u0) s32a416u5

theorem row32a416n1 : Block 32 416 1 :=
  after_row 416 31 (by decide) s32a416u0

theorem s32a417u11 : After 32 417 11 20 :=
  after_end 417 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a417u11)

theorem s32a417u5 : After 32 417 5 26 :=
  after_step 417 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a417u5) s32a417u11

theorem s32a417u0 : After 32 417 0 31 :=
  after_step 417 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a417u0) s32a417u5

theorem row32a417n1 : Block 32 417 1 :=
  after_row 417 31 (by decide) s32a417u0

theorem row32a416n2 : Block 32 416 2 :=
  @merge 32 416 1 1 row32a416n1 row32a417n1

theorem s32a418u11 : After 32 418 11 20 :=
  after_end 418 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a418u11)

theorem s32a418u5 : After 32 418 5 26 :=
  after_step 418 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a418u5) s32a418u11

theorem s32a418u0 : After 32 418 0 31 :=
  after_step 418 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a418u0) s32a418u5

theorem row32a418n1 : Block 32 418 1 :=
  after_row 418 31 (by decide) s32a418u0

theorem s32a419u11 : After 32 419 11 20 :=
  after_end 419 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a419u11)

theorem s32a419u5 : After 32 419 5 26 :=
  after_step 419 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a419u5) s32a419u11

theorem s32a419u0 : After 32 419 0 31 :=
  after_step 419 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a419u0) s32a419u5

theorem row32a419n1 : Block 32 419 1 :=
  after_row 419 31 (by decide) s32a419u0

theorem row32a418n2 : Block 32 418 2 :=
  @merge 32 418 1 1 row32a418n1 row32a419n1

theorem row32a416n4 : Block 32 416 4 :=
  @merge 32 416 2 2 row32a416n2 row32a418n2

theorem s32a420u11 : After 32 420 11 20 :=
  after_end 420 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a420u11)

theorem s32a420u5 : After 32 420 5 26 :=
  after_step 420 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a420u5) s32a420u11

theorem s32a420u0 : After 32 420 0 31 :=
  after_step 420 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a420u0) s32a420u5

theorem row32a420n1 : Block 32 420 1 :=
  after_row 420 31 (by decide) s32a420u0

theorem s32a421u11 : After 32 421 11 20 :=
  after_end 421 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a421u11)

theorem s32a421u5 : After 32 421 5 26 :=
  after_step 421 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a421u5) s32a421u11

theorem s32a421u0 : After 32 421 0 31 :=
  after_step 421 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a421u0) s32a421u5

theorem row32a421n1 : Block 32 421 1 :=
  after_row 421 31 (by decide) s32a421u0

theorem row32a420n2 : Block 32 420 2 :=
  @merge 32 420 1 1 row32a420n1 row32a421n1

theorem s32a422u11 : After 32 422 11 20 :=
  after_end 422 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a422u11)

theorem s32a422u5 : After 32 422 5 26 :=
  after_step 422 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a422u5) s32a422u11

theorem s32a422u0 : After 32 422 0 31 :=
  after_step 422 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a422u0) s32a422u5

theorem row32a422n1 : Block 32 422 1 :=
  after_row 422 31 (by decide) s32a422u0

theorem s32a423u11 : After 32 423 11 20 :=
  after_end 423 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a423u11)

theorem s32a423u5 : After 32 423 5 26 :=
  after_step 423 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a423u5) s32a423u11

theorem s32a423u0 : After 32 423 0 31 :=
  after_step 423 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a423u0) s32a423u5

theorem row32a423n1 : Block 32 423 1 :=
  after_row 423 31 (by decide) s32a423u0

theorem row32a422n2 : Block 32 422 2 :=
  @merge 32 422 1 1 row32a422n1 row32a423n1

theorem row32a420n4 : Block 32 420 4 :=
  @merge 32 420 2 2 row32a420n2 row32a422n2

theorem row32a416n8 : Block 32 416 8 :=
  @merge 32 416 4 4 row32a416n4 row32a420n4

theorem s32a424u11 : After 32 424 11 20 :=
  after_end 424 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a424u11)

theorem s32a424u5 : After 32 424 5 26 :=
  after_step 424 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a424u5) s32a424u11

theorem s32a424u0 : After 32 424 0 31 :=
  after_step 424 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a424u0) s32a424u5

theorem row32a424n1 : Block 32 424 1 :=
  after_row 424 31 (by decide) s32a424u0

theorem s32a425u11 : After 32 425 11 20 :=
  after_end 425 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a425u11)

theorem s32a425u5 : After 32 425 5 26 :=
  after_step 425 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a425u5) s32a425u11

theorem s32a425u0 : After 32 425 0 31 :=
  after_step 425 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a425u0) s32a425u5

theorem row32a425n1 : Block 32 425 1 :=
  after_row 425 31 (by decide) s32a425u0

theorem row32a424n2 : Block 32 424 2 :=
  @merge 32 424 1 1 row32a424n1 row32a425n1

theorem s32a426u11 : After 32 426 11 20 :=
  after_end 426 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a426u11)

theorem s32a426u5 : After 32 426 5 26 :=
  after_step 426 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a426u5) s32a426u11

theorem s32a426u0 : After 32 426 0 31 :=
  after_step 426 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a426u0) s32a426u5

theorem row32a426n1 : Block 32 426 1 :=
  after_row 426 31 (by decide) s32a426u0

theorem s32a427u11 : After 32 427 11 20 :=
  after_end 427 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a427u11)

theorem s32a427u5 : After 32 427 5 26 :=
  after_step 427 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a427u5) s32a427u11

theorem s32a427u0 : After 32 427 0 31 :=
  after_step 427 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a427u0) s32a427u5

theorem row32a427n1 : Block 32 427 1 :=
  after_row 427 31 (by decide) s32a427u0

theorem row32a426n2 : Block 32 426 2 :=
  @merge 32 426 1 1 row32a426n1 row32a427n1

theorem row32a424n4 : Block 32 424 4 :=
  @merge 32 424 2 2 row32a424n2 row32a426n2

theorem s32a428u11 : After 32 428 11 20 :=
  after_end 428 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a428u11)

theorem s32a428u5 : After 32 428 5 26 :=
  after_step 428 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a428u5) s32a428u11

theorem s32a428u0 : After 32 428 0 31 :=
  after_step 428 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a428u0) s32a428u5

theorem row32a428n1 : Block 32 428 1 :=
  after_row 428 31 (by decide) s32a428u0

theorem s32a429u11 : After 32 429 11 20 :=
  after_end 429 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a429u11)

theorem s32a429u5 : After 32 429 5 26 :=
  after_step 429 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a429u5) s32a429u11

theorem s32a429u0 : After 32 429 0 31 :=
  after_step 429 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a429u0) s32a429u5

theorem row32a429n1 : Block 32 429 1 :=
  after_row 429 31 (by decide) s32a429u0

theorem row32a428n2 : Block 32 428 2 :=
  @merge 32 428 1 1 row32a428n1 row32a429n1

theorem s32a430u11 : After 32 430 11 20 :=
  after_end 430 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a430u11)

theorem s32a430u5 : After 32 430 5 26 :=
  after_step 430 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a430u5) s32a430u11

theorem s32a430u0 : After 32 430 0 31 :=
  after_step 430 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a430u0) s32a430u5

theorem row32a430n1 : Block 32 430 1 :=
  after_row 430 31 (by decide) s32a430u0

theorem s32a431u11 : After 32 431 11 20 :=
  after_end 431 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a431u11)

theorem s32a431u5 : After 32 431 5 26 :=
  after_step 431 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a431u5) s32a431u11

theorem s32a431u0 : After 32 431 0 31 :=
  after_step 431 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a431u0) s32a431u5

theorem row32a431n1 : Block 32 431 1 :=
  after_row 431 31 (by decide) s32a431u0

theorem row32a430n2 : Block 32 430 2 :=
  @merge 32 430 1 1 row32a430n1 row32a431n1

theorem row32a428n4 : Block 32 428 4 :=
  @merge 32 428 2 2 row32a428n2 row32a430n2

theorem row32a424n8 : Block 32 424 8 :=
  @merge 32 424 4 4 row32a424n4 row32a428n4

theorem row32a416n16 : Block 32 416 16 :=
  @merge 32 416 8 8 row32a416n8 row32a424n8

theorem s32a432u11 : After 32 432 11 20 :=
  after_end 432 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a432u11)

theorem s32a432u5 : After 32 432 5 26 :=
  after_step 432 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a432u5) s32a432u11

theorem s32a432u0 : After 32 432 0 31 :=
  after_step 432 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a432u0) s32a432u5

theorem row32a432n1 : Block 32 432 1 :=
  after_row 432 31 (by decide) s32a432u0

theorem s32a433u11 : After 32 433 11 20 :=
  after_end 433 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a433u11)

theorem s32a433u5 : After 32 433 5 26 :=
  after_step 433 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a433u5) s32a433u11

theorem s32a433u0 : After 32 433 0 31 :=
  after_step 433 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a433u0) s32a433u5

theorem row32a433n1 : Block 32 433 1 :=
  after_row 433 31 (by decide) s32a433u0

theorem row32a432n2 : Block 32 432 2 :=
  @merge 32 432 1 1 row32a432n1 row32a433n1

theorem s32a434u11 : After 32 434 11 20 :=
  after_end 434 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a434u11)

theorem s32a434u5 : After 32 434 5 26 :=
  after_step 434 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a434u5) s32a434u11

theorem s32a434u0 : After 32 434 0 31 :=
  after_step 434 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a434u0) s32a434u5

theorem row32a434n1 : Block 32 434 1 :=
  after_row 434 31 (by decide) s32a434u0

theorem s32a435u11 : After 32 435 11 20 :=
  after_end 435 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a435u11)

theorem s32a435u5 : After 32 435 5 26 :=
  after_step 435 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a435u5) s32a435u11

theorem s32a435u0 : After 32 435 0 31 :=
  after_step 435 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a435u0) s32a435u5

theorem row32a435n1 : Block 32 435 1 :=
  after_row 435 31 (by decide) s32a435u0

theorem row32a434n2 : Block 32 434 2 :=
  @merge 32 434 1 1 row32a434n1 row32a435n1

theorem row32a432n4 : Block 32 432 4 :=
  @merge 32 432 2 2 row32a432n2 row32a434n2

theorem s32a436u11 : After 32 436 11 20 :=
  after_end 436 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a436u11)

theorem s32a436u5 : After 32 436 5 26 :=
  after_step 436 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a436u5) s32a436u11

theorem s32a436u0 : After 32 436 0 31 :=
  after_step 436 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a436u0) s32a436u5

theorem row32a436n1 : Block 32 436 1 :=
  after_row 436 31 (by decide) s32a436u0

theorem s32a437u11 : After 32 437 11 20 :=
  after_end 437 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a437u11)

theorem s32a437u5 : After 32 437 5 26 :=
  after_step 437 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a437u5) s32a437u11

theorem s32a437u0 : After 32 437 0 31 :=
  after_step 437 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a437u0) s32a437u5

theorem row32a437n1 : Block 32 437 1 :=
  after_row 437 31 (by decide) s32a437u0

theorem row32a436n2 : Block 32 436 2 :=
  @merge 32 436 1 1 row32a436n1 row32a437n1

theorem s32a438u11 : After 32 438 11 20 :=
  after_end 438 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a438u11)

theorem s32a438u5 : After 32 438 5 26 :=
  after_step 438 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a438u5) s32a438u11

theorem s32a438u0 : After 32 438 0 31 :=
  after_step 438 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a438u0) s32a438u5

theorem row32a438n1 : Block 32 438 1 :=
  after_row 438 31 (by decide) s32a438u0

theorem s32a439u11 : After 32 439 11 20 :=
  after_end 439 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a439u11)

theorem s32a439u5 : After 32 439 5 26 :=
  after_step 439 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a439u5) s32a439u11

theorem s32a439u0 : After 32 439 0 31 :=
  after_step 439 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a439u0) s32a439u5

theorem row32a439n1 : Block 32 439 1 :=
  after_row 439 31 (by decide) s32a439u0

theorem row32a438n2 : Block 32 438 2 :=
  @merge 32 438 1 1 row32a438n1 row32a439n1

theorem row32a436n4 : Block 32 436 4 :=
  @merge 32 436 2 2 row32a436n2 row32a438n2

theorem row32a432n8 : Block 32 432 8 :=
  @merge 32 432 4 4 row32a432n4 row32a436n4

theorem s32a440u11 : After 32 440 11 20 :=
  after_end 440 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a440u11)

theorem s32a440u5 : After 32 440 5 26 :=
  after_step 440 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a440u5) s32a440u11

theorem s32a440u0 : After 32 440 0 31 :=
  after_step 440 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a440u0) s32a440u5

theorem row32a440n1 : Block 32 440 1 :=
  after_row 440 31 (by decide) s32a440u0

theorem s32a441u11 : After 32 441 11 20 :=
  after_end 441 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a441u11)

theorem s32a441u5 : After 32 441 5 26 :=
  after_step 441 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a441u5) s32a441u11

theorem s32a441u0 : After 32 441 0 31 :=
  after_step 441 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a441u0) s32a441u5

theorem row32a441n1 : Block 32 441 1 :=
  after_row 441 31 (by decide) s32a441u0

theorem row32a440n2 : Block 32 440 2 :=
  @merge 32 440 1 1 row32a440n1 row32a441n1

theorem s32a442u11 : After 32 442 11 20 :=
  after_end 442 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a442u11)

theorem s32a442u5 : After 32 442 5 26 :=
  after_step 442 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a442u5) s32a442u11

theorem s32a442u0 : After 32 442 0 31 :=
  after_step 442 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a442u0) s32a442u5

theorem row32a442n1 : Block 32 442 1 :=
  after_row 442 31 (by decide) s32a442u0

theorem s32a443u11 : After 32 443 11 20 :=
  after_end 443 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a443u11)

theorem s32a443u5 : After 32 443 5 26 :=
  after_step 443 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a443u5) s32a443u11

theorem s32a443u0 : After 32 443 0 31 :=
  after_step 443 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a443u0) s32a443u5

theorem row32a443n1 : Block 32 443 1 :=
  after_row 443 31 (by decide) s32a443u0

theorem row32a442n2 : Block 32 442 2 :=
  @merge 32 442 1 1 row32a442n1 row32a443n1

theorem row32a440n4 : Block 32 440 4 :=
  @merge 32 440 2 2 row32a440n2 row32a442n2

theorem s32a444u11 : After 32 444 11 20 :=
  after_end 444 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a444u11)

theorem s32a444u5 : After 32 444 5 26 :=
  after_step 444 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a444u5) s32a444u11

theorem s32a444u0 : After 32 444 0 31 :=
  after_step 444 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a444u0) s32a444u5

theorem row32a444n1 : Block 32 444 1 :=
  after_row 444 31 (by decide) s32a444u0

theorem s32a445u11 : After 32 445 11 20 :=
  after_end 445 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a445u11)

theorem s32a445u5 : After 32 445 5 26 :=
  after_step 445 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a445u5) s32a445u11

theorem s32a445u0 : After 32 445 0 31 :=
  after_step 445 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a445u0) s32a445u5

theorem row32a445n1 : Block 32 445 1 :=
  after_row 445 31 (by decide) s32a445u0

theorem row32a444n2 : Block 32 444 2 :=
  @merge 32 444 1 1 row32a444n1 row32a445n1

theorem s32a446u11 : After 32 446 11 20 :=
  after_end 446 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a446u11)

theorem s32a446u5 : After 32 446 5 26 :=
  after_step 446 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a446u5) s32a446u11

theorem s32a446u0 : After 32 446 0 31 :=
  after_step 446 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a446u0) s32a446u5

theorem row32a446n1 : Block 32 446 1 :=
  after_row 446 31 (by decide) s32a446u0

theorem s32a447u11 : After 32 447 11 20 :=
  after_end 447 11 20 (by decide) (by decide) (Light.liftFew Light.cs32a447u11)

theorem s32a447u5 : After 32 447 5 26 :=
  after_step 447 5 20 5 (by decide) (by decide) (Light.liftEarly Light.cs32a447u5) s32a447u11

theorem s32a447u0 : After 32 447 0 31 :=
  after_step 447 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a447u0) s32a447u5

theorem row32a447n1 : Block 32 447 1 :=
  after_row 447 31 (by decide) s32a447u0

theorem s32a448u17 : After 32 448 17 14 :=
  after_end 448 17 14 (by decide) (by decide) (Light.liftFew Light.cs32a448u17)

theorem s32a448u10 : After 32 448 10 21 :=
  after_step 448 10 14 6 (by decide) (by decide) (Light.liftEarly Light.cs32a448u10) s32a448u17

theorem s32a448u5 : After 32 448 5 26 :=
  after_step 448 5 21 4 (by decide) (by decide) (Light.liftEarly Light.cs32a448u5) s32a448u10

theorem s32a448u0 : After 32 448 0 31 :=
  after_step 448 0 26 4 (by decide) (by decide) (Light.liftEarly Light.cs32a448u0) s32a448u5

theorem row32a448n1 : Block 32 448 1 :=
  after_row 448 31 (by decide) s32a448u0

theorem row32a447n2 : Block 32 447 2 :=
  @merge 32 447 1 1 row32a447n1 row32a448n1

theorem row32a446n3 : Block 32 446 3 :=
  @merge 32 446 1 2 row32a446n1 row32a447n2

theorem row32a444n5 : Block 32 444 5 :=
  @merge 32 444 2 3 row32a444n2 row32a446n3

theorem row32a440n9 : Block 32 440 9 :=
  @merge 32 440 4 5 row32a440n4 row32a444n5

theorem row32a432n17 : Block 32 432 17 :=
  @merge 32 432 8 9 row32a432n8 row32a440n9

theorem row32a416n33 : Block 32 416 33 :=
  @merge 32 416 16 17 row32a416n16 row32a432n17

theorem row32a66n70 : Block 32 66 70 :=
  @merge 32 66 35 35 row32a66n35 row32a101n35

theorem row32a171n70 : Block 32 171 70 :=
  @merge 32 171 35 35 row32a171n35 row32a206n35

theorem row32a136n105 : Block 32 136 105 :=
  @merge 32 136 35 70 row32a136n35 row32a171n70

theorem row32a66n175 : Block 32 66 175 :=
  @merge 32 66 70 105 row32a66n70 row32a136n105

theorem row32a276n70 : Block 32 276 70 :=
  @merge 32 276 35 35 row32a276n35 row32a311n35

theorem row32a241n105 : Block 32 241 105 :=
  @merge 32 241 35 70 row32a241n35 row32a276n70

theorem row32a381n68 : Block 32 381 68 :=
  @merge 32 381 35 33 row32a381n35 row32a416n33

theorem row32a346n103 : Block 32 346 103 :=
  @merge 32 346 35 68 row32a346n35 row32a381n68

theorem row32a241n208 : Block 32 241 208 :=
  @merge 32 241 105 103 row32a241n105 row32a346n103

theorem row32a66n383 : Block 32 66 383 :=
  @merge 32 66 175 208 row32a66n175 row32a241n208

end PathPeriods.SearchBatch
