module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.BatchThirteen
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem row13a28n1 : Block 13 28 1 :=
  certified 12 28 1 (by decide) (by decide) (by decide +kernel)

theorem row13a29n1 : Block 13 29 1 :=
  certified 12 29 1 (by decide) (by decide) (by decide +kernel)

theorem row13a28n2 : Block 13 28 2 :=
  @merge 13 28 1 1 row13a28n1 row13a29n1

theorem row13a30n1 : Block 13 30 1 :=
  certified 12 30 1 (by decide) (by decide) (by decide +kernel)

theorem row13a31n1 : Block 13 31 1 :=
  certified 12 31 1 (by decide) (by decide) (by decide +kernel)

theorem row13a30n2 : Block 13 30 2 :=
  @merge 13 30 1 1 row13a30n1 row13a31n1

theorem row13a28n4 : Block 13 28 4 :=
  @merge 13 28 2 2 row13a28n2 row13a30n2

theorem row13a32n1 : Block 13 32 1 :=
  certified 12 32 1 (by decide) (by decide) (by decide +kernel)

theorem row13a33n1 : Block 13 33 1 :=
  certified 12 33 1 (by decide) (by decide) (by decide +kernel)

theorem row13a32n2 : Block 13 32 2 :=
  @merge 13 32 1 1 row13a32n1 row13a33n1

theorem row13a34n1 : Block 13 34 1 :=
  certified 12 34 1 (by decide) (by decide) (by decide +kernel)

theorem row13a35n1 : Block 13 35 1 :=
  certified 12 35 1 (by decide) (by decide) (by decide +kernel)

theorem row13a36n1 : Block 13 36 1 :=
  certified 12 36 1 (by decide) (by decide) (by decide +kernel)

theorem row13a35n2 : Block 13 35 2 :=
  @merge 13 35 1 1 row13a35n1 row13a36n1

theorem row13a34n3 : Block 13 34 3 :=
  @merge 13 34 1 2 row13a34n1 row13a35n2

theorem row13a32n5 : Block 13 32 5 :=
  @merge 13 32 2 3 row13a32n2 row13a34n3

theorem row13a28n9 : Block 13 28 9 :=
  @merge 13 28 4 5 row13a28n4 row13a32n5

theorem row13a37n1 : Block 13 37 1 :=
  certified 12 37 1 (by decide) (by decide) (by decide +kernel)

theorem row13a38n1 : Block 13 38 1 :=
  certified 12 38 1 (by decide) (by decide) (by decide +kernel)

theorem row13a37n2 : Block 13 37 2 :=
  @merge 13 37 1 1 row13a37n1 row13a38n1

theorem row13a39n1 : Block 13 39 1 :=
  certified 12 39 1 (by decide) (by decide) (by decide +kernel)

theorem row13a40n1 : Block 13 40 1 :=
  certified 12 40 1 (by decide) (by decide) (by decide +kernel)

theorem row13a41n1 : Block 13 41 1 :=
  certified 12 41 1 (by decide) (by decide) (by decide +kernel)

theorem row13a40n2 : Block 13 40 2 :=
  @merge 13 40 1 1 row13a40n1 row13a41n1

theorem row13a39n3 : Block 13 39 3 :=
  @merge 13 39 1 2 row13a39n1 row13a40n2

theorem row13a37n5 : Block 13 37 5 :=
  @merge 13 37 2 3 row13a37n2 row13a39n3

theorem row13a42n1 : Block 13 42 1 :=
  certified 12 42 1 (by decide) (by decide) (by decide +kernel)

theorem row13a43n1 : Block 13 43 1 :=
  certified 12 43 1 (by decide) (by decide) (by decide +kernel)

theorem row13a42n2 : Block 13 42 2 :=
  @merge 13 42 1 1 row13a42n1 row13a43n1

theorem row13a44n1 : Block 13 44 1 :=
  certified 12 44 1 (by decide) (by decide) (by decide +kernel)

theorem row13a45n1 : Block 13 45 1 :=
  certified 12 45 1 (by decide) (by decide) (by decide +kernel)

theorem row13a46n1 : Block 13 46 1 :=
  certified 12 46 1 (by decide) (by decide) (by decide +kernel)

theorem row13a45n2 : Block 13 45 2 :=
  @merge 13 45 1 1 row13a45n1 row13a46n1

theorem row13a44n3 : Block 13 44 3 :=
  @merge 13 44 1 2 row13a44n1 row13a45n2

theorem row13a42n5 : Block 13 42 5 :=
  @merge 13 42 2 3 row13a42n2 row13a44n3

theorem row13a37n10 : Block 13 37 10 :=
  @merge 13 37 5 5 row13a37n5 row13a42n5

theorem row13a28n19 : Block 13 28 19 :=
  @merge 13 28 9 10 row13a28n9 row13a37n10

theorem row13a47n1 : Block 13 47 1 :=
  certified 12 47 1 (by decide) (by decide) (by decide +kernel)

theorem row13a48n1 : Block 13 48 1 :=
  certified 12 48 1 (by decide) (by decide) (by decide +kernel)

theorem row13a47n2 : Block 13 47 2 :=
  @merge 13 47 1 1 row13a47n1 row13a48n1

theorem row13a49n1 : Block 13 49 1 :=
  certified 12 49 1 (by decide) (by decide) (by decide +kernel)

theorem row13a50n1 : Block 13 50 1 :=
  certified 12 50 1 (by decide) (by decide) (by decide +kernel)

theorem row13a49n2 : Block 13 49 2 :=
  @merge 13 49 1 1 row13a49n1 row13a50n1

theorem row13a47n4 : Block 13 47 4 :=
  @merge 13 47 2 2 row13a47n2 row13a49n2

theorem row13a51n1 : Block 13 51 1 :=
  certified 12 51 1 (by decide) (by decide) (by decide +kernel)

theorem row13a52n1 : Block 13 52 1 :=
  certified 12 52 1 (by decide) (by decide) (by decide +kernel)

theorem row13a51n2 : Block 13 51 2 :=
  @merge 13 51 1 1 row13a51n1 row13a52n1

theorem row13a53n1 : Block 13 53 1 :=
  certified 12 53 1 (by decide) (by decide) (by decide +kernel)

theorem row13a54n1 : Block 13 54 1 :=
  certified 12 54 1 (by decide) (by decide) (by decide +kernel)

theorem row13a55n1 : Block 13 55 1 :=
  certified 12 55 1 (by decide) (by decide) (by decide +kernel)

theorem row13a54n2 : Block 13 54 2 :=
  @merge 13 54 1 1 row13a54n1 row13a55n1

theorem row13a53n3 : Block 13 53 3 :=
  @merge 13 53 1 2 row13a53n1 row13a54n2

theorem row13a51n5 : Block 13 51 5 :=
  @merge 13 51 2 3 row13a51n2 row13a53n3

theorem row13a47n9 : Block 13 47 9 :=
  @merge 13 47 4 5 row13a47n4 row13a51n5

theorem row13a56n1 : Block 13 56 1 :=
  certified 12 56 1 (by decide) (by decide) (by decide +kernel)

theorem row13a57n1 : Block 13 57 1 :=
  certified 12 57 1 (by decide) (by decide) (by decide +kernel)

theorem row13a56n2 : Block 13 56 2 :=
  @merge 13 56 1 1 row13a56n1 row13a57n1

theorem row13a58n1 : Block 13 58 1 :=
  certified 12 58 1 (by decide) (by decide) (by decide +kernel)

theorem row13a59n1 : Block 13 59 1 :=
  certified 12 59 1 (by decide) (by decide) (by decide +kernel)

theorem row13a60n1 : Block 13 60 1 :=
  certified 12 60 1 (by decide) (by decide) (by decide +kernel)

theorem row13a59n2 : Block 13 59 2 :=
  @merge 13 59 1 1 row13a59n1 row13a60n1

theorem row13a58n3 : Block 13 58 3 :=
  @merge 13 58 1 2 row13a58n1 row13a59n2

theorem row13a56n5 : Block 13 56 5 :=
  @merge 13 56 2 3 row13a56n2 row13a58n3

theorem row13a61n1 : Block 13 61 1 :=
  certified 12 61 1 (by decide) (by decide) (by decide +kernel)

theorem row13a62n1 : Block 13 62 1 :=
  certified 12 62 1 (by decide) (by decide) (by decide +kernel)

theorem row13a61n2 : Block 13 61 2 :=
  @merge 13 61 1 1 row13a61n1 row13a62n1

theorem row13a63n1 : Block 13 63 1 :=
  certified 12 63 1 (by decide) (by decide) (by decide +kernel)

theorem row13a64n1 : Block 13 64 1 :=
  certified 12 64 1 (by decide) (by decide) (by decide +kernel)

theorem row13a65n1 : Block 13 65 1 :=
  certified 12 65 1 (by decide) (by decide) (by decide +kernel)

theorem row13a64n2 : Block 13 64 2 :=
  @merge 13 64 1 1 row13a64n1 row13a65n1

theorem row13a63n3 : Block 13 63 3 :=
  @merge 13 63 1 2 row13a63n1 row13a64n2

theorem row13a61n5 : Block 13 61 5 :=
  @merge 13 61 2 3 row13a61n2 row13a63n3

theorem row13a56n10 : Block 13 56 10 :=
  @merge 13 56 5 5 row13a56n5 row13a61n5

theorem row13a47n19 : Block 13 47 19 :=
  @merge 13 47 9 10 row13a47n9 row13a56n10

theorem row13a28n38 : Block 13 28 38 :=
  @merge 13 28 19 19 row13a28n19 row13a47n19

theorem row13a66n1 : Block 13 66 1 :=
  certified 12 66 1 (by decide) (by decide) (by decide +kernel)

theorem row13a67n1 : Block 13 67 1 :=
  certified 12 67 1 (by decide) (by decide) (by decide +kernel)

theorem row13a66n2 : Block 13 66 2 :=
  @merge 13 66 1 1 row13a66n1 row13a67n1

theorem row13a68n1 : Block 13 68 1 :=
  certified 12 68 1 (by decide) (by decide) (by decide +kernel)

theorem row13a69n1 : Block 13 69 1 :=
  certified 12 69 1 (by decide) (by decide) (by decide +kernel)

theorem row13a68n2 : Block 13 68 2 :=
  @merge 13 68 1 1 row13a68n1 row13a69n1

theorem row13a66n4 : Block 13 66 4 :=
  @merge 13 66 2 2 row13a66n2 row13a68n2

theorem row13a70n1 : Block 13 70 1 :=
  certified 12 70 1 (by decide) (by decide) (by decide +kernel)

theorem row13a71n1 : Block 13 71 1 :=
  certified 12 71 1 (by decide) (by decide) (by decide +kernel)

theorem row13a70n2 : Block 13 70 2 :=
  @merge 13 70 1 1 row13a70n1 row13a71n1

theorem row13a72n1 : Block 13 72 1 :=
  certified 12 72 1 (by decide) (by decide) (by decide +kernel)

theorem row13a73n1 : Block 13 73 1 :=
  certified 12 73 1 (by decide) (by decide) (by decide +kernel)

theorem row13a74n1 : Block 13 74 1 :=
  certified 12 74 1 (by decide) (by decide) (by decide +kernel)

theorem row13a73n2 : Block 13 73 2 :=
  @merge 13 73 1 1 row13a73n1 row13a74n1

theorem row13a72n3 : Block 13 72 3 :=
  @merge 13 72 1 2 row13a72n1 row13a73n2

theorem row13a70n5 : Block 13 70 5 :=
  @merge 13 70 2 3 row13a70n2 row13a72n3

theorem row13a66n9 : Block 13 66 9 :=
  @merge 13 66 4 5 row13a66n4 row13a70n5

theorem row13a75n1 : Block 13 75 1 :=
  certified 12 75 1 (by decide) (by decide) (by decide +kernel)

theorem row13a76n1 : Block 13 76 1 :=
  certified 12 76 1 (by decide) (by decide) (by decide +kernel)

theorem row13a75n2 : Block 13 75 2 :=
  @merge 13 75 1 1 row13a75n1 row13a76n1

theorem row13a77n1 : Block 13 77 1 :=
  certified 12 77 1 (by decide) (by decide) (by decide +kernel)

theorem row13a78n1 : Block 13 78 1 :=
  certified 12 78 1 (by decide) (by decide) (by decide +kernel)

theorem row13a79n1 : Block 13 79 1 :=
  certified 12 79 1 (by decide) (by decide) (by decide +kernel)

theorem row13a78n2 : Block 13 78 2 :=
  @merge 13 78 1 1 row13a78n1 row13a79n1

theorem row13a77n3 : Block 13 77 3 :=
  @merge 13 77 1 2 row13a77n1 row13a78n2

theorem row13a75n5 : Block 13 75 5 :=
  @merge 13 75 2 3 row13a75n2 row13a77n3

theorem row13a80n1 : Block 13 80 1 :=
  certified 12 80 1 (by decide) (by decide) (by decide +kernel)

theorem row13a81n1 : Block 13 81 1 :=
  certified 12 81 1 (by decide) (by decide) (by decide +kernel)

theorem row13a80n2 : Block 13 80 2 :=
  @merge 13 80 1 1 row13a80n1 row13a81n1

theorem row13a82n1 : Block 13 82 1 :=
  certified 12 82 1 (by decide) (by decide) (by decide +kernel)

theorem row13a83n1 : Block 13 83 1 :=
  certified 12 83 1 (by decide) (by decide) (by decide +kernel)

theorem row13a84n1 : Block 13 84 1 :=
  certified 12 84 1 (by decide) (by decide) (by decide +kernel)

theorem row13a83n2 : Block 13 83 2 :=
  @merge 13 83 1 1 row13a83n1 row13a84n1

theorem row13a82n3 : Block 13 82 3 :=
  @merge 13 82 1 2 row13a82n1 row13a83n2

theorem row13a80n5 : Block 13 80 5 :=
  @merge 13 80 2 3 row13a80n2 row13a82n3

theorem row13a75n10 : Block 13 75 10 :=
  @merge 13 75 5 5 row13a75n5 row13a80n5

theorem row13a66n19 : Block 13 66 19 :=
  @merge 13 66 9 10 row13a66n9 row13a75n10

theorem row13a85n1 : Block 13 85 1 :=
  certified 12 85 1 (by decide) (by decide) (by decide +kernel)

theorem row13a86n1 : Block 13 86 1 :=
  certified 12 86 1 (by decide) (by decide) (by decide +kernel)

theorem row13a85n2 : Block 13 85 2 :=
  @merge 13 85 1 1 row13a85n1 row13a86n1

theorem row13a87n1 : Block 13 87 1 :=
  certified 12 87 1 (by decide) (by decide) (by decide +kernel)

theorem row13a88n1 : Block 13 88 1 :=
  certified 12 88 1 (by decide) (by decide) (by decide +kernel)

theorem row13a89n1 : Block 13 89 1 :=
  certified 12 89 1 (by decide) (by decide) (by decide +kernel)

theorem row13a88n2 : Block 13 88 2 :=
  @merge 13 88 1 1 row13a88n1 row13a89n1

theorem row13a87n3 : Block 13 87 3 :=
  @merge 13 87 1 2 row13a87n1 row13a88n2

theorem row13a85n5 : Block 13 85 5 :=
  @merge 13 85 2 3 row13a85n2 row13a87n3

theorem row13a90n1 : Block 13 90 1 :=
  certified 12 90 1 (by decide) (by decide) (by decide +kernel)

theorem row13a91n1 : Block 13 91 1 :=
  certified 12 91 1 (by decide) (by decide) (by decide +kernel)

theorem row13a90n2 : Block 13 90 2 :=
  @merge 13 90 1 1 row13a90n1 row13a91n1

theorem row13a92n1 : Block 13 92 1 :=
  certified 12 92 1 (by decide) (by decide) (by decide +kernel)

theorem row13a93n1 : Block 13 93 1 :=
  certified 12 93 1 (by decide) (by decide) (by decide +kernel)

theorem row13a94n1 : Block 13 94 1 :=
  certified 12 94 1 (by decide) (by decide) (by decide +kernel)

theorem row13a93n2 : Block 13 93 2 :=
  @merge 13 93 1 1 row13a93n1 row13a94n1

theorem row13a92n3 : Block 13 92 3 :=
  @merge 13 92 1 2 row13a92n1 row13a93n2

theorem row13a90n5 : Block 13 90 5 :=
  @merge 13 90 2 3 row13a90n2 row13a92n3

theorem row13a85n10 : Block 13 85 10 :=
  @merge 13 85 5 5 row13a85n5 row13a90n5

theorem row13a95n1 : Block 13 95 1 :=
  certified 12 95 1 (by decide) (by decide) (by decide +kernel)

theorem row13a96n1 : Block 13 96 1 :=
  certified 12 96 1 (by decide) (by decide) (by decide +kernel)

theorem row13a95n2 : Block 13 95 2 :=
  @merge 13 95 1 1 row13a95n1 row13a96n1

theorem row13a97n1 : Block 13 97 1 :=
  certified 12 97 1 (by decide) (by decide) (by decide +kernel)

theorem row13a98n1 : Block 13 98 1 :=
  certified 12 98 1 (by decide) (by decide) (by decide +kernel)

theorem row13a99n1 : Block 13 99 1 :=
  certified 12 99 1 (by decide) (by decide) (by decide +kernel)

theorem row13a98n2 : Block 13 98 2 :=
  @merge 13 98 1 1 row13a98n1 row13a99n1

theorem row13a97n3 : Block 13 97 3 :=
  @merge 13 97 1 2 row13a97n1 row13a98n2

theorem row13a95n5 : Block 13 95 5 :=
  @merge 13 95 2 3 row13a95n2 row13a97n3

theorem row13a100n1 : Block 13 100 1 :=
  certified 12 100 1 (by decide) (by decide) (by decide +kernel)

theorem row13a101n1 : Block 13 101 1 :=
  certified 12 101 1 (by decide) (by decide) (by decide +kernel)

theorem row13a100n2 : Block 13 100 2 :=
  @merge 13 100 1 1 row13a100n1 row13a101n1

theorem row13a102n1 : Block 13 102 1 :=
  certified 12 102 1 (by decide) (by decide) (by decide +kernel)

theorem row13a103n1 : Block 13 103 1 :=
  certified 12 103 1 (by decide) (by decide) (by decide +kernel)

theorem row13a104n1 : Block 13 104 1 :=
  certified 12 104 1 (by decide) (by decide) (by decide +kernel)

theorem row13a103n2 : Block 13 103 2 :=
  @merge 13 103 1 1 row13a103n1 row13a104n1

theorem row13a102n3 : Block 13 102 3 :=
  @merge 13 102 1 2 row13a102n1 row13a103n2

theorem row13a100n5 : Block 13 100 5 :=
  @merge 13 100 2 3 row13a100n2 row13a102n3

theorem row13a95n10 : Block 13 95 10 :=
  @merge 13 95 5 5 row13a95n5 row13a100n5

theorem row13a85n20 : Block 13 85 20 :=
  @merge 13 85 10 10 row13a85n10 row13a95n10

theorem row13a66n39 : Block 13 66 39 :=
  @merge 13 66 19 20 row13a66n19 row13a85n20

theorem row13a28n77 : Block 13 28 77 :=
  @merge 13 28 38 39 row13a28n38 row13a66n39

theorem row13a105n1 : Block 13 105 1 :=
  certified 12 105 1 (by decide) (by decide) (by decide +kernel)

theorem row13a106n1 : Block 13 106 1 :=
  certified 12 106 1 (by decide) (by decide) (by decide +kernel)

theorem row13a105n2 : Block 13 105 2 :=
  @merge 13 105 1 1 row13a105n1 row13a106n1

theorem row13a107n1 : Block 13 107 1 :=
  certified 12 107 1 (by decide) (by decide) (by decide +kernel)

theorem row13a108n1 : Block 13 108 1 :=
  certified 12 108 1 (by decide) (by decide) (by decide +kernel)

theorem row13a107n2 : Block 13 107 2 :=
  @merge 13 107 1 1 row13a107n1 row13a108n1

theorem row13a105n4 : Block 13 105 4 :=
  @merge 13 105 2 2 row13a105n2 row13a107n2

theorem row13a109n1 : Block 13 109 1 :=
  certified 12 109 1 (by decide) (by decide) (by decide +kernel)

theorem row13a110n1 : Block 13 110 1 :=
  certified 12 110 1 (by decide) (by decide) (by decide +kernel)

theorem row13a109n2 : Block 13 109 2 :=
  @merge 13 109 1 1 row13a109n1 row13a110n1

theorem row13a111n1 : Block 13 111 1 :=
  certified 12 111 1 (by decide) (by decide) (by decide +kernel)

theorem row13a112n1 : Block 13 112 1 :=
  certified 12 112 1 (by decide) (by decide) (by decide +kernel)

theorem row13a113n1 : Block 13 113 1 :=
  certified 12 113 1 (by decide) (by decide) (by decide +kernel)

theorem row13a112n2 : Block 13 112 2 :=
  @merge 13 112 1 1 row13a112n1 row13a113n1

theorem row13a111n3 : Block 13 111 3 :=
  @merge 13 111 1 2 row13a111n1 row13a112n2

theorem row13a109n5 : Block 13 109 5 :=
  @merge 13 109 2 3 row13a109n2 row13a111n3

theorem row13a105n9 : Block 13 105 9 :=
  @merge 13 105 4 5 row13a105n4 row13a109n5

theorem row13a114n1 : Block 13 114 1 :=
  certified 12 114 1 (by decide) (by decide) (by decide +kernel)

theorem row13a115n1 : Block 13 115 1 :=
  certified 12 115 1 (by decide) (by decide) (by decide +kernel)

theorem row13a114n2 : Block 13 114 2 :=
  @merge 13 114 1 1 row13a114n1 row13a115n1

theorem row13a116n1 : Block 13 116 1 :=
  certified 12 116 1 (by decide) (by decide) (by decide +kernel)

theorem row13a117n1 : Block 13 117 1 :=
  certified 12 117 1 (by decide) (by decide) (by decide +kernel)

theorem row13a118n1 : Block 13 118 1 :=
  certified 12 118 1 (by decide) (by decide) (by decide +kernel)

theorem row13a117n2 : Block 13 117 2 :=
  @merge 13 117 1 1 row13a117n1 row13a118n1

theorem row13a116n3 : Block 13 116 3 :=
  @merge 13 116 1 2 row13a116n1 row13a117n2

theorem row13a114n5 : Block 13 114 5 :=
  @merge 13 114 2 3 row13a114n2 row13a116n3

theorem row13a119n1 : Block 13 119 1 :=
  certified 12 119 1 (by decide) (by decide) (by decide +kernel)

theorem row13a120n1 : Block 13 120 1 :=
  certified 12 120 1 (by decide) (by decide) (by decide +kernel)

theorem row13a119n2 : Block 13 119 2 :=
  @merge 13 119 1 1 row13a119n1 row13a120n1

theorem row13a121n1 : Block 13 121 1 :=
  certified 12 121 1 (by decide) (by decide) (by decide +kernel)

theorem row13a122n1 : Block 13 122 1 :=
  certified 12 122 1 (by decide) (by decide) (by decide +kernel)

theorem row13a123n1 : Block 13 123 1 :=
  certified 12 123 1 (by decide) (by decide) (by decide +kernel)

theorem row13a122n2 : Block 13 122 2 :=
  @merge 13 122 1 1 row13a122n1 row13a123n1

theorem row13a121n3 : Block 13 121 3 :=
  @merge 13 121 1 2 row13a121n1 row13a122n2

theorem row13a119n5 : Block 13 119 5 :=
  @merge 13 119 2 3 row13a119n2 row13a121n3

theorem row13a114n10 : Block 13 114 10 :=
  @merge 13 114 5 5 row13a114n5 row13a119n5

theorem row13a105n19 : Block 13 105 19 :=
  @merge 13 105 9 10 row13a105n9 row13a114n10

theorem row13a124n1 : Block 13 124 1 :=
  certified 12 124 1 (by decide) (by decide) (by decide +kernel)

theorem row13a125n1 : Block 13 125 1 :=
  certified 12 125 1 (by decide) (by decide) (by decide +kernel)

theorem row13a124n2 : Block 13 124 2 :=
  @merge 13 124 1 1 row13a124n1 row13a125n1

theorem row13a126n1 : Block 13 126 1 :=
  certified 12 126 1 (by decide) (by decide) (by decide +kernel)

theorem row13a127n1 : Block 13 127 1 :=
  certified 12 127 1 (by decide) (by decide) (by decide +kernel)

theorem row13a128n1 : Block 13 128 1 :=
  certified 12 128 1 (by decide) (by decide) (by decide +kernel)

theorem row13a127n2 : Block 13 127 2 :=
  @merge 13 127 1 1 row13a127n1 row13a128n1

theorem row13a126n3 : Block 13 126 3 :=
  @merge 13 126 1 2 row13a126n1 row13a127n2

theorem row13a124n5 : Block 13 124 5 :=
  @merge 13 124 2 3 row13a124n2 row13a126n3

theorem row13a129n1 : Block 13 129 1 :=
  certified 12 129 1 (by decide) (by decide) (by decide +kernel)

theorem row13a130n1 : Block 13 130 1 :=
  certified 12 130 1 (by decide) (by decide) (by decide +kernel)

theorem row13a129n2 : Block 13 129 2 :=
  @merge 13 129 1 1 row13a129n1 row13a130n1

theorem row13a131n1 : Block 13 131 1 :=
  certified 12 131 1 (by decide) (by decide) (by decide +kernel)

theorem row13a132n1 : Block 13 132 1 :=
  certified 12 132 1 (by decide) (by decide) (by decide +kernel)

theorem row13a133n1 : Block 13 133 1 :=
  certified 12 133 1 (by decide) (by decide) (by decide +kernel)

theorem row13a132n2 : Block 13 132 2 :=
  @merge 13 132 1 1 row13a132n1 row13a133n1

theorem row13a131n3 : Block 13 131 3 :=
  @merge 13 131 1 2 row13a131n1 row13a132n2

theorem row13a129n5 : Block 13 129 5 :=
  @merge 13 129 2 3 row13a129n2 row13a131n3

theorem row13a124n10 : Block 13 124 10 :=
  @merge 13 124 5 5 row13a124n5 row13a129n5

theorem row13a134n1 : Block 13 134 1 :=
  certified 12 134 1 (by decide) (by decide) (by decide +kernel)

theorem row13a135n1 : Block 13 135 1 :=
  certified 12 135 1 (by decide) (by decide) (by decide +kernel)

theorem row13a134n2 : Block 13 134 2 :=
  @merge 13 134 1 1 row13a134n1 row13a135n1

theorem row13a136n1 : Block 13 136 1 :=
  certified 12 136 1 (by decide) (by decide) (by decide +kernel)

theorem row13a137n1 : Block 13 137 1 :=
  certified 12 137 1 (by decide) (by decide) (by decide +kernel)

theorem row13a138n1 : Block 13 138 1 :=
  certified 12 138 1 (by decide) (by decide) (by decide +kernel)

theorem row13a137n2 : Block 13 137 2 :=
  @merge 13 137 1 1 row13a137n1 row13a138n1

theorem row13a136n3 : Block 13 136 3 :=
  @merge 13 136 1 2 row13a136n1 row13a137n2

theorem row13a134n5 : Block 13 134 5 :=
  @merge 13 134 2 3 row13a134n2 row13a136n3

theorem row13a139n1 : Block 13 139 1 :=
  certified 12 139 1 (by decide) (by decide) (by decide +kernel)

theorem row13a140n1 : Block 13 140 1 :=
  certified 12 140 1 (by decide) (by decide) (by decide +kernel)

theorem row13a139n2 : Block 13 139 2 :=
  @merge 13 139 1 1 row13a139n1 row13a140n1

theorem row13a141n1 : Block 13 141 1 :=
  certified 12 141 1 (by decide) (by decide) (by decide +kernel)

theorem row13a142n1 : Block 13 142 1 :=
  certified 12 142 1 (by decide) (by decide) (by decide +kernel)

theorem row13a143n1 : Block 13 143 1 :=
  certified 12 143 1 (by decide) (by decide) (by decide +kernel)

theorem row13a142n2 : Block 13 142 2 :=
  @merge 13 142 1 1 row13a142n1 row13a143n1

theorem row13a141n3 : Block 13 141 3 :=
  @merge 13 141 1 2 row13a141n1 row13a142n2

theorem row13a139n5 : Block 13 139 5 :=
  @merge 13 139 2 3 row13a139n2 row13a141n3

theorem row13a134n10 : Block 13 134 10 :=
  @merge 13 134 5 5 row13a134n5 row13a139n5

theorem row13a124n20 : Block 13 124 20 :=
  @merge 13 124 10 10 row13a124n10 row13a134n10

theorem row13a105n39 : Block 13 105 39 :=
  @merge 13 105 19 20 row13a105n19 row13a124n20

theorem row13a144n1 : Block 13 144 1 :=
  certified 12 144 1 (by decide) (by decide) (by decide +kernel)

theorem row13a145n1 : Block 13 145 1 :=
  certified 12 145 1 (by decide) (by decide) (by decide +kernel)

theorem row13a144n2 : Block 13 144 2 :=
  @merge 13 144 1 1 row13a144n1 row13a145n1

theorem row13a146n1 : Block 13 146 1 :=
  certified 12 146 1 (by decide) (by decide) (by decide +kernel)

theorem row13a147n1 : Block 13 147 1 :=
  certified 12 147 1 (by decide) (by decide) (by decide +kernel)

theorem row13a146n2 : Block 13 146 2 :=
  @merge 13 146 1 1 row13a146n1 row13a147n1

theorem row13a144n4 : Block 13 144 4 :=
  @merge 13 144 2 2 row13a144n2 row13a146n2

theorem row13a148n1 : Block 13 148 1 :=
  certified 12 148 1 (by decide) (by decide) (by decide +kernel)

theorem row13a149n1 : Block 13 149 1 :=
  certified 12 149 1 (by decide) (by decide) (by decide +kernel)

theorem row13a148n2 : Block 13 148 2 :=
  @merge 13 148 1 1 row13a148n1 row13a149n1

theorem row13a150n1 : Block 13 150 1 :=
  certified 12 150 1 (by decide) (by decide) (by decide +kernel)

theorem row13a151n1 : Block 13 151 1 :=
  certified 12 151 1 (by decide) (by decide) (by decide +kernel)

theorem row13a152n1 : Block 13 152 1 :=
  certified 12 152 1 (by decide) (by decide) (by decide +kernel)

theorem row13a151n2 : Block 13 151 2 :=
  @merge 13 151 1 1 row13a151n1 row13a152n1

theorem row13a150n3 : Block 13 150 3 :=
  @merge 13 150 1 2 row13a150n1 row13a151n2

theorem row13a148n5 : Block 13 148 5 :=
  @merge 13 148 2 3 row13a148n2 row13a150n3

theorem row13a144n9 : Block 13 144 9 :=
  @merge 13 144 4 5 row13a144n4 row13a148n5

theorem row13a153n1 : Block 13 153 1 :=
  certified 12 153 1 (by decide) (by decide) (by decide +kernel)

theorem row13a154n1 : Block 13 154 1 :=
  certified 12 154 1 (by decide) (by decide) (by decide +kernel)

theorem row13a153n2 : Block 13 153 2 :=
  @merge 13 153 1 1 row13a153n1 row13a154n1

theorem row13a155n1 : Block 13 155 1 :=
  certified 12 155 1 (by decide) (by decide) (by decide +kernel)

theorem row13a156n1 : Block 13 156 1 :=
  certified 12 156 1 (by decide) (by decide) (by decide +kernel)

theorem row13a157n1 : Block 13 157 1 :=
  certified 12 157 1 (by decide) (by decide) (by decide +kernel)

theorem row13a156n2 : Block 13 156 2 :=
  @merge 13 156 1 1 row13a156n1 row13a157n1

theorem row13a155n3 : Block 13 155 3 :=
  @merge 13 155 1 2 row13a155n1 row13a156n2

theorem row13a153n5 : Block 13 153 5 :=
  @merge 13 153 2 3 row13a153n2 row13a155n3

theorem row13a158n1 : Block 13 158 1 :=
  certified 12 158 1 (by decide) (by decide) (by decide +kernel)

theorem row13a159n1 : Block 13 159 1 :=
  certified 12 159 1 (by decide) (by decide) (by decide +kernel)

theorem row13a158n2 : Block 13 158 2 :=
  @merge 13 158 1 1 row13a158n1 row13a159n1

theorem row13a160n1 : Block 13 160 1 :=
  certified 12 160 1 (by decide) (by decide) (by decide +kernel)

theorem row13a161n1 : Block 13 161 1 :=
  certified 12 161 1 (by decide) (by decide) (by decide +kernel)

theorem row13a162n1 : Block 13 162 1 :=
  certified 12 162 1 (by decide) (by decide) (by decide +kernel)

theorem row13a161n2 : Block 13 161 2 :=
  @merge 13 161 1 1 row13a161n1 row13a162n1

theorem row13a160n3 : Block 13 160 3 :=
  @merge 13 160 1 2 row13a160n1 row13a161n2

theorem row13a158n5 : Block 13 158 5 :=
  @merge 13 158 2 3 row13a158n2 row13a160n3

theorem row13a153n10 : Block 13 153 10 :=
  @merge 13 153 5 5 row13a153n5 row13a158n5

theorem row13a144n19 : Block 13 144 19 :=
  @merge 13 144 9 10 row13a144n9 row13a153n10

theorem row13a163n1 : Block 13 163 1 :=
  certified 12 163 1 (by decide) (by decide) (by decide +kernel)

theorem row13a164n1 : Block 13 164 1 :=
  certified 12 164 1 (by decide) (by decide) (by decide +kernel)

theorem row13a163n2 : Block 13 163 2 :=
  @merge 13 163 1 1 row13a163n1 row13a164n1

theorem row13a165n1 : Block 13 165 1 :=
  certified 12 165 1 (by decide) (by decide) (by decide +kernel)

theorem row13a166n1 : Block 13 166 1 :=
  certified 12 166 1 (by decide) (by decide) (by decide +kernel)

theorem row13a167n1 : Block 13 167 1 :=
  certified 12 167 1 (by decide) (by decide) (by decide +kernel)

theorem row13a166n2 : Block 13 166 2 :=
  @merge 13 166 1 1 row13a166n1 row13a167n1

theorem row13a165n3 : Block 13 165 3 :=
  @merge 13 165 1 2 row13a165n1 row13a166n2

theorem row13a163n5 : Block 13 163 5 :=
  @merge 13 163 2 3 row13a163n2 row13a165n3

theorem row13a168n1 : Block 13 168 1 :=
  certified 12 168 1 (by decide) (by decide) (by decide +kernel)

theorem row13a169n1 : Block 13 169 1 :=
  certified 12 169 1 (by decide) (by decide) (by decide +kernel)

theorem row13a168n2 : Block 13 168 2 :=
  @merge 13 168 1 1 row13a168n1 row13a169n1

theorem row13a170n1 : Block 13 170 1 :=
  certified 12 170 1 (by decide) (by decide) (by decide +kernel)

theorem row13a171n1 : Block 13 171 1 :=
  certified 12 171 1 (by decide) (by decide) (by decide +kernel)

theorem row13a172n1 : Block 13 172 1 :=
  certified 12 172 1 (by decide) (by decide) (by decide +kernel)

theorem row13a171n2 : Block 13 171 2 :=
  @merge 13 171 1 1 row13a171n1 row13a172n1

theorem row13a170n3 : Block 13 170 3 :=
  @merge 13 170 1 2 row13a170n1 row13a171n2

theorem row13a168n5 : Block 13 168 5 :=
  @merge 13 168 2 3 row13a168n2 row13a170n3

theorem row13a163n10 : Block 13 163 10 :=
  @merge 13 163 5 5 row13a163n5 row13a168n5

theorem row13a173n1 : Block 13 173 1 :=
  certified 12 173 1 (by decide) (by decide) (by decide +kernel)

theorem row13a174n1 : Block 13 174 1 :=
  certified 12 174 1 (by decide) (by decide) (by decide +kernel)

theorem row13a173n2 : Block 13 173 2 :=
  @merge 13 173 1 1 row13a173n1 row13a174n1

theorem row13a175n1 : Block 13 175 1 :=
  certified 12 175 1 (by decide) (by decide) (by decide +kernel)

theorem row13a176n1 : Block 13 176 1 :=
  certified 12 176 1 (by decide) (by decide) (by decide +kernel)

theorem row13a177n1 : Block 13 177 1 :=
  certified 12 177 1 (by decide) (by decide) (by decide +kernel)

theorem row13a176n2 : Block 13 176 2 :=
  @merge 13 176 1 1 row13a176n1 row13a177n1

theorem row13a175n3 : Block 13 175 3 :=
  @merge 13 175 1 2 row13a175n1 row13a176n2

theorem row13a173n5 : Block 13 173 5 :=
  @merge 13 173 2 3 row13a173n2 row13a175n3

theorem row13a178n1 : Block 13 178 1 :=
  certified 12 178 1 (by decide) (by decide) (by decide +kernel)

theorem row13a179n1 : Block 13 179 1 :=
  certified 12 179 1 (by decide) (by decide) (by decide +kernel)

theorem row13a178n2 : Block 13 178 2 :=
  @merge 13 178 1 1 row13a178n1 row13a179n1

theorem row13a180n1 : Block 13 180 1 :=
  certified 12 180 1 (by decide) (by decide) (by decide +kernel)

theorem row13a181n1 : Block 13 181 1 :=
  certified 12 181 1 (by decide) (by decide) (by decide +kernel)

theorem row13a182n1 : Block 13 182 1 :=
  certified 12 182 1 (by decide) (by decide) (by decide +kernel)

theorem row13a181n2 : Block 13 181 2 :=
  @merge 13 181 1 1 row13a181n1 row13a182n1

theorem row13a180n3 : Block 13 180 3 :=
  @merge 13 180 1 2 row13a180n1 row13a181n2

theorem row13a178n5 : Block 13 178 5 :=
  @merge 13 178 2 3 row13a178n2 row13a180n3

theorem row13a173n10 : Block 13 173 10 :=
  @merge 13 173 5 5 row13a173n5 row13a178n5

theorem row13a163n20 : Block 13 163 20 :=
  @merge 13 163 10 10 row13a163n10 row13a173n10

theorem row13a144n39 : Block 13 144 39 :=
  @merge 13 144 19 20 row13a144n19 row13a163n20

theorem row13a105n78 : Block 13 105 78 :=
  @merge 13 105 39 39 row13a105n39 row13a144n39

theorem row13a28n155 : Block 13 28 155 :=
  @merge 13 28 77 78 row13a28n77 row13a105n78

end PathPeriods.BatchThirteen
