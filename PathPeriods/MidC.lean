module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.BatchMid
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem row11a24n1 : Block 11 24 1 :=
  certified 10 24 1 (by decide) (by decide) (by decide +kernel)

theorem row11a25n1 : Block 11 25 1 :=
  certified 10 25 1 (by decide) (by decide) (by decide +kernel)

theorem row11a24n2 : Block 11 24 2 :=
  @merge 11 24 1 1 row11a24n1 row11a25n1

theorem row11a26n1 : Block 11 26 1 :=
  certified 10 26 1 (by decide) (by decide) (by decide +kernel)

theorem row11a27n1 : Block 11 27 1 :=
  certified 10 27 1 (by decide) (by decide) (by decide +kernel)

theorem row11a26n2 : Block 11 26 2 :=
  @merge 11 26 1 1 row11a26n1 row11a27n1

theorem row11a24n4 : Block 11 24 4 :=
  @merge 11 24 2 2 row11a24n2 row11a26n2

theorem row11a28n1 : Block 11 28 1 :=
  certified 10 28 1 (by decide) (by decide) (by decide +kernel)

theorem row11a29n1 : Block 11 29 1 :=
  certified 10 29 1 (by decide) (by decide) (by decide +kernel)

theorem row11a28n2 : Block 11 28 2 :=
  @merge 11 28 1 1 row11a28n1 row11a29n1

theorem row11a30n1 : Block 11 30 1 :=
  certified 10 30 1 (by decide) (by decide) (by decide +kernel)

theorem row11a31n1 : Block 11 31 1 :=
  certified 10 31 1 (by decide) (by decide) (by decide +kernel)

theorem row11a30n2 : Block 11 30 2 :=
  @merge 11 30 1 1 row11a30n1 row11a31n1

theorem row11a28n4 : Block 11 28 4 :=
  @merge 11 28 2 2 row11a28n2 row11a30n2

theorem row11a24n8 : Block 11 24 8 :=
  @merge 11 24 4 4 row11a24n4 row11a28n4

theorem row11a32n1 : Block 11 32 1 :=
  certified 10 32 1 (by decide) (by decide) (by decide +kernel)

theorem row11a33n1 : Block 11 33 1 :=
  certified 10 33 1 (by decide) (by decide) (by decide +kernel)

theorem row11a32n2 : Block 11 32 2 :=
  @merge 11 32 1 1 row11a32n1 row11a33n1

theorem row11a34n1 : Block 11 34 1 :=
  certified 10 34 1 (by decide) (by decide) (by decide +kernel)

theorem row11a35n1 : Block 11 35 1 :=
  certified 10 35 1 (by decide) (by decide) (by decide +kernel)

theorem row11a34n2 : Block 11 34 2 :=
  @merge 11 34 1 1 row11a34n1 row11a35n1

theorem row11a32n4 : Block 11 32 4 :=
  @merge 11 32 2 2 row11a32n2 row11a34n2

theorem row11a36n1 : Block 11 36 1 :=
  certified 10 36 1 (by decide) (by decide) (by decide +kernel)

theorem row11a37n1 : Block 11 37 1 :=
  certified 10 37 1 (by decide) (by decide) (by decide +kernel)

theorem row11a36n2 : Block 11 36 2 :=
  @merge 11 36 1 1 row11a36n1 row11a37n1

theorem row11a38n1 : Block 11 38 1 :=
  certified 10 38 1 (by decide) (by decide) (by decide +kernel)

theorem row11a39n1 : Block 11 39 1 :=
  certified 10 39 1 (by decide) (by decide) (by decide +kernel)

theorem row11a38n2 : Block 11 38 2 :=
  @merge 11 38 1 1 row11a38n1 row11a39n1

theorem row11a36n4 : Block 11 36 4 :=
  @merge 11 36 2 2 row11a36n2 row11a38n2

theorem row11a32n8 : Block 11 32 8 :=
  @merge 11 32 4 4 row11a32n4 row11a36n4

theorem row11a24n16 : Block 11 24 16 :=
  @merge 11 24 8 8 row11a24n8 row11a32n8

theorem row11a40n1 : Block 11 40 1 :=
  certified 10 40 1 (by decide) (by decide) (by decide +kernel)

theorem row11a41n1 : Block 11 41 1 :=
  certified 10 41 1 (by decide) (by decide) (by decide +kernel)

theorem row11a40n2 : Block 11 40 2 :=
  @merge 11 40 1 1 row11a40n1 row11a41n1

theorem row11a42n1 : Block 11 42 1 :=
  certified 10 42 1 (by decide) (by decide) (by decide +kernel)

theorem row11a43n1 : Block 11 43 1 :=
  certified 10 43 1 (by decide) (by decide) (by decide +kernel)

theorem row11a42n2 : Block 11 42 2 :=
  @merge 11 42 1 1 row11a42n1 row11a43n1

theorem row11a40n4 : Block 11 40 4 :=
  @merge 11 40 2 2 row11a40n2 row11a42n2

theorem row11a44n1 : Block 11 44 1 :=
  certified 10 44 1 (by decide) (by decide) (by decide +kernel)

theorem row11a45n1 : Block 11 45 1 :=
  certified 10 45 1 (by decide) (by decide) (by decide +kernel)

theorem row11a44n2 : Block 11 44 2 :=
  @merge 11 44 1 1 row11a44n1 row11a45n1

theorem row11a46n1 : Block 11 46 1 :=
  certified 10 46 1 (by decide) (by decide) (by decide +kernel)

theorem row11a47n1 : Block 11 47 1 :=
  certified 10 47 1 (by decide) (by decide) (by decide +kernel)

theorem row11a46n2 : Block 11 46 2 :=
  @merge 11 46 1 1 row11a46n1 row11a47n1

theorem row11a44n4 : Block 11 44 4 :=
  @merge 11 44 2 2 row11a44n2 row11a46n2

theorem row11a40n8 : Block 11 40 8 :=
  @merge 11 40 4 4 row11a40n4 row11a44n4

theorem row11a48n1 : Block 11 48 1 :=
  certified 10 48 1 (by decide) (by decide) (by decide +kernel)

theorem row11a49n1 : Block 11 49 1 :=
  certified 10 49 1 (by decide) (by decide) (by decide +kernel)

theorem row11a48n2 : Block 11 48 2 :=
  @merge 11 48 1 1 row11a48n1 row11a49n1

theorem row11a50n1 : Block 11 50 1 :=
  certified 10 50 1 (by decide) (by decide) (by decide +kernel)

theorem row11a51n1 : Block 11 51 1 :=
  certified 10 51 1 (by decide) (by decide) (by decide +kernel)

theorem row11a50n2 : Block 11 50 2 :=
  @merge 11 50 1 1 row11a50n1 row11a51n1

theorem row11a48n4 : Block 11 48 4 :=
  @merge 11 48 2 2 row11a48n2 row11a50n2

theorem row11a52n1 : Block 11 52 1 :=
  certified 10 52 1 (by decide) (by decide) (by decide +kernel)

theorem row11a53n1 : Block 11 53 1 :=
  certified 10 53 1 (by decide) (by decide) (by decide +kernel)

theorem row11a52n2 : Block 11 52 2 :=
  @merge 11 52 1 1 row11a52n1 row11a53n1

theorem row11a54n1 : Block 11 54 1 :=
  certified 10 54 1 (by decide) (by decide) (by decide +kernel)

theorem row11a55n1 : Block 11 55 1 :=
  certified 10 55 1 (by decide) (by decide) (by decide +kernel)

theorem row11a54n2 : Block 11 54 2 :=
  @merge 11 54 1 1 row11a54n1 row11a55n1

theorem row11a52n4 : Block 11 52 4 :=
  @merge 11 52 2 2 row11a52n2 row11a54n2

theorem row11a48n8 : Block 11 48 8 :=
  @merge 11 48 4 4 row11a48n4 row11a52n4

theorem row11a40n16 : Block 11 40 16 :=
  @merge 11 40 8 8 row11a40n8 row11a48n8

theorem row11a24n32 : Block 11 24 32 :=
  @merge 11 24 16 16 row11a24n16 row11a40n16

theorem row11a56n1 : Block 11 56 1 :=
  certified 10 56 1 (by decide) (by decide) (by decide +kernel)

theorem row11a57n1 : Block 11 57 1 :=
  certified 10 57 1 (by decide) (by decide) (by decide +kernel)

theorem row11a56n2 : Block 11 56 2 :=
  @merge 11 56 1 1 row11a56n1 row11a57n1

theorem row11a58n1 : Block 11 58 1 :=
  certified 10 58 1 (by decide) (by decide) (by decide +kernel)

theorem row11a59n1 : Block 11 59 1 :=
  certified 10 59 1 (by decide) (by decide) (by decide +kernel)

theorem row11a58n2 : Block 11 58 2 :=
  @merge 11 58 1 1 row11a58n1 row11a59n1

theorem row11a56n4 : Block 11 56 4 :=
  @merge 11 56 2 2 row11a56n2 row11a58n2

theorem row11a60n1 : Block 11 60 1 :=
  certified 10 60 1 (by decide) (by decide) (by decide +kernel)

theorem row11a61n1 : Block 11 61 1 :=
  certified 10 61 1 (by decide) (by decide) (by decide +kernel)

theorem row11a60n2 : Block 11 60 2 :=
  @merge 11 60 1 1 row11a60n1 row11a61n1

theorem row11a62n1 : Block 11 62 1 :=
  certified 10 62 1 (by decide) (by decide) (by decide +kernel)

theorem row11a63n1 : Block 11 63 1 :=
  certified 10 63 1 (by decide) (by decide) (by decide +kernel)

theorem row11a62n2 : Block 11 62 2 :=
  @merge 11 62 1 1 row11a62n1 row11a63n1

theorem row11a60n4 : Block 11 60 4 :=
  @merge 11 60 2 2 row11a60n2 row11a62n2

theorem row11a56n8 : Block 11 56 8 :=
  @merge 11 56 4 4 row11a56n4 row11a60n4

theorem row11a64n1 : Block 11 64 1 :=
  certified 10 64 1 (by decide) (by decide) (by decide +kernel)

theorem row11a65n1 : Block 11 65 1 :=
  certified 10 65 1 (by decide) (by decide) (by decide +kernel)

theorem row11a64n2 : Block 11 64 2 :=
  @merge 11 64 1 1 row11a64n1 row11a65n1

theorem row11a66n1 : Block 11 66 1 :=
  certified 10 66 1 (by decide) (by decide) (by decide +kernel)

theorem row11a67n1 : Block 11 67 1 :=
  certified 10 67 1 (by decide) (by decide) (by decide +kernel)

theorem row11a66n2 : Block 11 66 2 :=
  @merge 11 66 1 1 row11a66n1 row11a67n1

theorem row11a64n4 : Block 11 64 4 :=
  @merge 11 64 2 2 row11a64n2 row11a66n2

theorem row11a68n1 : Block 11 68 1 :=
  certified 10 68 1 (by decide) (by decide) (by decide +kernel)

theorem row11a69n1 : Block 11 69 1 :=
  certified 10 69 1 (by decide) (by decide) (by decide +kernel)

theorem row11a68n2 : Block 11 68 2 :=
  @merge 11 68 1 1 row11a68n1 row11a69n1

theorem row11a70n1 : Block 11 70 1 :=
  certified 10 70 1 (by decide) (by decide) (by decide +kernel)

theorem row11a71n1 : Block 11 71 1 :=
  certified 10 71 1 (by decide) (by decide) (by decide +kernel)

theorem row11a70n2 : Block 11 70 2 :=
  @merge 11 70 1 1 row11a70n1 row11a71n1

theorem row11a68n4 : Block 11 68 4 :=
  @merge 11 68 2 2 row11a68n2 row11a70n2

theorem row11a64n8 : Block 11 64 8 :=
  @merge 11 64 4 4 row11a64n4 row11a68n4

theorem row11a56n16 : Block 11 56 16 :=
  @merge 11 56 8 8 row11a56n8 row11a64n8

theorem row11a72n1 : Block 11 72 1 :=
  certified 10 72 1 (by decide) (by decide) (by decide +kernel)

theorem row11a73n1 : Block 11 73 1 :=
  certified 10 73 1 (by decide) (by decide) (by decide +kernel)

theorem row11a72n2 : Block 11 72 2 :=
  @merge 11 72 1 1 row11a72n1 row11a73n1

theorem row11a74n1 : Block 11 74 1 :=
  certified 10 74 1 (by decide) (by decide) (by decide +kernel)

theorem row11a75n1 : Block 11 75 1 :=
  certified 10 75 1 (by decide) (by decide) (by decide +kernel)

theorem row11a74n2 : Block 11 74 2 :=
  @merge 11 74 1 1 row11a74n1 row11a75n1

theorem row11a72n4 : Block 11 72 4 :=
  @merge 11 72 2 2 row11a72n2 row11a74n2

theorem row11a76n1 : Block 11 76 1 :=
  certified 10 76 1 (by decide) (by decide) (by decide +kernel)

theorem row11a77n1 : Block 11 77 1 :=
  certified 10 77 1 (by decide) (by decide) (by decide +kernel)

theorem row11a76n2 : Block 11 76 2 :=
  @merge 11 76 1 1 row11a76n1 row11a77n1

theorem row11a78n1 : Block 11 78 1 :=
  certified 10 78 1 (by decide) (by decide) (by decide +kernel)

theorem row11a79n1 : Block 11 79 1 :=
  certified 10 79 1 (by decide) (by decide) (by decide +kernel)

theorem row11a78n2 : Block 11 78 2 :=
  @merge 11 78 1 1 row11a78n1 row11a79n1

theorem row11a76n4 : Block 11 76 4 :=
  @merge 11 76 2 2 row11a76n2 row11a78n2

theorem row11a72n8 : Block 11 72 8 :=
  @merge 11 72 4 4 row11a72n4 row11a76n4

theorem row11a80n1 : Block 11 80 1 :=
  certified 10 80 1 (by decide) (by decide) (by decide +kernel)

theorem row11a81n1 : Block 11 81 1 :=
  certified 10 81 1 (by decide) (by decide) (by decide +kernel)

theorem row11a80n2 : Block 11 80 2 :=
  @merge 11 80 1 1 row11a80n1 row11a81n1

theorem row11a82n1 : Block 11 82 1 :=
  certified 10 82 1 (by decide) (by decide) (by decide +kernel)

theorem row11a83n1 : Block 11 83 1 :=
  certified 10 83 1 (by decide) (by decide) (by decide +kernel)

theorem row11a82n2 : Block 11 82 2 :=
  @merge 11 82 1 1 row11a82n1 row11a83n1

theorem row11a80n4 : Block 11 80 4 :=
  @merge 11 80 2 2 row11a80n2 row11a82n2

theorem row11a84n1 : Block 11 84 1 :=
  certified 10 84 1 (by decide) (by decide) (by decide +kernel)

theorem row11a85n1 : Block 11 85 1 :=
  certified 10 85 1 (by decide) (by decide) (by decide +kernel)

theorem row11a84n2 : Block 11 84 2 :=
  @merge 11 84 1 1 row11a84n1 row11a85n1

theorem row11a86n1 : Block 11 86 1 :=
  certified 10 86 1 (by decide) (by decide) (by decide +kernel)

theorem row11a87n1 : Block 11 87 1 :=
  certified 10 87 1 (by decide) (by decide) (by decide +kernel)

theorem row11a88n1 : Block 11 88 1 :=
  certified 10 88 1 (by decide) (by decide) (by decide +kernel)

theorem row11a87n2 : Block 11 87 2 :=
  @merge 11 87 1 1 row11a87n1 row11a88n1

theorem row11a86n3 : Block 11 86 3 :=
  @merge 11 86 1 2 row11a86n1 row11a87n2

theorem row11a84n5 : Block 11 84 5 :=
  @merge 11 84 2 3 row11a84n2 row11a86n3

theorem row11a80n9 : Block 11 80 9 :=
  @merge 11 80 4 5 row11a80n4 row11a84n5

theorem row11a72n17 : Block 11 72 17 :=
  @merge 11 72 8 9 row11a72n8 row11a80n9

theorem row11a56n33 : Block 11 56 33 :=
  @merge 11 56 16 17 row11a56n16 row11a72n17

theorem row11a24n65 : Block 11 24 65 :=
  @merge 11 24 32 33 row11a24n32 row11a56n33

theorem row11a89n1 : Block 11 89 1 :=
  certified 10 89 1 (by decide) (by decide) (by decide +kernel)

theorem row11a90n1 : Block 11 90 1 :=
  certified 10 90 1 (by decide) (by decide) (by decide +kernel)

theorem row11a89n2 : Block 11 89 2 :=
  @merge 11 89 1 1 row11a89n1 row11a90n1

theorem row11a91n1 : Block 11 91 1 :=
  certified 10 91 1 (by decide) (by decide) (by decide +kernel)

theorem row11a92n1 : Block 11 92 1 :=
  certified 10 92 1 (by decide) (by decide) (by decide +kernel)

theorem row11a91n2 : Block 11 91 2 :=
  @merge 11 91 1 1 row11a91n1 row11a92n1

theorem row11a89n4 : Block 11 89 4 :=
  @merge 11 89 2 2 row11a89n2 row11a91n2

theorem row11a93n1 : Block 11 93 1 :=
  certified 10 93 1 (by decide) (by decide) (by decide +kernel)

theorem row11a94n1 : Block 11 94 1 :=
  certified 10 94 1 (by decide) (by decide) (by decide +kernel)

theorem row11a93n2 : Block 11 93 2 :=
  @merge 11 93 1 1 row11a93n1 row11a94n1

theorem row11a95n1 : Block 11 95 1 :=
  certified 10 95 1 (by decide) (by decide) (by decide +kernel)

theorem row11a96n1 : Block 11 96 1 :=
  certified 10 96 1 (by decide) (by decide) (by decide +kernel)

theorem row11a95n2 : Block 11 95 2 :=
  @merge 11 95 1 1 row11a95n1 row11a96n1

theorem row11a93n4 : Block 11 93 4 :=
  @merge 11 93 2 2 row11a93n2 row11a95n2

theorem row11a89n8 : Block 11 89 8 :=
  @merge 11 89 4 4 row11a89n4 row11a93n4

theorem row11a97n1 : Block 11 97 1 :=
  certified 10 97 1 (by decide) (by decide) (by decide +kernel)

theorem row11a98n1 : Block 11 98 1 :=
  certified 10 98 1 (by decide) (by decide) (by decide +kernel)

theorem row11a97n2 : Block 11 97 2 :=
  @merge 11 97 1 1 row11a97n1 row11a98n1

theorem row11a99n1 : Block 11 99 1 :=
  certified 10 99 1 (by decide) (by decide) (by decide +kernel)

theorem row11a100n1 : Block 11 100 1 :=
  certified 10 100 1 (by decide) (by decide) (by decide +kernel)

theorem row11a99n2 : Block 11 99 2 :=
  @merge 11 99 1 1 row11a99n1 row11a100n1

theorem row11a97n4 : Block 11 97 4 :=
  @merge 11 97 2 2 row11a97n2 row11a99n2

theorem row11a101n1 : Block 11 101 1 :=
  certified 10 101 1 (by decide) (by decide) (by decide +kernel)

theorem row11a102n1 : Block 11 102 1 :=
  certified 10 102 1 (by decide) (by decide) (by decide +kernel)

theorem row11a101n2 : Block 11 101 2 :=
  @merge 11 101 1 1 row11a101n1 row11a102n1

theorem row11a103n1 : Block 11 103 1 :=
  certified 10 103 1 (by decide) (by decide) (by decide +kernel)

theorem row11a104n1 : Block 11 104 1 :=
  certified 10 104 1 (by decide) (by decide) (by decide +kernel)

theorem row11a103n2 : Block 11 103 2 :=
  @merge 11 103 1 1 row11a103n1 row11a104n1

theorem row11a101n4 : Block 11 101 4 :=
  @merge 11 101 2 2 row11a101n2 row11a103n2

theorem row11a97n8 : Block 11 97 8 :=
  @merge 11 97 4 4 row11a97n4 row11a101n4

theorem row11a89n16 : Block 11 89 16 :=
  @merge 11 89 8 8 row11a89n8 row11a97n8

theorem row11a105n1 : Block 11 105 1 :=
  certified 10 105 1 (by decide) (by decide) (by decide +kernel)

theorem row11a106n1 : Block 11 106 1 :=
  certified 10 106 1 (by decide) (by decide) (by decide +kernel)

theorem row11a105n2 : Block 11 105 2 :=
  @merge 11 105 1 1 row11a105n1 row11a106n1

theorem row11a107n1 : Block 11 107 1 :=
  certified 10 107 1 (by decide) (by decide) (by decide +kernel)

theorem row11a108n1 : Block 11 108 1 :=
  certified 10 108 1 (by decide) (by decide) (by decide +kernel)

theorem row11a107n2 : Block 11 107 2 :=
  @merge 11 107 1 1 row11a107n1 row11a108n1

theorem row11a105n4 : Block 11 105 4 :=
  @merge 11 105 2 2 row11a105n2 row11a107n2

theorem row11a109n1 : Block 11 109 1 :=
  certified 10 109 1 (by decide) (by decide) (by decide +kernel)

theorem row11a110n1 : Block 11 110 1 :=
  certified 10 110 1 (by decide) (by decide) (by decide +kernel)

theorem row11a109n2 : Block 11 109 2 :=
  @merge 11 109 1 1 row11a109n1 row11a110n1

theorem row11a111n1 : Block 11 111 1 :=
  certified 10 111 1 (by decide) (by decide) (by decide +kernel)

theorem row11a112n1 : Block 11 112 1 :=
  certified 10 112 1 (by decide) (by decide) (by decide +kernel)

theorem row11a111n2 : Block 11 111 2 :=
  @merge 11 111 1 1 row11a111n1 row11a112n1

theorem row11a109n4 : Block 11 109 4 :=
  @merge 11 109 2 2 row11a109n2 row11a111n2

theorem row11a105n8 : Block 11 105 8 :=
  @merge 11 105 4 4 row11a105n4 row11a109n4

theorem row11a113n1 : Block 11 113 1 :=
  certified 10 113 1 (by decide) (by decide) (by decide +kernel)

theorem row11a114n1 : Block 11 114 1 :=
  certified 10 114 1 (by decide) (by decide) (by decide +kernel)

theorem row11a113n2 : Block 11 113 2 :=
  @merge 11 113 1 1 row11a113n1 row11a114n1

theorem row11a115n1 : Block 11 115 1 :=
  certified 10 115 1 (by decide) (by decide) (by decide +kernel)

theorem row11a116n1 : Block 11 116 1 :=
  certified 10 116 1 (by decide) (by decide) (by decide +kernel)

theorem row11a115n2 : Block 11 115 2 :=
  @merge 11 115 1 1 row11a115n1 row11a116n1

theorem row11a113n4 : Block 11 113 4 :=
  @merge 11 113 2 2 row11a113n2 row11a115n2

theorem row11a117n1 : Block 11 117 1 :=
  certified 10 117 1 (by decide) (by decide) (by decide +kernel)

theorem row11a118n1 : Block 11 118 1 :=
  certified 10 118 1 (by decide) (by decide) (by decide +kernel)

theorem row11a117n2 : Block 11 117 2 :=
  @merge 11 117 1 1 row11a117n1 row11a118n1

theorem row11a119n1 : Block 11 119 1 :=
  certified 10 119 1 (by decide) (by decide) (by decide +kernel)

theorem row11a120n1 : Block 11 120 1 :=
  certified 10 120 1 (by decide) (by decide) (by decide +kernel)

theorem row11a121n1 : Block 11 121 1 :=
  certified 10 121 1 (by decide) (by decide) (by decide +kernel)

theorem row11a120n2 : Block 11 120 2 :=
  @merge 11 120 1 1 row11a120n1 row11a121n1

theorem row11a119n3 : Block 11 119 3 :=
  @merge 11 119 1 2 row11a119n1 row11a120n2

theorem row11a117n5 : Block 11 117 5 :=
  @merge 11 117 2 3 row11a117n2 row11a119n3

theorem row11a113n9 : Block 11 113 9 :=
  @merge 11 113 4 5 row11a113n4 row11a117n5

theorem row11a105n17 : Block 11 105 17 :=
  @merge 11 105 8 9 row11a105n8 row11a113n9

theorem row11a89n33 : Block 11 89 33 :=
  @merge 11 89 16 17 row11a89n16 row11a105n17

theorem row11a122n1 : Block 11 122 1 :=
  certified 10 122 1 (by decide) (by decide) (by decide +kernel)

theorem row11a123n1 : Block 11 123 1 :=
  certified 10 123 1 (by decide) (by decide) (by decide +kernel)

theorem row11a122n2 : Block 11 122 2 :=
  @merge 11 122 1 1 row11a122n1 row11a123n1

theorem row11a124n1 : Block 11 124 1 :=
  certified 10 124 1 (by decide) (by decide) (by decide +kernel)

theorem row11a125n1 : Block 11 125 1 :=
  certified 10 125 1 (by decide) (by decide) (by decide +kernel)

theorem row11a124n2 : Block 11 124 2 :=
  @merge 11 124 1 1 row11a124n1 row11a125n1

theorem row11a122n4 : Block 11 122 4 :=
  @merge 11 122 2 2 row11a122n2 row11a124n2

theorem row11a126n1 : Block 11 126 1 :=
  certified 10 126 1 (by decide) (by decide) (by decide +kernel)

theorem row11a127n1 : Block 11 127 1 :=
  certified 10 127 1 (by decide) (by decide) (by decide +kernel)

theorem row11a126n2 : Block 11 126 2 :=
  @merge 11 126 1 1 row11a126n1 row11a127n1

theorem row11a128n1 : Block 11 128 1 :=
  certified 10 128 1 (by decide) (by decide) (by decide +kernel)

theorem row11a129n1 : Block 11 129 1 :=
  certified 10 129 1 (by decide) (by decide) (by decide +kernel)

theorem row11a128n2 : Block 11 128 2 :=
  @merge 11 128 1 1 row11a128n1 row11a129n1

theorem row11a126n4 : Block 11 126 4 :=
  @merge 11 126 2 2 row11a126n2 row11a128n2

theorem row11a122n8 : Block 11 122 8 :=
  @merge 11 122 4 4 row11a122n4 row11a126n4

theorem row11a130n1 : Block 11 130 1 :=
  certified 10 130 1 (by decide) (by decide) (by decide +kernel)

theorem row11a131n1 : Block 11 131 1 :=
  certified 10 131 1 (by decide) (by decide) (by decide +kernel)

theorem row11a130n2 : Block 11 130 2 :=
  @merge 11 130 1 1 row11a130n1 row11a131n1

theorem row11a132n1 : Block 11 132 1 :=
  certified 10 132 1 (by decide) (by decide) (by decide +kernel)

theorem row11a133n1 : Block 11 133 1 :=
  certified 10 133 1 (by decide) (by decide) (by decide +kernel)

theorem row11a132n2 : Block 11 132 2 :=
  @merge 11 132 1 1 row11a132n1 row11a133n1

theorem row11a130n4 : Block 11 130 4 :=
  @merge 11 130 2 2 row11a130n2 row11a132n2

theorem row11a134n1 : Block 11 134 1 :=
  certified 10 134 1 (by decide) (by decide) (by decide +kernel)

theorem row11a135n1 : Block 11 135 1 :=
  certified 10 135 1 (by decide) (by decide) (by decide +kernel)

theorem row11a134n2 : Block 11 134 2 :=
  @merge 11 134 1 1 row11a134n1 row11a135n1

theorem row11a136n1 : Block 11 136 1 :=
  certified 10 136 1 (by decide) (by decide) (by decide +kernel)

theorem row11a137n1 : Block 11 137 1 :=
  certified 10 137 1 (by decide) (by decide) (by decide +kernel)

theorem row11a136n2 : Block 11 136 2 :=
  @merge 11 136 1 1 row11a136n1 row11a137n1

theorem row11a134n4 : Block 11 134 4 :=
  @merge 11 134 2 2 row11a134n2 row11a136n2

theorem row11a130n8 : Block 11 130 8 :=
  @merge 11 130 4 4 row11a130n4 row11a134n4

theorem row11a122n16 : Block 11 122 16 :=
  @merge 11 122 8 8 row11a122n8 row11a130n8

theorem row11a138n1 : Block 11 138 1 :=
  certified 10 138 1 (by decide) (by decide) (by decide +kernel)

theorem row11a139n1 : Block 11 139 1 :=
  certified 10 139 1 (by decide) (by decide) (by decide +kernel)

theorem row11a138n2 : Block 11 138 2 :=
  @merge 11 138 1 1 row11a138n1 row11a139n1

theorem row11a140n1 : Block 11 140 1 :=
  certified 10 140 1 (by decide) (by decide) (by decide +kernel)

theorem row11a141n1 : Block 11 141 1 :=
  certified 10 141 1 (by decide) (by decide) (by decide +kernel)

theorem row11a140n2 : Block 11 140 2 :=
  @merge 11 140 1 1 row11a140n1 row11a141n1

theorem row11a138n4 : Block 11 138 4 :=
  @merge 11 138 2 2 row11a138n2 row11a140n2

theorem row11a142n1 : Block 11 142 1 :=
  certified 10 142 1 (by decide) (by decide) (by decide +kernel)

theorem row11a143n1 : Block 11 143 1 :=
  certified 10 143 1 (by decide) (by decide) (by decide +kernel)

theorem row11a142n2 : Block 11 142 2 :=
  @merge 11 142 1 1 row11a142n1 row11a143n1

theorem row11a144n1 : Block 11 144 1 :=
  certified 10 144 1 (by decide) (by decide) (by decide +kernel)

theorem row11a145n1 : Block 11 145 1 :=
  certified 10 145 1 (by decide) (by decide) (by decide +kernel)

theorem row11a144n2 : Block 11 144 2 :=
  @merge 11 144 1 1 row11a144n1 row11a145n1

theorem row11a142n4 : Block 11 142 4 :=
  @merge 11 142 2 2 row11a142n2 row11a144n2

theorem row11a138n8 : Block 11 138 8 :=
  @merge 11 138 4 4 row11a138n4 row11a142n4

theorem row11a146n1 : Block 11 146 1 :=
  certified 10 146 1 (by decide) (by decide) (by decide +kernel)

theorem row11a147n1 : Block 11 147 1 :=
  certified 10 147 1 (by decide) (by decide) (by decide +kernel)

theorem row11a146n2 : Block 11 146 2 :=
  @merge 11 146 1 1 row11a146n1 row11a147n1

theorem row11a148n1 : Block 11 148 1 :=
  certified 10 148 1 (by decide) (by decide) (by decide +kernel)

theorem row11a149n1 : Block 11 149 1 :=
  certified 10 149 1 (by decide) (by decide) (by decide +kernel)

theorem row11a148n2 : Block 11 148 2 :=
  @merge 11 148 1 1 row11a148n1 row11a149n1

theorem row11a146n4 : Block 11 146 4 :=
  @merge 11 146 2 2 row11a146n2 row11a148n2

theorem row11a150n1 : Block 11 150 1 :=
  certified 10 150 1 (by decide) (by decide) (by decide +kernel)

theorem row11a151n1 : Block 11 151 1 :=
  certified 10 151 1 (by decide) (by decide) (by decide +kernel)

theorem row11a150n2 : Block 11 150 2 :=
  @merge 11 150 1 1 row11a150n1 row11a151n1

theorem row11a152n1 : Block 11 152 1 :=
  certified 10 152 1 (by decide) (by decide) (by decide +kernel)

theorem row11a153n1 : Block 11 153 1 :=
  certified 10 153 1 (by decide) (by decide) (by decide +kernel)

theorem row11a154n1 : Block 11 154 1 :=
  certified 10 154 1 (by decide) (by decide) (by decide +kernel)

theorem row11a153n2 : Block 11 153 2 :=
  @merge 11 153 1 1 row11a153n1 row11a154n1

theorem row11a152n3 : Block 11 152 3 :=
  @merge 11 152 1 2 row11a152n1 row11a153n2

theorem row11a150n5 : Block 11 150 5 :=
  @merge 11 150 2 3 row11a150n2 row11a152n3

theorem row11a146n9 : Block 11 146 9 :=
  @merge 11 146 4 5 row11a146n4 row11a150n5

theorem row11a138n17 : Block 11 138 17 :=
  @merge 11 138 8 9 row11a138n8 row11a146n9

theorem row11a122n33 : Block 11 122 33 :=
  @merge 11 122 16 17 row11a122n16 row11a138n17

theorem row11a89n66 : Block 11 89 66 :=
  @merge 11 89 33 33 row11a89n33 row11a122n33

theorem row11a24n131 : Block 11 24 131 :=
  @merge 11 24 65 66 row11a24n65 row11a89n66

end PathPeriods.BatchMid
