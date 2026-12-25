module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.BatchMid
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem row9a20n1 : Block 9 20 1 :=
  certified 8 20 1 (by decide) (by decide) (by decide +kernel)

theorem row9a21n1 : Block 9 21 1 :=
  certified 8 21 1 (by decide) (by decide) (by decide +kernel)

theorem row9a22n1 : Block 9 22 1 :=
  certified 8 22 1 (by decide) (by decide) (by decide +kernel)

theorem row9a21n2 : Block 9 21 2 :=
  @merge 9 21 1 1 row9a21n1 row9a22n1

theorem row9a20n3 : Block 9 20 3 :=
  @merge 9 20 1 2 row9a20n1 row9a21n2

theorem row9a23n1 : Block 9 23 1 :=
  certified 8 23 1 (by decide) (by decide) (by decide +kernel)

theorem row9a24n1 : Block 9 24 1 :=
  certified 8 24 1 (by decide) (by decide) (by decide +kernel)

theorem row9a25n1 : Block 9 25 1 :=
  certified 8 25 1 (by decide) (by decide) (by decide +kernel)

theorem row9a24n2 : Block 9 24 2 :=
  @merge 9 24 1 1 row9a24n1 row9a25n1

theorem row9a23n3 : Block 9 23 3 :=
  @merge 9 23 1 2 row9a23n1 row9a24n2

theorem row9a20n6 : Block 9 20 6 :=
  @merge 9 20 3 3 row9a20n3 row9a23n3

theorem row9a26n1 : Block 9 26 1 :=
  certified 8 26 1 (by decide) (by decide) (by decide +kernel)

theorem row9a27n1 : Block 9 27 1 :=
  certified 8 27 1 (by decide) (by decide) (by decide +kernel)

theorem row9a28n1 : Block 9 28 1 :=
  certified 8 28 1 (by decide) (by decide) (by decide +kernel)

theorem row9a27n2 : Block 9 27 2 :=
  @merge 9 27 1 1 row9a27n1 row9a28n1

theorem row9a26n3 : Block 9 26 3 :=
  @merge 9 26 1 2 row9a26n1 row9a27n2

theorem row9a29n1 : Block 9 29 1 :=
  certified 8 29 1 (by decide) (by decide) (by decide +kernel)

theorem row9a30n1 : Block 9 30 1 :=
  certified 8 30 1 (by decide) (by decide) (by decide +kernel)

theorem row9a29n2 : Block 9 29 2 :=
  @merge 9 29 1 1 row9a29n1 row9a30n1

theorem row9a31n1 : Block 9 31 1 :=
  certified 8 31 1 (by decide) (by decide) (by decide +kernel)

theorem row9a32n1 : Block 9 32 1 :=
  certified 8 32 1 (by decide) (by decide) (by decide +kernel)

theorem row9a31n2 : Block 9 31 2 :=
  @merge 9 31 1 1 row9a31n1 row9a32n1

theorem row9a29n4 : Block 9 29 4 :=
  @merge 9 29 2 2 row9a29n2 row9a31n2

theorem row9a26n7 : Block 9 26 7 :=
  @merge 9 26 3 4 row9a26n3 row9a29n4

theorem row9a20n13 : Block 9 20 13 :=
  @merge 9 20 6 7 row9a20n6 row9a26n7

theorem row9a33n1 : Block 9 33 1 :=
  certified 8 33 1 (by decide) (by decide) (by decide +kernel)

theorem row9a34n1 : Block 9 34 1 :=
  certified 8 34 1 (by decide) (by decide) (by decide +kernel)

theorem row9a35n1 : Block 9 35 1 :=
  certified 8 35 1 (by decide) (by decide) (by decide +kernel)

theorem row9a34n2 : Block 9 34 2 :=
  @merge 9 34 1 1 row9a34n1 row9a35n1

theorem row9a33n3 : Block 9 33 3 :=
  @merge 9 33 1 2 row9a33n1 row9a34n2

theorem row9a36n1 : Block 9 36 1 :=
  certified 8 36 1 (by decide) (by decide) (by decide +kernel)

theorem row9a37n1 : Block 9 37 1 :=
  certified 8 37 1 (by decide) (by decide) (by decide +kernel)

theorem row9a38n1 : Block 9 38 1 :=
  certified 8 38 1 (by decide) (by decide) (by decide +kernel)

theorem row9a37n2 : Block 9 37 2 :=
  @merge 9 37 1 1 row9a37n1 row9a38n1

theorem row9a36n3 : Block 9 36 3 :=
  @merge 9 36 1 2 row9a36n1 row9a37n2

theorem row9a33n6 : Block 9 33 6 :=
  @merge 9 33 3 3 row9a33n3 row9a36n3

theorem row9a39n1 : Block 9 39 1 :=
  certified 8 39 1 (by decide) (by decide) (by decide +kernel)

theorem row9a40n1 : Block 9 40 1 :=
  certified 8 40 1 (by decide) (by decide) (by decide +kernel)

theorem row9a41n1 : Block 9 41 1 :=
  certified 8 41 1 (by decide) (by decide) (by decide +kernel)

theorem row9a40n2 : Block 9 40 2 :=
  @merge 9 40 1 1 row9a40n1 row9a41n1

theorem row9a39n3 : Block 9 39 3 :=
  @merge 9 39 1 2 row9a39n1 row9a40n2

theorem row9a42n1 : Block 9 42 1 :=
  certified 8 42 1 (by decide) (by decide) (by decide +kernel)

theorem row9a43n1 : Block 9 43 1 :=
  certified 8 43 1 (by decide) (by decide) (by decide +kernel)

theorem row9a42n2 : Block 9 42 2 :=
  @merge 9 42 1 1 row9a42n1 row9a43n1

theorem row9a44n1 : Block 9 44 1 :=
  certified 8 44 1 (by decide) (by decide) (by decide +kernel)

theorem row9a45n1 : Block 9 45 1 :=
  certified 8 45 1 (by decide) (by decide) (by decide +kernel)

theorem row9a44n2 : Block 9 44 2 :=
  @merge 9 44 1 1 row9a44n1 row9a45n1

theorem row9a42n4 : Block 9 42 4 :=
  @merge 9 42 2 2 row9a42n2 row9a44n2

theorem row9a39n7 : Block 9 39 7 :=
  @merge 9 39 3 4 row9a39n3 row9a42n4

theorem row9a33n13 : Block 9 33 13 :=
  @merge 9 33 6 7 row9a33n6 row9a39n7

theorem row9a20n26 : Block 9 20 26 :=
  @merge 9 20 13 13 row9a20n13 row9a33n13

theorem row9a46n1 : Block 9 46 1 :=
  certified 8 46 1 (by decide) (by decide) (by decide +kernel)

theorem row9a47n1 : Block 9 47 1 :=
  certified 8 47 1 (by decide) (by decide) (by decide +kernel)

theorem row9a48n1 : Block 9 48 1 :=
  certified 8 48 1 (by decide) (by decide) (by decide +kernel)

theorem row9a47n2 : Block 9 47 2 :=
  @merge 9 47 1 1 row9a47n1 row9a48n1

theorem row9a46n3 : Block 9 46 3 :=
  @merge 9 46 1 2 row9a46n1 row9a47n2

theorem row9a49n1 : Block 9 49 1 :=
  certified 8 49 1 (by decide) (by decide) (by decide +kernel)

theorem row9a50n1 : Block 9 50 1 :=
  certified 8 50 1 (by decide) (by decide) (by decide +kernel)

theorem row9a51n1 : Block 9 51 1 :=
  certified 8 51 1 (by decide) (by decide) (by decide +kernel)

theorem row9a50n2 : Block 9 50 2 :=
  @merge 9 50 1 1 row9a50n1 row9a51n1

theorem row9a49n3 : Block 9 49 3 :=
  @merge 9 49 1 2 row9a49n1 row9a50n2

theorem row9a46n6 : Block 9 46 6 :=
  @merge 9 46 3 3 row9a46n3 row9a49n3

theorem row9a52n1 : Block 9 52 1 :=
  certified 8 52 1 (by decide) (by decide) (by decide +kernel)

theorem row9a53n1 : Block 9 53 1 :=
  certified 8 53 1 (by decide) (by decide) (by decide +kernel)

theorem row9a54n1 : Block 9 54 1 :=
  certified 8 54 1 (by decide) (by decide) (by decide +kernel)

theorem row9a53n2 : Block 9 53 2 :=
  @merge 9 53 1 1 row9a53n1 row9a54n1

theorem row9a52n3 : Block 9 52 3 :=
  @merge 9 52 1 2 row9a52n1 row9a53n2

theorem row9a55n1 : Block 9 55 1 :=
  certified 8 55 1 (by decide) (by decide) (by decide +kernel)

theorem row9a56n1 : Block 9 56 1 :=
  certified 8 56 1 (by decide) (by decide) (by decide +kernel)

theorem row9a55n2 : Block 9 55 2 :=
  @merge 9 55 1 1 row9a55n1 row9a56n1

theorem row9a57n1 : Block 9 57 1 :=
  certified 8 57 1 (by decide) (by decide) (by decide +kernel)

theorem row9a58n1 : Block 9 58 1 :=
  certified 8 58 1 (by decide) (by decide) (by decide +kernel)

theorem row9a57n2 : Block 9 57 2 :=
  @merge 9 57 1 1 row9a57n1 row9a58n1

theorem row9a55n4 : Block 9 55 4 :=
  @merge 9 55 2 2 row9a55n2 row9a57n2

theorem row9a52n7 : Block 9 52 7 :=
  @merge 9 52 3 4 row9a52n3 row9a55n4

theorem row9a46n13 : Block 9 46 13 :=
  @merge 9 46 6 7 row9a46n6 row9a52n7

theorem row9a59n1 : Block 9 59 1 :=
  certified 8 59 1 (by decide) (by decide) (by decide +kernel)

theorem row9a60n1 : Block 9 60 1 :=
  certified 8 60 1 (by decide) (by decide) (by decide +kernel)

theorem row9a61n1 : Block 9 61 1 :=
  certified 8 61 1 (by decide) (by decide) (by decide +kernel)

theorem row9a60n2 : Block 9 60 2 :=
  @merge 9 60 1 1 row9a60n1 row9a61n1

theorem row9a59n3 : Block 9 59 3 :=
  @merge 9 59 1 2 row9a59n1 row9a60n2

theorem row9a62n1 : Block 9 62 1 :=
  certified 8 62 1 (by decide) (by decide) (by decide +kernel)

theorem row9a63n1 : Block 9 63 1 :=
  certified 8 63 1 (by decide) (by decide) (by decide +kernel)

theorem row9a62n2 : Block 9 62 2 :=
  @merge 9 62 1 1 row9a62n1 row9a63n1

theorem row9a64n1 : Block 9 64 1 :=
  certified 8 64 1 (by decide) (by decide) (by decide +kernel)

theorem row9a65n1 : Block 9 65 1 :=
  certified 8 65 1 (by decide) (by decide) (by decide +kernel)

theorem row9a64n2 : Block 9 64 2 :=
  @merge 9 64 1 1 row9a64n1 row9a65n1

theorem row9a62n4 : Block 9 62 4 :=
  @merge 9 62 2 2 row9a62n2 row9a64n2

theorem row9a59n7 : Block 9 59 7 :=
  @merge 9 59 3 4 row9a59n3 row9a62n4

theorem row9a66n1 : Block 9 66 1 :=
  certified 8 66 1 (by decide) (by decide) (by decide +kernel)

theorem row9a67n1 : Block 9 67 1 :=
  certified 8 67 1 (by decide) (by decide) (by decide +kernel)

theorem row9a68n1 : Block 9 68 1 :=
  certified 8 68 1 (by decide) (by decide) (by decide +kernel)

theorem row9a67n2 : Block 9 67 2 :=
  @merge 9 67 1 1 row9a67n1 row9a68n1

theorem row9a66n3 : Block 9 66 3 :=
  @merge 9 66 1 2 row9a66n1 row9a67n2

theorem row9a69n1 : Block 9 69 1 :=
  certified 8 69 1 (by decide) (by decide) (by decide +kernel)

theorem row9a70n1 : Block 9 70 1 :=
  certified 8 70 1 (by decide) (by decide) (by decide +kernel)

theorem row9a69n2 : Block 9 69 2 :=
  @merge 9 69 1 1 row9a69n1 row9a70n1

theorem row9a71n1 : Block 9 71 1 :=
  certified 8 71 1 (by decide) (by decide) (by decide +kernel)

theorem row9a72n1 : Block 9 72 1 :=
  certified 8 72 1 (by decide) (by decide) (by decide +kernel)

theorem row9a71n2 : Block 9 71 2 :=
  @merge 9 71 1 1 row9a71n1 row9a72n1

theorem row9a69n4 : Block 9 69 4 :=
  @merge 9 69 2 2 row9a69n2 row9a71n2

theorem row9a66n7 : Block 9 66 7 :=
  @merge 9 66 3 4 row9a66n3 row9a69n4

theorem row9a59n14 : Block 9 59 14 :=
  @merge 9 59 7 7 row9a59n7 row9a66n7

theorem row9a46n27 : Block 9 46 27 :=
  @merge 9 46 13 14 row9a46n13 row9a59n14

theorem row9a20n53 : Block 9 20 53 :=
  @merge 9 20 26 27 row9a20n26 row9a46n27

theorem row9a73n1 : Block 9 73 1 :=
  certified 8 73 1 (by decide) (by decide) (by decide +kernel)

theorem row9a74n1 : Block 9 74 1 :=
  certified 8 74 1 (by decide) (by decide) (by decide +kernel)

theorem row9a75n1 : Block 9 75 1 :=
  certified 8 75 1 (by decide) (by decide) (by decide +kernel)

theorem row9a74n2 : Block 9 74 2 :=
  @merge 9 74 1 1 row9a74n1 row9a75n1

theorem row9a73n3 : Block 9 73 3 :=
  @merge 9 73 1 2 row9a73n1 row9a74n2

theorem row9a76n1 : Block 9 76 1 :=
  certified 8 76 1 (by decide) (by decide) (by decide +kernel)

theorem row9a77n1 : Block 9 77 1 :=
  certified 8 77 1 (by decide) (by decide) (by decide +kernel)

theorem row9a78n1 : Block 9 78 1 :=
  certified 8 78 1 (by decide) (by decide) (by decide +kernel)

theorem row9a77n2 : Block 9 77 2 :=
  @merge 9 77 1 1 row9a77n1 row9a78n1

theorem row9a76n3 : Block 9 76 3 :=
  @merge 9 76 1 2 row9a76n1 row9a77n2

theorem row9a73n6 : Block 9 73 6 :=
  @merge 9 73 3 3 row9a73n3 row9a76n3

theorem row9a79n1 : Block 9 79 1 :=
  certified 8 79 1 (by decide) (by decide) (by decide +kernel)

theorem row9a80n1 : Block 9 80 1 :=
  certified 8 80 1 (by decide) (by decide) (by decide +kernel)

theorem row9a81n1 : Block 9 81 1 :=
  certified 8 81 1 (by decide) (by decide) (by decide +kernel)

theorem row9a80n2 : Block 9 80 2 :=
  @merge 9 80 1 1 row9a80n1 row9a81n1

theorem row9a79n3 : Block 9 79 3 :=
  @merge 9 79 1 2 row9a79n1 row9a80n2

theorem row9a82n1 : Block 9 82 1 :=
  certified 8 82 1 (by decide) (by decide) (by decide +kernel)

theorem row9a83n1 : Block 9 83 1 :=
  certified 8 83 1 (by decide) (by decide) (by decide +kernel)

theorem row9a82n2 : Block 9 82 2 :=
  @merge 9 82 1 1 row9a82n1 row9a83n1

theorem row9a84n1 : Block 9 84 1 :=
  certified 8 84 1 (by decide) (by decide) (by decide +kernel)

theorem row9a85n1 : Block 9 85 1 :=
  certified 8 85 1 (by decide) (by decide) (by decide +kernel)

theorem row9a84n2 : Block 9 84 2 :=
  @merge 9 84 1 1 row9a84n1 row9a85n1

theorem row9a82n4 : Block 9 82 4 :=
  @merge 9 82 2 2 row9a82n2 row9a84n2

theorem row9a79n7 : Block 9 79 7 :=
  @merge 9 79 3 4 row9a79n3 row9a82n4

theorem row9a73n13 : Block 9 73 13 :=
  @merge 9 73 6 7 row9a73n6 row9a79n7

theorem row9a86n1 : Block 9 86 1 :=
  certified 8 86 1 (by decide) (by decide) (by decide +kernel)

theorem row9a87n1 : Block 9 87 1 :=
  certified 8 87 1 (by decide) (by decide) (by decide +kernel)

theorem row9a88n1 : Block 9 88 1 :=
  certified 8 88 1 (by decide) (by decide) (by decide +kernel)

theorem row9a87n2 : Block 9 87 2 :=
  @merge 9 87 1 1 row9a87n1 row9a88n1

theorem row9a86n3 : Block 9 86 3 :=
  @merge 9 86 1 2 row9a86n1 row9a87n2

theorem row9a89n1 : Block 9 89 1 :=
  certified 8 89 1 (by decide) (by decide) (by decide +kernel)

theorem row9a90n1 : Block 9 90 1 :=
  certified 8 90 1 (by decide) (by decide) (by decide +kernel)

theorem row9a89n2 : Block 9 89 2 :=
  @merge 9 89 1 1 row9a89n1 row9a90n1

theorem row9a91n1 : Block 9 91 1 :=
  certified 8 91 1 (by decide) (by decide) (by decide +kernel)

theorem row9a92n1 : Block 9 92 1 :=
  certified 8 92 1 (by decide) (by decide) (by decide +kernel)

theorem row9a91n2 : Block 9 91 2 :=
  @merge 9 91 1 1 row9a91n1 row9a92n1

theorem row9a89n4 : Block 9 89 4 :=
  @merge 9 89 2 2 row9a89n2 row9a91n2

theorem row9a86n7 : Block 9 86 7 :=
  @merge 9 86 3 4 row9a86n3 row9a89n4

theorem row9a93n1 : Block 9 93 1 :=
  certified 8 93 1 (by decide) (by decide) (by decide +kernel)

theorem row9a94n1 : Block 9 94 1 :=
  certified 8 94 1 (by decide) (by decide) (by decide +kernel)

theorem row9a95n1 : Block 9 95 1 :=
  certified 8 95 1 (by decide) (by decide) (by decide +kernel)

theorem row9a94n2 : Block 9 94 2 :=
  @merge 9 94 1 1 row9a94n1 row9a95n1

theorem row9a93n3 : Block 9 93 3 :=
  @merge 9 93 1 2 row9a93n1 row9a94n2

theorem row9a96n1 : Block 9 96 1 :=
  certified 8 96 1 (by decide) (by decide) (by decide +kernel)

theorem row9a97n1 : Block 9 97 1 :=
  certified 8 97 1 (by decide) (by decide) (by decide +kernel)

theorem row9a96n2 : Block 9 96 2 :=
  @merge 9 96 1 1 row9a96n1 row9a97n1

theorem row9a98n1 : Block 9 98 1 :=
  certified 8 98 1 (by decide) (by decide) (by decide +kernel)

theorem row9a99n1 : Block 9 99 1 :=
  certified 8 99 1 (by decide) (by decide) (by decide +kernel)

theorem row9a98n2 : Block 9 98 2 :=
  @merge 9 98 1 1 row9a98n1 row9a99n1

theorem row9a96n4 : Block 9 96 4 :=
  @merge 9 96 2 2 row9a96n2 row9a98n2

theorem row9a93n7 : Block 9 93 7 :=
  @merge 9 93 3 4 row9a93n3 row9a96n4

theorem row9a86n14 : Block 9 86 14 :=
  @merge 9 86 7 7 row9a86n7 row9a93n7

theorem row9a73n27 : Block 9 73 27 :=
  @merge 9 73 13 14 row9a73n13 row9a86n14

theorem row9a100n1 : Block 9 100 1 :=
  certified 8 100 1 (by decide) (by decide) (by decide +kernel)

theorem row9a101n1 : Block 9 101 1 :=
  certified 8 101 1 (by decide) (by decide) (by decide +kernel)

theorem row9a102n1 : Block 9 102 1 :=
  certified 8 102 1 (by decide) (by decide) (by decide +kernel)

theorem row9a101n2 : Block 9 101 2 :=
  @merge 9 101 1 1 row9a101n1 row9a102n1

theorem row9a100n3 : Block 9 100 3 :=
  @merge 9 100 1 2 row9a100n1 row9a101n2

theorem row9a103n1 : Block 9 103 1 :=
  certified 8 103 1 (by decide) (by decide) (by decide +kernel)

theorem row9a104n1 : Block 9 104 1 :=
  certified 8 104 1 (by decide) (by decide) (by decide +kernel)

theorem row9a105n1 : Block 9 105 1 :=
  certified 8 105 1 (by decide) (by decide) (by decide +kernel)

theorem row9a104n2 : Block 9 104 2 :=
  @merge 9 104 1 1 row9a104n1 row9a105n1

theorem row9a103n3 : Block 9 103 3 :=
  @merge 9 103 1 2 row9a103n1 row9a104n2

theorem row9a100n6 : Block 9 100 6 :=
  @merge 9 100 3 3 row9a100n3 row9a103n3

theorem row9a106n1 : Block 9 106 1 :=
  certified 8 106 1 (by decide) (by decide) (by decide +kernel)

theorem row9a107n1 : Block 9 107 1 :=
  certified 8 107 1 (by decide) (by decide) (by decide +kernel)

theorem row9a108n1 : Block 9 108 1 :=
  certified 8 108 1 (by decide) (by decide) (by decide +kernel)

theorem row9a107n2 : Block 9 107 2 :=
  @merge 9 107 1 1 row9a107n1 row9a108n1

theorem row9a106n3 : Block 9 106 3 :=
  @merge 9 106 1 2 row9a106n1 row9a107n2

theorem row9a109n1 : Block 9 109 1 :=
  certified 8 109 1 (by decide) (by decide) (by decide +kernel)

theorem row9a110n1 : Block 9 110 1 :=
  certified 8 110 1 (by decide) (by decide) (by decide +kernel)

theorem row9a109n2 : Block 9 109 2 :=
  @merge 9 109 1 1 row9a109n1 row9a110n1

theorem row9a111n1 : Block 9 111 1 :=
  certified 8 111 1 (by decide) (by decide) (by decide +kernel)

theorem row9a112n1 : Block 9 112 1 :=
  certified 8 112 1 (by decide) (by decide) (by decide +kernel)

theorem row9a111n2 : Block 9 111 2 :=
  @merge 9 111 1 1 row9a111n1 row9a112n1

theorem row9a109n4 : Block 9 109 4 :=
  @merge 9 109 2 2 row9a109n2 row9a111n2

theorem row9a106n7 : Block 9 106 7 :=
  @merge 9 106 3 4 row9a106n3 row9a109n4

theorem row9a100n13 : Block 9 100 13 :=
  @merge 9 100 6 7 row9a100n6 row9a106n7

theorem row9a113n1 : Block 9 113 1 :=
  certified 8 113 1 (by decide) (by decide) (by decide +kernel)

theorem row9a114n1 : Block 9 114 1 :=
  certified 8 114 1 (by decide) (by decide) (by decide +kernel)

theorem row9a115n1 : Block 9 115 1 :=
  certified 8 115 1 (by decide) (by decide) (by decide +kernel)

theorem row9a114n2 : Block 9 114 2 :=
  @merge 9 114 1 1 row9a114n1 row9a115n1

theorem row9a113n3 : Block 9 113 3 :=
  @merge 9 113 1 2 row9a113n1 row9a114n2

theorem row9a116n1 : Block 9 116 1 :=
  certified 8 116 1 (by decide) (by decide) (by decide +kernel)

theorem row9a117n1 : Block 9 117 1 :=
  certified 8 117 1 (by decide) (by decide) (by decide +kernel)

theorem row9a116n2 : Block 9 116 2 :=
  @merge 9 116 1 1 row9a116n1 row9a117n1

theorem row9a118n1 : Block 9 118 1 :=
  certified 8 118 1 (by decide) (by decide) (by decide +kernel)

theorem row9a119n1 : Block 9 119 1 :=
  certified 8 119 1 (by decide) (by decide) (by decide +kernel)

theorem row9a118n2 : Block 9 118 2 :=
  @merge 9 118 1 1 row9a118n1 row9a119n1

theorem row9a116n4 : Block 9 116 4 :=
  @merge 9 116 2 2 row9a116n2 row9a118n2

theorem row9a113n7 : Block 9 113 7 :=
  @merge 9 113 3 4 row9a113n3 row9a116n4

theorem row9a120n1 : Block 9 120 1 :=
  certified 8 120 1 (by decide) (by decide) (by decide +kernel)

theorem row9a121n1 : Block 9 121 1 :=
  certified 8 121 1 (by decide) (by decide) (by decide +kernel)

theorem row9a122n1 : Block 9 122 1 :=
  certified 8 122 1 (by decide) (by decide) (by decide +kernel)

theorem row9a121n2 : Block 9 121 2 :=
  @merge 9 121 1 1 row9a121n1 row9a122n1

theorem row9a120n3 : Block 9 120 3 :=
  @merge 9 120 1 2 row9a120n1 row9a121n2

theorem row9a123n1 : Block 9 123 1 :=
  certified 8 123 1 (by decide) (by decide) (by decide +kernel)

theorem row9a124n1 : Block 9 124 1 :=
  certified 8 124 1 (by decide) (by decide) (by decide +kernel)

theorem row9a123n2 : Block 9 123 2 :=
  @merge 9 123 1 1 row9a123n1 row9a124n1

theorem row9a125n1 : Block 9 125 1 :=
  certified 8 125 1 (by decide) (by decide) (by decide +kernel)

theorem row9a126n1 : Block 9 126 1 :=
  certified 8 126 1 (by decide) (by decide) (by decide +kernel)

theorem row9a125n2 : Block 9 125 2 :=
  @merge 9 125 1 1 row9a125n1 row9a126n1

theorem row9a123n4 : Block 9 123 4 :=
  @merge 9 123 2 2 row9a123n2 row9a125n2

theorem row9a120n7 : Block 9 120 7 :=
  @merge 9 120 3 4 row9a120n3 row9a123n4

theorem row9a113n14 : Block 9 113 14 :=
  @merge 9 113 7 7 row9a113n7 row9a120n7

theorem row9a100n27 : Block 9 100 27 :=
  @merge 9 100 13 14 row9a100n13 row9a113n14

theorem row9a73n54 : Block 9 73 54 :=
  @merge 9 73 27 27 row9a73n27 row9a100n27

theorem row9a20n107 : Block 9 20 107 :=
  @merge 9 20 53 54 row9a20n53 row9a73n54

theorem row10a22n1 : Block 10 22 1 :=
  certified 9 22 1 (by decide) (by decide) (by decide +kernel)

theorem row10a23n1 : Block 10 23 1 :=
  certified 9 23 1 (by decide) (by decide) (by decide +kernel)

theorem row10a24n1 : Block 10 24 1 :=
  certified 9 24 1 (by decide) (by decide) (by decide +kernel)

theorem row10a23n2 : Block 10 23 2 :=
  @merge 10 23 1 1 row10a23n1 row10a24n1

theorem row10a22n3 : Block 10 22 3 :=
  @merge 10 22 1 2 row10a22n1 row10a23n2

theorem row10a25n1 : Block 10 25 1 :=
  certified 9 25 1 (by decide) (by decide) (by decide +kernel)

theorem row10a26n1 : Block 10 26 1 :=
  certified 9 26 1 (by decide) (by decide) (by decide +kernel)

theorem row10a25n2 : Block 10 25 2 :=
  @merge 10 25 1 1 row10a25n1 row10a26n1

theorem row10a27n1 : Block 10 27 1 :=
  certified 9 27 1 (by decide) (by decide) (by decide +kernel)

theorem row10a28n1 : Block 10 28 1 :=
  certified 9 28 1 (by decide) (by decide) (by decide +kernel)

theorem row10a27n2 : Block 10 27 2 :=
  @merge 10 27 1 1 row10a27n1 row10a28n1

theorem row10a25n4 : Block 10 25 4 :=
  @merge 10 25 2 2 row10a25n2 row10a27n2

theorem row10a22n7 : Block 10 22 7 :=
  @merge 10 22 3 4 row10a22n3 row10a25n4

theorem row10a29n1 : Block 10 29 1 :=
  certified 9 29 1 (by decide) (by decide) (by decide +kernel)

theorem row10a30n1 : Block 10 30 1 :=
  certified 9 30 1 (by decide) (by decide) (by decide +kernel)

theorem row10a31n1 : Block 10 31 1 :=
  certified 9 31 1 (by decide) (by decide) (by decide +kernel)

theorem row10a30n2 : Block 10 30 2 :=
  @merge 10 30 1 1 row10a30n1 row10a31n1

theorem row10a29n3 : Block 10 29 3 :=
  @merge 10 29 1 2 row10a29n1 row10a30n2

theorem row10a32n1 : Block 10 32 1 :=
  certified 9 32 1 (by decide) (by decide) (by decide +kernel)

theorem row10a33n1 : Block 10 33 1 :=
  certified 9 33 1 (by decide) (by decide) (by decide +kernel)

theorem row10a32n2 : Block 10 32 2 :=
  @merge 10 32 1 1 row10a32n1 row10a33n1

theorem row10a34n1 : Block 10 34 1 :=
  certified 9 34 1 (by decide) (by decide) (by decide +kernel)

theorem row10a35n1 : Block 10 35 1 :=
  certified 9 35 1 (by decide) (by decide) (by decide +kernel)

theorem row10a34n2 : Block 10 34 2 :=
  @merge 10 34 1 1 row10a34n1 row10a35n1

theorem row10a32n4 : Block 10 32 4 :=
  @merge 10 32 2 2 row10a32n2 row10a34n2

theorem row10a29n7 : Block 10 29 7 :=
  @merge 10 29 3 4 row10a29n3 row10a32n4

theorem row10a22n14 : Block 10 22 14 :=
  @merge 10 22 7 7 row10a22n7 row10a29n7

theorem row10a36n1 : Block 10 36 1 :=
  certified 9 36 1 (by decide) (by decide) (by decide +kernel)

theorem row10a37n1 : Block 10 37 1 :=
  certified 9 37 1 (by decide) (by decide) (by decide +kernel)

theorem row10a38n1 : Block 10 38 1 :=
  certified 9 38 1 (by decide) (by decide) (by decide +kernel)

theorem row10a37n2 : Block 10 37 2 :=
  @merge 10 37 1 1 row10a37n1 row10a38n1

theorem row10a36n3 : Block 10 36 3 :=
  @merge 10 36 1 2 row10a36n1 row10a37n2

theorem row10a39n1 : Block 10 39 1 :=
  certified 9 39 1 (by decide) (by decide) (by decide +kernel)

theorem row10a40n1 : Block 10 40 1 :=
  certified 9 40 1 (by decide) (by decide) (by decide +kernel)

theorem row10a39n2 : Block 10 39 2 :=
  @merge 10 39 1 1 row10a39n1 row10a40n1

theorem row10a41n1 : Block 10 41 1 :=
  certified 9 41 1 (by decide) (by decide) (by decide +kernel)

theorem row10a42n1 : Block 10 42 1 :=
  certified 9 42 1 (by decide) (by decide) (by decide +kernel)

theorem row10a41n2 : Block 10 41 2 :=
  @merge 10 41 1 1 row10a41n1 row10a42n1

theorem row10a39n4 : Block 10 39 4 :=
  @merge 10 39 2 2 row10a39n2 row10a41n2

theorem row10a36n7 : Block 10 36 7 :=
  @merge 10 36 3 4 row10a36n3 row10a39n4

theorem row10a43n1 : Block 10 43 1 :=
  certified 9 43 1 (by decide) (by decide) (by decide +kernel)

theorem row10a44n1 : Block 10 44 1 :=
  certified 9 44 1 (by decide) (by decide) (by decide +kernel)

theorem row10a43n2 : Block 10 43 2 :=
  @merge 10 43 1 1 row10a43n1 row10a44n1

theorem row10a45n1 : Block 10 45 1 :=
  certified 9 45 1 (by decide) (by decide) (by decide +kernel)

theorem row10a46n1 : Block 10 46 1 :=
  certified 9 46 1 (by decide) (by decide) (by decide +kernel)

theorem row10a45n2 : Block 10 45 2 :=
  @merge 10 45 1 1 row10a45n1 row10a46n1

theorem row10a43n4 : Block 10 43 4 :=
  @merge 10 43 2 2 row10a43n2 row10a45n2

theorem row10a47n1 : Block 10 47 1 :=
  certified 9 47 1 (by decide) (by decide) (by decide +kernel)

theorem row10a48n1 : Block 10 48 1 :=
  certified 9 48 1 (by decide) (by decide) (by decide +kernel)

theorem row10a47n2 : Block 10 47 2 :=
  @merge 10 47 1 1 row10a47n1 row10a48n1

theorem row10a49n1 : Block 10 49 1 :=
  certified 9 49 1 (by decide) (by decide) (by decide +kernel)

theorem row10a50n1 : Block 10 50 1 :=
  certified 9 50 1 (by decide) (by decide) (by decide +kernel)

theorem row10a49n2 : Block 10 49 2 :=
  @merge 10 49 1 1 row10a49n1 row10a50n1

theorem row10a47n4 : Block 10 47 4 :=
  @merge 10 47 2 2 row10a47n2 row10a49n2

theorem row10a43n8 : Block 10 43 8 :=
  @merge 10 43 4 4 row10a43n4 row10a47n4

theorem row10a36n15 : Block 10 36 15 :=
  @merge 10 36 7 8 row10a36n7 row10a43n8

theorem row10a22n29 : Block 10 22 29 :=
  @merge 10 22 14 15 row10a22n14 row10a36n15

theorem row10a51n1 : Block 10 51 1 :=
  certified 9 51 1 (by decide) (by decide) (by decide +kernel)

theorem row10a52n1 : Block 10 52 1 :=
  certified 9 52 1 (by decide) (by decide) (by decide +kernel)

theorem row10a53n1 : Block 10 53 1 :=
  certified 9 53 1 (by decide) (by decide) (by decide +kernel)

theorem row10a52n2 : Block 10 52 2 :=
  @merge 10 52 1 1 row10a52n1 row10a53n1

theorem row10a51n3 : Block 10 51 3 :=
  @merge 10 51 1 2 row10a51n1 row10a52n2

theorem row10a54n1 : Block 10 54 1 :=
  certified 9 54 1 (by decide) (by decide) (by decide +kernel)

theorem row10a55n1 : Block 10 55 1 :=
  certified 9 55 1 (by decide) (by decide) (by decide +kernel)

theorem row10a54n2 : Block 10 54 2 :=
  @merge 10 54 1 1 row10a54n1 row10a55n1

theorem row10a56n1 : Block 10 56 1 :=
  certified 9 56 1 (by decide) (by decide) (by decide +kernel)

theorem row10a57n1 : Block 10 57 1 :=
  certified 9 57 1 (by decide) (by decide) (by decide +kernel)

theorem row10a56n2 : Block 10 56 2 :=
  @merge 10 56 1 1 row10a56n1 row10a57n1

theorem row10a54n4 : Block 10 54 4 :=
  @merge 10 54 2 2 row10a54n2 row10a56n2

theorem row10a51n7 : Block 10 51 7 :=
  @merge 10 51 3 4 row10a51n3 row10a54n4

theorem row10a58n1 : Block 10 58 1 :=
  certified 9 58 1 (by decide) (by decide) (by decide +kernel)

theorem row10a59n1 : Block 10 59 1 :=
  certified 9 59 1 (by decide) (by decide) (by decide +kernel)

theorem row10a58n2 : Block 10 58 2 :=
  @merge 10 58 1 1 row10a58n1 row10a59n1

theorem row10a60n1 : Block 10 60 1 :=
  certified 9 60 1 (by decide) (by decide) (by decide +kernel)

theorem row10a61n1 : Block 10 61 1 :=
  certified 9 61 1 (by decide) (by decide) (by decide +kernel)

theorem row10a60n2 : Block 10 60 2 :=
  @merge 10 60 1 1 row10a60n1 row10a61n1

theorem row10a58n4 : Block 10 58 4 :=
  @merge 10 58 2 2 row10a58n2 row10a60n2

theorem row10a62n1 : Block 10 62 1 :=
  certified 9 62 1 (by decide) (by decide) (by decide +kernel)

theorem row10a63n1 : Block 10 63 1 :=
  certified 9 63 1 (by decide) (by decide) (by decide +kernel)

theorem row10a62n2 : Block 10 62 2 :=
  @merge 10 62 1 1 row10a62n1 row10a63n1

theorem row10a64n1 : Block 10 64 1 :=
  certified 9 64 1 (by decide) (by decide) (by decide +kernel)

theorem row10a65n1 : Block 10 65 1 :=
  certified 9 65 1 (by decide) (by decide) (by decide +kernel)

theorem row10a64n2 : Block 10 64 2 :=
  @merge 10 64 1 1 row10a64n1 row10a65n1

theorem row10a62n4 : Block 10 62 4 :=
  @merge 10 62 2 2 row10a62n2 row10a64n2

theorem row10a58n8 : Block 10 58 8 :=
  @merge 10 58 4 4 row10a58n4 row10a62n4

theorem row10a51n15 : Block 10 51 15 :=
  @merge 10 51 7 8 row10a51n7 row10a58n8

theorem row10a66n1 : Block 10 66 1 :=
  certified 9 66 1 (by decide) (by decide) (by decide +kernel)

theorem row10a67n1 : Block 10 67 1 :=
  certified 9 67 1 (by decide) (by decide) (by decide +kernel)

theorem row10a68n1 : Block 10 68 1 :=
  certified 9 68 1 (by decide) (by decide) (by decide +kernel)

theorem row10a67n2 : Block 10 67 2 :=
  @merge 10 67 1 1 row10a67n1 row10a68n1

theorem row10a66n3 : Block 10 66 3 :=
  @merge 10 66 1 2 row10a66n1 row10a67n2

theorem row10a69n1 : Block 10 69 1 :=
  certified 9 69 1 (by decide) (by decide) (by decide +kernel)

theorem row10a70n1 : Block 10 70 1 :=
  certified 9 70 1 (by decide) (by decide) (by decide +kernel)

theorem row10a69n2 : Block 10 69 2 :=
  @merge 10 69 1 1 row10a69n1 row10a70n1

theorem row10a71n1 : Block 10 71 1 :=
  certified 9 71 1 (by decide) (by decide) (by decide +kernel)

theorem row10a72n1 : Block 10 72 1 :=
  certified 9 72 1 (by decide) (by decide) (by decide +kernel)

theorem row10a71n2 : Block 10 71 2 :=
  @merge 10 71 1 1 row10a71n1 row10a72n1

theorem row10a69n4 : Block 10 69 4 :=
  @merge 10 69 2 2 row10a69n2 row10a71n2

theorem row10a66n7 : Block 10 66 7 :=
  @merge 10 66 3 4 row10a66n3 row10a69n4

theorem row10a73n1 : Block 10 73 1 :=
  certified 9 73 1 (by decide) (by decide) (by decide +kernel)

theorem row10a74n1 : Block 10 74 1 :=
  certified 9 74 1 (by decide) (by decide) (by decide +kernel)

theorem row10a73n2 : Block 10 73 2 :=
  @merge 10 73 1 1 row10a73n1 row10a74n1

theorem row10a75n1 : Block 10 75 1 :=
  certified 9 75 1 (by decide) (by decide) (by decide +kernel)

theorem row10a76n1 : Block 10 76 1 :=
  certified 9 76 1 (by decide) (by decide) (by decide +kernel)

theorem row10a75n2 : Block 10 75 2 :=
  @merge 10 75 1 1 row10a75n1 row10a76n1

theorem row10a73n4 : Block 10 73 4 :=
  @merge 10 73 2 2 row10a73n2 row10a75n2

theorem row10a77n1 : Block 10 77 1 :=
  certified 9 77 1 (by decide) (by decide) (by decide +kernel)

theorem row10a78n1 : Block 10 78 1 :=
  certified 9 78 1 (by decide) (by decide) (by decide +kernel)

theorem row10a77n2 : Block 10 77 2 :=
  @merge 10 77 1 1 row10a77n1 row10a78n1

theorem row10a79n1 : Block 10 79 1 :=
  certified 9 79 1 (by decide) (by decide) (by decide +kernel)

theorem row10a80n1 : Block 10 80 1 :=
  certified 9 80 1 (by decide) (by decide) (by decide +kernel)

theorem row10a79n2 : Block 10 79 2 :=
  @merge 10 79 1 1 row10a79n1 row10a80n1

theorem row10a77n4 : Block 10 77 4 :=
  @merge 10 77 2 2 row10a77n2 row10a79n2

theorem row10a73n8 : Block 10 73 8 :=
  @merge 10 73 4 4 row10a73n4 row10a77n4

theorem row10a66n15 : Block 10 66 15 :=
  @merge 10 66 7 8 row10a66n7 row10a73n8

theorem row10a51n30 : Block 10 51 30 :=
  @merge 10 51 15 15 row10a51n15 row10a66n15

theorem row10a22n59 : Block 10 22 59 :=
  @merge 10 22 29 30 row10a22n29 row10a51n30

theorem row10a81n1 : Block 10 81 1 :=
  certified 9 81 1 (by decide) (by decide) (by decide +kernel)

theorem row10a82n1 : Block 10 82 1 :=
  certified 9 82 1 (by decide) (by decide) (by decide +kernel)

theorem row10a83n1 : Block 10 83 1 :=
  certified 9 83 1 (by decide) (by decide) (by decide +kernel)

theorem row10a82n2 : Block 10 82 2 :=
  @merge 10 82 1 1 row10a82n1 row10a83n1

theorem row10a81n3 : Block 10 81 3 :=
  @merge 10 81 1 2 row10a81n1 row10a82n2

theorem row10a84n1 : Block 10 84 1 :=
  certified 9 84 1 (by decide) (by decide) (by decide +kernel)

theorem row10a85n1 : Block 10 85 1 :=
  certified 9 85 1 (by decide) (by decide) (by decide +kernel)

theorem row10a84n2 : Block 10 84 2 :=
  @merge 10 84 1 1 row10a84n1 row10a85n1

theorem row10a86n1 : Block 10 86 1 :=
  certified 9 86 1 (by decide) (by decide) (by decide +kernel)

theorem row10a87n1 : Block 10 87 1 :=
  certified 9 87 1 (by decide) (by decide) (by decide +kernel)

theorem row10a86n2 : Block 10 86 2 :=
  @merge 10 86 1 1 row10a86n1 row10a87n1

theorem row10a84n4 : Block 10 84 4 :=
  @merge 10 84 2 2 row10a84n2 row10a86n2

theorem row10a81n7 : Block 10 81 7 :=
  @merge 10 81 3 4 row10a81n3 row10a84n4

theorem row10a88n1 : Block 10 88 1 :=
  certified 9 88 1 (by decide) (by decide) (by decide +kernel)

theorem row10a89n1 : Block 10 89 1 :=
  certified 9 89 1 (by decide) (by decide) (by decide +kernel)

theorem row10a88n2 : Block 10 88 2 :=
  @merge 10 88 1 1 row10a88n1 row10a89n1

theorem row10a90n1 : Block 10 90 1 :=
  certified 9 90 1 (by decide) (by decide) (by decide +kernel)

theorem row10a91n1 : Block 10 91 1 :=
  certified 9 91 1 (by decide) (by decide) (by decide +kernel)

theorem row10a90n2 : Block 10 90 2 :=
  @merge 10 90 1 1 row10a90n1 row10a91n1

theorem row10a88n4 : Block 10 88 4 :=
  @merge 10 88 2 2 row10a88n2 row10a90n2

theorem row10a92n1 : Block 10 92 1 :=
  certified 9 92 1 (by decide) (by decide) (by decide +kernel)

theorem row10a93n1 : Block 10 93 1 :=
  certified 9 93 1 (by decide) (by decide) (by decide +kernel)

theorem row10a92n2 : Block 10 92 2 :=
  @merge 10 92 1 1 row10a92n1 row10a93n1

theorem row10a94n1 : Block 10 94 1 :=
  certified 9 94 1 (by decide) (by decide) (by decide +kernel)

theorem row10a95n1 : Block 10 95 1 :=
  certified 9 95 1 (by decide) (by decide) (by decide +kernel)

theorem row10a94n2 : Block 10 94 2 :=
  @merge 10 94 1 1 row10a94n1 row10a95n1

theorem row10a92n4 : Block 10 92 4 :=
  @merge 10 92 2 2 row10a92n2 row10a94n2

theorem row10a88n8 : Block 10 88 8 :=
  @merge 10 88 4 4 row10a88n4 row10a92n4

theorem row10a81n15 : Block 10 81 15 :=
  @merge 10 81 7 8 row10a81n7 row10a88n8

theorem row10a96n1 : Block 10 96 1 :=
  certified 9 96 1 (by decide) (by decide) (by decide +kernel)

theorem row10a97n1 : Block 10 97 1 :=
  certified 9 97 1 (by decide) (by decide) (by decide +kernel)

theorem row10a98n1 : Block 10 98 1 :=
  certified 9 98 1 (by decide) (by decide) (by decide +kernel)

theorem row10a97n2 : Block 10 97 2 :=
  @merge 10 97 1 1 row10a97n1 row10a98n1

theorem row10a96n3 : Block 10 96 3 :=
  @merge 10 96 1 2 row10a96n1 row10a97n2

theorem row10a99n1 : Block 10 99 1 :=
  certified 9 99 1 (by decide) (by decide) (by decide +kernel)

theorem row10a100n1 : Block 10 100 1 :=
  certified 9 100 1 (by decide) (by decide) (by decide +kernel)

theorem row10a99n2 : Block 10 99 2 :=
  @merge 10 99 1 1 row10a99n1 row10a100n1

theorem row10a101n1 : Block 10 101 1 :=
  certified 9 101 1 (by decide) (by decide) (by decide +kernel)

theorem row10a102n1 : Block 10 102 1 :=
  certified 9 102 1 (by decide) (by decide) (by decide +kernel)

theorem row10a101n2 : Block 10 101 2 :=
  @merge 10 101 1 1 row10a101n1 row10a102n1

theorem row10a99n4 : Block 10 99 4 :=
  @merge 10 99 2 2 row10a99n2 row10a101n2

theorem row10a96n7 : Block 10 96 7 :=
  @merge 10 96 3 4 row10a96n3 row10a99n4

theorem row10a103n1 : Block 10 103 1 :=
  certified 9 103 1 (by decide) (by decide) (by decide +kernel)

theorem row10a104n1 : Block 10 104 1 :=
  certified 9 104 1 (by decide) (by decide) (by decide +kernel)

theorem row10a103n2 : Block 10 103 2 :=
  @merge 10 103 1 1 row10a103n1 row10a104n1

theorem row10a105n1 : Block 10 105 1 :=
  certified 9 105 1 (by decide) (by decide) (by decide +kernel)

theorem row10a106n1 : Block 10 106 1 :=
  certified 9 106 1 (by decide) (by decide) (by decide +kernel)

theorem row10a105n2 : Block 10 105 2 :=
  @merge 10 105 1 1 row10a105n1 row10a106n1

theorem row10a103n4 : Block 10 103 4 :=
  @merge 10 103 2 2 row10a103n2 row10a105n2

theorem row10a107n1 : Block 10 107 1 :=
  certified 9 107 1 (by decide) (by decide) (by decide +kernel)

theorem row10a108n1 : Block 10 108 1 :=
  certified 9 108 1 (by decide) (by decide) (by decide +kernel)

theorem row10a107n2 : Block 10 107 2 :=
  @merge 10 107 1 1 row10a107n1 row10a108n1

theorem row10a109n1 : Block 10 109 1 :=
  certified 9 109 1 (by decide) (by decide) (by decide +kernel)

theorem row10a110n1 : Block 10 110 1 :=
  certified 9 110 1 (by decide) (by decide) (by decide +kernel)

theorem row10a109n2 : Block 10 109 2 :=
  @merge 10 109 1 1 row10a109n1 row10a110n1

theorem row10a107n4 : Block 10 107 4 :=
  @merge 10 107 2 2 row10a107n2 row10a109n2

theorem row10a103n8 : Block 10 103 8 :=
  @merge 10 103 4 4 row10a103n4 row10a107n4

theorem row10a96n15 : Block 10 96 15 :=
  @merge 10 96 7 8 row10a96n7 row10a103n8

theorem row10a81n30 : Block 10 81 30 :=
  @merge 10 81 15 15 row10a81n15 row10a96n15

theorem row10a111n1 : Block 10 111 1 :=
  certified 9 111 1 (by decide) (by decide) (by decide +kernel)

theorem row10a112n1 : Block 10 112 1 :=
  certified 9 112 1 (by decide) (by decide) (by decide +kernel)

theorem row10a113n1 : Block 10 113 1 :=
  certified 9 113 1 (by decide) (by decide) (by decide +kernel)

theorem row10a112n2 : Block 10 112 2 :=
  @merge 10 112 1 1 row10a112n1 row10a113n1

theorem row10a111n3 : Block 10 111 3 :=
  @merge 10 111 1 2 row10a111n1 row10a112n2

theorem row10a114n1 : Block 10 114 1 :=
  certified 9 114 1 (by decide) (by decide) (by decide +kernel)

theorem row10a115n1 : Block 10 115 1 :=
  certified 9 115 1 (by decide) (by decide) (by decide +kernel)

theorem row10a114n2 : Block 10 114 2 :=
  @merge 10 114 1 1 row10a114n1 row10a115n1

theorem row10a116n1 : Block 10 116 1 :=
  certified 9 116 1 (by decide) (by decide) (by decide +kernel)

theorem row10a117n1 : Block 10 117 1 :=
  certified 9 117 1 (by decide) (by decide) (by decide +kernel)

theorem row10a116n2 : Block 10 116 2 :=
  @merge 10 116 1 1 row10a116n1 row10a117n1

theorem row10a114n4 : Block 10 114 4 :=
  @merge 10 114 2 2 row10a114n2 row10a116n2

theorem row10a111n7 : Block 10 111 7 :=
  @merge 10 111 3 4 row10a111n3 row10a114n4

theorem row10a118n1 : Block 10 118 1 :=
  certified 9 118 1 (by decide) (by decide) (by decide +kernel)

theorem row10a119n1 : Block 10 119 1 :=
  certified 9 119 1 (by decide) (by decide) (by decide +kernel)

theorem row10a118n2 : Block 10 118 2 :=
  @merge 10 118 1 1 row10a118n1 row10a119n1

theorem row10a120n1 : Block 10 120 1 :=
  certified 9 120 1 (by decide) (by decide) (by decide +kernel)

theorem row10a121n1 : Block 10 121 1 :=
  certified 9 121 1 (by decide) (by decide) (by decide +kernel)

theorem row10a120n2 : Block 10 120 2 :=
  @merge 10 120 1 1 row10a120n1 row10a121n1

theorem row10a118n4 : Block 10 118 4 :=
  @merge 10 118 2 2 row10a118n2 row10a120n2

theorem row10a122n1 : Block 10 122 1 :=
  certified 9 122 1 (by decide) (by decide) (by decide +kernel)

theorem row10a123n1 : Block 10 123 1 :=
  certified 9 123 1 (by decide) (by decide) (by decide +kernel)

theorem row10a122n2 : Block 10 122 2 :=
  @merge 10 122 1 1 row10a122n1 row10a123n1

theorem row10a124n1 : Block 10 124 1 :=
  certified 9 124 1 (by decide) (by decide) (by decide +kernel)

theorem row10a125n1 : Block 10 125 1 :=
  certified 9 125 1 (by decide) (by decide) (by decide +kernel)

theorem row10a124n2 : Block 10 124 2 :=
  @merge 10 124 1 1 row10a124n1 row10a125n1

theorem row10a122n4 : Block 10 122 4 :=
  @merge 10 122 2 2 row10a122n2 row10a124n2

theorem row10a118n8 : Block 10 118 8 :=
  @merge 10 118 4 4 row10a118n4 row10a122n4

theorem row10a111n15 : Block 10 111 15 :=
  @merge 10 111 7 8 row10a111n7 row10a118n8

theorem row10a126n1 : Block 10 126 1 :=
  certified 9 126 1 (by decide) (by decide) (by decide +kernel)

theorem row10a127n1 : Block 10 127 1 :=
  certified 9 127 1 (by decide) (by decide) (by decide +kernel)

theorem row10a128n1 : Block 10 128 1 :=
  certified 9 128 1 (by decide) (by decide) (by decide +kernel)

theorem row10a127n2 : Block 10 127 2 :=
  @merge 10 127 1 1 row10a127n1 row10a128n1

theorem row10a126n3 : Block 10 126 3 :=
  @merge 10 126 1 2 row10a126n1 row10a127n2

theorem row10a129n1 : Block 10 129 1 :=
  certified 9 129 1 (by decide) (by decide) (by decide +kernel)

theorem row10a130n1 : Block 10 130 1 :=
  certified 9 130 1 (by decide) (by decide) (by decide +kernel)

theorem row10a129n2 : Block 10 129 2 :=
  @merge 10 129 1 1 row10a129n1 row10a130n1

theorem row10a131n1 : Block 10 131 1 :=
  certified 9 131 1 (by decide) (by decide) (by decide +kernel)

theorem row10a132n1 : Block 10 132 1 :=
  certified 9 132 1 (by decide) (by decide) (by decide +kernel)

theorem row10a131n2 : Block 10 131 2 :=
  @merge 10 131 1 1 row10a131n1 row10a132n1

theorem row10a129n4 : Block 10 129 4 :=
  @merge 10 129 2 2 row10a129n2 row10a131n2

theorem row10a126n7 : Block 10 126 7 :=
  @merge 10 126 3 4 row10a126n3 row10a129n4

theorem row10a133n1 : Block 10 133 1 :=
  certified 9 133 1 (by decide) (by decide) (by decide +kernel)

theorem row10a134n1 : Block 10 134 1 :=
  certified 9 134 1 (by decide) (by decide) (by decide +kernel)

theorem row10a133n2 : Block 10 133 2 :=
  @merge 10 133 1 1 row10a133n1 row10a134n1

theorem row10a135n1 : Block 10 135 1 :=
  certified 9 135 1 (by decide) (by decide) (by decide +kernel)

theorem row10a136n1 : Block 10 136 1 :=
  certified 9 136 1 (by decide) (by decide) (by decide +kernel)

theorem row10a135n2 : Block 10 135 2 :=
  @merge 10 135 1 1 row10a135n1 row10a136n1

theorem row10a133n4 : Block 10 133 4 :=
  @merge 10 133 2 2 row10a133n2 row10a135n2

theorem row10a137n1 : Block 10 137 1 :=
  certified 9 137 1 (by decide) (by decide) (by decide +kernel)

theorem row10a138n1 : Block 10 138 1 :=
  certified 9 138 1 (by decide) (by decide) (by decide +kernel)

theorem row10a137n2 : Block 10 137 2 :=
  @merge 10 137 1 1 row10a137n1 row10a138n1

theorem row10a139n1 : Block 10 139 1 :=
  certified 9 139 1 (by decide) (by decide) (by decide +kernel)

theorem row10a140n1 : Block 10 140 1 :=
  certified 9 140 1 (by decide) (by decide) (by decide +kernel)

theorem row10a139n2 : Block 10 139 2 :=
  @merge 10 139 1 1 row10a139n1 row10a140n1

theorem row10a137n4 : Block 10 137 4 :=
  @merge 10 137 2 2 row10a137n2 row10a139n2

theorem row10a133n8 : Block 10 133 8 :=
  @merge 10 133 4 4 row10a133n4 row10a137n4

theorem row10a126n15 : Block 10 126 15 :=
  @merge 10 126 7 8 row10a126n7 row10a133n8

theorem row10a111n30 : Block 10 111 30 :=
  @merge 10 111 15 15 row10a111n15 row10a126n15

theorem row10a81n60 : Block 10 81 60 :=
  @merge 10 81 30 30 row10a81n30 row10a111n30

theorem row10a22n119 : Block 10 22 119 :=
  @merge 10 22 59 60 row10a22n59 row10a81n60

end PathPeriods.BatchMid
