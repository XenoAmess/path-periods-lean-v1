module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.BatchMid
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem row12a26n1 : Block 12 26 1 :=
  certified 11 26 1 (by decide) (by decide) (by decide +kernel)

theorem row12a27n1 : Block 12 27 1 :=
  certified 11 27 1 (by decide) (by decide) (by decide +kernel)

theorem row12a26n2 : Block 12 26 2 :=
  @merge 12 26 1 1 row12a26n1 row12a27n1

theorem row12a28n1 : Block 12 28 1 :=
  certified 11 28 1 (by decide) (by decide) (by decide +kernel)

theorem row12a29n1 : Block 12 29 1 :=
  certified 11 29 1 (by decide) (by decide) (by decide +kernel)

theorem row12a28n2 : Block 12 28 2 :=
  @merge 12 28 1 1 row12a28n1 row12a29n1

theorem row12a26n4 : Block 12 26 4 :=
  @merge 12 26 2 2 row12a26n2 row12a28n2

theorem row12a30n1 : Block 12 30 1 :=
  certified 11 30 1 (by decide) (by decide) (by decide +kernel)

theorem row12a31n1 : Block 12 31 1 :=
  certified 11 31 1 (by decide) (by decide) (by decide +kernel)

theorem row12a30n2 : Block 12 30 2 :=
  @merge 12 30 1 1 row12a30n1 row12a31n1

theorem row12a32n1 : Block 12 32 1 :=
  certified 11 32 1 (by decide) (by decide) (by decide +kernel)

theorem row12a33n1 : Block 12 33 1 :=
  certified 11 33 1 (by decide) (by decide) (by decide +kernel)

theorem row12a32n2 : Block 12 32 2 :=
  @merge 12 32 1 1 row12a32n1 row12a33n1

theorem row12a30n4 : Block 12 30 4 :=
  @merge 12 30 2 2 row12a30n2 row12a32n2

theorem row12a26n8 : Block 12 26 8 :=
  @merge 12 26 4 4 row12a26n4 row12a30n4

theorem row12a34n1 : Block 12 34 1 :=
  certified 11 34 1 (by decide) (by decide) (by decide +kernel)

theorem row12a35n1 : Block 12 35 1 :=
  certified 11 35 1 (by decide) (by decide) (by decide +kernel)

theorem row12a34n2 : Block 12 34 2 :=
  @merge 12 34 1 1 row12a34n1 row12a35n1

theorem row12a36n1 : Block 12 36 1 :=
  certified 11 36 1 (by decide) (by decide) (by decide +kernel)

theorem row12a37n1 : Block 12 37 1 :=
  certified 11 37 1 (by decide) (by decide) (by decide +kernel)

theorem row12a36n2 : Block 12 36 2 :=
  @merge 12 36 1 1 row12a36n1 row12a37n1

theorem row12a34n4 : Block 12 34 4 :=
  @merge 12 34 2 2 row12a34n2 row12a36n2

theorem row12a38n1 : Block 12 38 1 :=
  certified 11 38 1 (by decide) (by decide) (by decide +kernel)

theorem row12a39n1 : Block 12 39 1 :=
  certified 11 39 1 (by decide) (by decide) (by decide +kernel)

theorem row12a38n2 : Block 12 38 2 :=
  @merge 12 38 1 1 row12a38n1 row12a39n1

theorem row12a40n1 : Block 12 40 1 :=
  certified 11 40 1 (by decide) (by decide) (by decide +kernel)

theorem row12a41n1 : Block 12 41 1 :=
  certified 11 41 1 (by decide) (by decide) (by decide +kernel)

theorem row12a42n1 : Block 12 42 1 :=
  certified 11 42 1 (by decide) (by decide) (by decide +kernel)

theorem row12a41n2 : Block 12 41 2 :=
  @merge 12 41 1 1 row12a41n1 row12a42n1

theorem row12a40n3 : Block 12 40 3 :=
  @merge 12 40 1 2 row12a40n1 row12a41n2

theorem row12a38n5 : Block 12 38 5 :=
  @merge 12 38 2 3 row12a38n2 row12a40n3

theorem row12a34n9 : Block 12 34 9 :=
  @merge 12 34 4 5 row12a34n4 row12a38n5

theorem row12a26n17 : Block 12 26 17 :=
  @merge 12 26 8 9 row12a26n8 row12a34n9

theorem row12a43n1 : Block 12 43 1 :=
  certified 11 43 1 (by decide) (by decide) (by decide +kernel)

theorem row12a44n1 : Block 12 44 1 :=
  certified 11 44 1 (by decide) (by decide) (by decide +kernel)

theorem row12a43n2 : Block 12 43 2 :=
  @merge 12 43 1 1 row12a43n1 row12a44n1

theorem row12a45n1 : Block 12 45 1 :=
  certified 11 45 1 (by decide) (by decide) (by decide +kernel)

theorem row12a46n1 : Block 12 46 1 :=
  certified 11 46 1 (by decide) (by decide) (by decide +kernel)

theorem row12a45n2 : Block 12 45 2 :=
  @merge 12 45 1 1 row12a45n1 row12a46n1

theorem row12a43n4 : Block 12 43 4 :=
  @merge 12 43 2 2 row12a43n2 row12a45n2

theorem row12a47n1 : Block 12 47 1 :=
  certified 11 47 1 (by decide) (by decide) (by decide +kernel)

theorem row12a48n1 : Block 12 48 1 :=
  certified 11 48 1 (by decide) (by decide) (by decide +kernel)

theorem row12a47n2 : Block 12 47 2 :=
  @merge 12 47 1 1 row12a47n1 row12a48n1

theorem row12a49n1 : Block 12 49 1 :=
  certified 11 49 1 (by decide) (by decide) (by decide +kernel)

theorem row12a50n1 : Block 12 50 1 :=
  certified 11 50 1 (by decide) (by decide) (by decide +kernel)

theorem row12a51n1 : Block 12 51 1 :=
  certified 11 51 1 (by decide) (by decide) (by decide +kernel)

theorem row12a50n2 : Block 12 50 2 :=
  @merge 12 50 1 1 row12a50n1 row12a51n1

theorem row12a49n3 : Block 12 49 3 :=
  @merge 12 49 1 2 row12a49n1 row12a50n2

theorem row12a47n5 : Block 12 47 5 :=
  @merge 12 47 2 3 row12a47n2 row12a49n3

theorem row12a43n9 : Block 12 43 9 :=
  @merge 12 43 4 5 row12a43n4 row12a47n5

theorem row12a52n1 : Block 12 52 1 :=
  certified 11 52 1 (by decide) (by decide) (by decide +kernel)

theorem row12a53n1 : Block 12 53 1 :=
  certified 11 53 1 (by decide) (by decide) (by decide +kernel)

theorem row12a52n2 : Block 12 52 2 :=
  @merge 12 52 1 1 row12a52n1 row12a53n1

theorem row12a54n1 : Block 12 54 1 :=
  certified 11 54 1 (by decide) (by decide) (by decide +kernel)

theorem row12a55n1 : Block 12 55 1 :=
  certified 11 55 1 (by decide) (by decide) (by decide +kernel)

theorem row12a54n2 : Block 12 54 2 :=
  @merge 12 54 1 1 row12a54n1 row12a55n1

theorem row12a52n4 : Block 12 52 4 :=
  @merge 12 52 2 2 row12a52n2 row12a54n2

theorem row12a56n1 : Block 12 56 1 :=
  certified 11 56 1 (by decide) (by decide) (by decide +kernel)

theorem row12a57n1 : Block 12 57 1 :=
  certified 11 57 1 (by decide) (by decide) (by decide +kernel)

theorem row12a56n2 : Block 12 56 2 :=
  @merge 12 56 1 1 row12a56n1 row12a57n1

theorem row12a58n1 : Block 12 58 1 :=
  certified 11 58 1 (by decide) (by decide) (by decide +kernel)

theorem row12a59n1 : Block 12 59 1 :=
  certified 11 59 1 (by decide) (by decide) (by decide +kernel)

theorem row12a60n1 : Block 12 60 1 :=
  certified 11 60 1 (by decide) (by decide) (by decide +kernel)

theorem row12a59n2 : Block 12 59 2 :=
  @merge 12 59 1 1 row12a59n1 row12a60n1

theorem row12a58n3 : Block 12 58 3 :=
  @merge 12 58 1 2 row12a58n1 row12a59n2

theorem row12a56n5 : Block 12 56 5 :=
  @merge 12 56 2 3 row12a56n2 row12a58n3

theorem row12a52n9 : Block 12 52 9 :=
  @merge 12 52 4 5 row12a52n4 row12a56n5

theorem row12a43n18 : Block 12 43 18 :=
  @merge 12 43 9 9 row12a43n9 row12a52n9

theorem row12a26n35 : Block 12 26 35 :=
  @merge 12 26 17 18 row12a26n17 row12a43n18

theorem row12a61n1 : Block 12 61 1 :=
  certified 11 61 1 (by decide) (by decide) (by decide +kernel)

theorem row12a62n1 : Block 12 62 1 :=
  certified 11 62 1 (by decide) (by decide) (by decide +kernel)

theorem row12a61n2 : Block 12 61 2 :=
  @merge 12 61 1 1 row12a61n1 row12a62n1

theorem row12a63n1 : Block 12 63 1 :=
  certified 11 63 1 (by decide) (by decide) (by decide +kernel)

theorem row12a64n1 : Block 12 64 1 :=
  certified 11 64 1 (by decide) (by decide) (by decide +kernel)

theorem row12a63n2 : Block 12 63 2 :=
  @merge 12 63 1 1 row12a63n1 row12a64n1

theorem row12a61n4 : Block 12 61 4 :=
  @merge 12 61 2 2 row12a61n2 row12a63n2

theorem row12a65n1 : Block 12 65 1 :=
  certified 11 65 1 (by decide) (by decide) (by decide +kernel)

theorem row12a66n1 : Block 12 66 1 :=
  certified 11 66 1 (by decide) (by decide) (by decide +kernel)

theorem row12a65n2 : Block 12 65 2 :=
  @merge 12 65 1 1 row12a65n1 row12a66n1

theorem row12a67n1 : Block 12 67 1 :=
  certified 11 67 1 (by decide) (by decide) (by decide +kernel)

theorem row12a68n1 : Block 12 68 1 :=
  certified 11 68 1 (by decide) (by decide) (by decide +kernel)

theorem row12a69n1 : Block 12 69 1 :=
  certified 11 69 1 (by decide) (by decide) (by decide +kernel)

theorem row12a68n2 : Block 12 68 2 :=
  @merge 12 68 1 1 row12a68n1 row12a69n1

theorem row12a67n3 : Block 12 67 3 :=
  @merge 12 67 1 2 row12a67n1 row12a68n2

theorem row12a65n5 : Block 12 65 5 :=
  @merge 12 65 2 3 row12a65n2 row12a67n3

theorem row12a61n9 : Block 12 61 9 :=
  @merge 12 61 4 5 row12a61n4 row12a65n5

theorem row12a70n1 : Block 12 70 1 :=
  certified 11 70 1 (by decide) (by decide) (by decide +kernel)

theorem row12a71n1 : Block 12 71 1 :=
  certified 11 71 1 (by decide) (by decide) (by decide +kernel)

theorem row12a70n2 : Block 12 70 2 :=
  @merge 12 70 1 1 row12a70n1 row12a71n1

theorem row12a72n1 : Block 12 72 1 :=
  certified 11 72 1 (by decide) (by decide) (by decide +kernel)

theorem row12a73n1 : Block 12 73 1 :=
  certified 11 73 1 (by decide) (by decide) (by decide +kernel)

theorem row12a72n2 : Block 12 72 2 :=
  @merge 12 72 1 1 row12a72n1 row12a73n1

theorem row12a70n4 : Block 12 70 4 :=
  @merge 12 70 2 2 row12a70n2 row12a72n2

theorem row12a74n1 : Block 12 74 1 :=
  certified 11 74 1 (by decide) (by decide) (by decide +kernel)

theorem row12a75n1 : Block 12 75 1 :=
  certified 11 75 1 (by decide) (by decide) (by decide +kernel)

theorem row12a74n2 : Block 12 74 2 :=
  @merge 12 74 1 1 row12a74n1 row12a75n1

theorem row12a76n1 : Block 12 76 1 :=
  certified 11 76 1 (by decide) (by decide) (by decide +kernel)

theorem row12a77n1 : Block 12 77 1 :=
  certified 11 77 1 (by decide) (by decide) (by decide +kernel)

theorem row12a78n1 : Block 12 78 1 :=
  certified 11 78 1 (by decide) (by decide) (by decide +kernel)

theorem row12a77n2 : Block 12 77 2 :=
  @merge 12 77 1 1 row12a77n1 row12a78n1

theorem row12a76n3 : Block 12 76 3 :=
  @merge 12 76 1 2 row12a76n1 row12a77n2

theorem row12a74n5 : Block 12 74 5 :=
  @merge 12 74 2 3 row12a74n2 row12a76n3

theorem row12a70n9 : Block 12 70 9 :=
  @merge 12 70 4 5 row12a70n4 row12a74n5

theorem row12a61n18 : Block 12 61 18 :=
  @merge 12 61 9 9 row12a61n9 row12a70n9

theorem row12a79n1 : Block 12 79 1 :=
  certified 11 79 1 (by decide) (by decide) (by decide +kernel)

theorem row12a80n1 : Block 12 80 1 :=
  certified 11 80 1 (by decide) (by decide) (by decide +kernel)

theorem row12a79n2 : Block 12 79 2 :=
  @merge 12 79 1 1 row12a79n1 row12a80n1

theorem row12a81n1 : Block 12 81 1 :=
  certified 11 81 1 (by decide) (by decide) (by decide +kernel)

theorem row12a82n1 : Block 12 82 1 :=
  certified 11 82 1 (by decide) (by decide) (by decide +kernel)

theorem row12a81n2 : Block 12 81 2 :=
  @merge 12 81 1 1 row12a81n1 row12a82n1

theorem row12a79n4 : Block 12 79 4 :=
  @merge 12 79 2 2 row12a79n2 row12a81n2

theorem row12a83n1 : Block 12 83 1 :=
  certified 11 83 1 (by decide) (by decide) (by decide +kernel)

theorem row12a84n1 : Block 12 84 1 :=
  certified 11 84 1 (by decide) (by decide) (by decide +kernel)

theorem row12a83n2 : Block 12 83 2 :=
  @merge 12 83 1 1 row12a83n1 row12a84n1

theorem row12a85n1 : Block 12 85 1 :=
  certified 11 85 1 (by decide) (by decide) (by decide +kernel)

theorem row12a86n1 : Block 12 86 1 :=
  certified 11 86 1 (by decide) (by decide) (by decide +kernel)

theorem row12a87n1 : Block 12 87 1 :=
  certified 11 87 1 (by decide) (by decide) (by decide +kernel)

theorem row12a86n2 : Block 12 86 2 :=
  @merge 12 86 1 1 row12a86n1 row12a87n1

theorem row12a85n3 : Block 12 85 3 :=
  @merge 12 85 1 2 row12a85n1 row12a86n2

theorem row12a83n5 : Block 12 83 5 :=
  @merge 12 83 2 3 row12a83n2 row12a85n3

theorem row12a79n9 : Block 12 79 9 :=
  @merge 12 79 4 5 row12a79n4 row12a83n5

theorem row12a88n1 : Block 12 88 1 :=
  certified 11 88 1 (by decide) (by decide) (by decide +kernel)

theorem row12a89n1 : Block 12 89 1 :=
  certified 11 89 1 (by decide) (by decide) (by decide +kernel)

theorem row12a88n2 : Block 12 88 2 :=
  @merge 12 88 1 1 row12a88n1 row12a89n1

theorem row12a90n1 : Block 12 90 1 :=
  certified 11 90 1 (by decide) (by decide) (by decide +kernel)

theorem row12a91n1 : Block 12 91 1 :=
  certified 11 91 1 (by decide) (by decide) (by decide +kernel)

theorem row12a90n2 : Block 12 90 2 :=
  @merge 12 90 1 1 row12a90n1 row12a91n1

theorem row12a88n4 : Block 12 88 4 :=
  @merge 12 88 2 2 row12a88n2 row12a90n2

theorem row12a92n1 : Block 12 92 1 :=
  certified 11 92 1 (by decide) (by decide) (by decide +kernel)

theorem row12a93n1 : Block 12 93 1 :=
  certified 11 93 1 (by decide) (by decide) (by decide +kernel)

theorem row12a92n2 : Block 12 92 2 :=
  @merge 12 92 1 1 row12a92n1 row12a93n1

theorem row12a94n1 : Block 12 94 1 :=
  certified 11 94 1 (by decide) (by decide) (by decide +kernel)

theorem row12a95n1 : Block 12 95 1 :=
  certified 11 95 1 (by decide) (by decide) (by decide +kernel)

theorem row12a96n1 : Block 12 96 1 :=
  certified 11 96 1 (by decide) (by decide) (by decide +kernel)

theorem row12a95n2 : Block 12 95 2 :=
  @merge 12 95 1 1 row12a95n1 row12a96n1

theorem row12a94n3 : Block 12 94 3 :=
  @merge 12 94 1 2 row12a94n1 row12a95n2

theorem row12a92n5 : Block 12 92 5 :=
  @merge 12 92 2 3 row12a92n2 row12a94n3

theorem row12a88n9 : Block 12 88 9 :=
  @merge 12 88 4 5 row12a88n4 row12a92n5

theorem row12a79n18 : Block 12 79 18 :=
  @merge 12 79 9 9 row12a79n9 row12a88n9

theorem row12a61n36 : Block 12 61 36 :=
  @merge 12 61 18 18 row12a61n18 row12a79n18

theorem row12a26n71 : Block 12 26 71 :=
  @merge 12 26 35 36 row12a26n35 row12a61n36

theorem row12a97n1 : Block 12 97 1 :=
  certified 11 97 1 (by decide) (by decide) (by decide +kernel)

theorem row12a98n1 : Block 12 98 1 :=
  certified 11 98 1 (by decide) (by decide) (by decide +kernel)

theorem row12a97n2 : Block 12 97 2 :=
  @merge 12 97 1 1 row12a97n1 row12a98n1

theorem row12a99n1 : Block 12 99 1 :=
  certified 11 99 1 (by decide) (by decide) (by decide +kernel)

theorem row12a100n1 : Block 12 100 1 :=
  certified 11 100 1 (by decide) (by decide) (by decide +kernel)

theorem row12a99n2 : Block 12 99 2 :=
  @merge 12 99 1 1 row12a99n1 row12a100n1

theorem row12a97n4 : Block 12 97 4 :=
  @merge 12 97 2 2 row12a97n2 row12a99n2

theorem row12a101n1 : Block 12 101 1 :=
  certified 11 101 1 (by decide) (by decide) (by decide +kernel)

theorem row12a102n1 : Block 12 102 1 :=
  certified 11 102 1 (by decide) (by decide) (by decide +kernel)

theorem row12a101n2 : Block 12 101 2 :=
  @merge 12 101 1 1 row12a101n1 row12a102n1

theorem row12a103n1 : Block 12 103 1 :=
  certified 11 103 1 (by decide) (by decide) (by decide +kernel)

theorem row12a104n1 : Block 12 104 1 :=
  certified 11 104 1 (by decide) (by decide) (by decide +kernel)

theorem row12a105n1 : Block 12 105 1 :=
  certified 11 105 1 (by decide) (by decide) (by decide +kernel)

theorem row12a104n2 : Block 12 104 2 :=
  @merge 12 104 1 1 row12a104n1 row12a105n1

theorem row12a103n3 : Block 12 103 3 :=
  @merge 12 103 1 2 row12a103n1 row12a104n2

theorem row12a101n5 : Block 12 101 5 :=
  @merge 12 101 2 3 row12a101n2 row12a103n3

theorem row12a97n9 : Block 12 97 9 :=
  @merge 12 97 4 5 row12a97n4 row12a101n5

theorem row12a106n1 : Block 12 106 1 :=
  certified 11 106 1 (by decide) (by decide) (by decide +kernel)

theorem row12a107n1 : Block 12 107 1 :=
  certified 11 107 1 (by decide) (by decide) (by decide +kernel)

theorem row12a106n2 : Block 12 106 2 :=
  @merge 12 106 1 1 row12a106n1 row12a107n1

theorem row12a108n1 : Block 12 108 1 :=
  certified 11 108 1 (by decide) (by decide) (by decide +kernel)

theorem row12a109n1 : Block 12 109 1 :=
  certified 11 109 1 (by decide) (by decide) (by decide +kernel)

theorem row12a108n2 : Block 12 108 2 :=
  @merge 12 108 1 1 row12a108n1 row12a109n1

theorem row12a106n4 : Block 12 106 4 :=
  @merge 12 106 2 2 row12a106n2 row12a108n2

theorem row12a110n1 : Block 12 110 1 :=
  certified 11 110 1 (by decide) (by decide) (by decide +kernel)

theorem row12a111n1 : Block 12 111 1 :=
  certified 11 111 1 (by decide) (by decide) (by decide +kernel)

theorem row12a110n2 : Block 12 110 2 :=
  @merge 12 110 1 1 row12a110n1 row12a111n1

theorem row12a112n1 : Block 12 112 1 :=
  certified 11 112 1 (by decide) (by decide) (by decide +kernel)

theorem row12a113n1 : Block 12 113 1 :=
  certified 11 113 1 (by decide) (by decide) (by decide +kernel)

theorem row12a114n1 : Block 12 114 1 :=
  certified 11 114 1 (by decide) (by decide) (by decide +kernel)

theorem row12a113n2 : Block 12 113 2 :=
  @merge 12 113 1 1 row12a113n1 row12a114n1

theorem row12a112n3 : Block 12 112 3 :=
  @merge 12 112 1 2 row12a112n1 row12a113n2

theorem row12a110n5 : Block 12 110 5 :=
  @merge 12 110 2 3 row12a110n2 row12a112n3

theorem row12a106n9 : Block 12 106 9 :=
  @merge 12 106 4 5 row12a106n4 row12a110n5

theorem row12a97n18 : Block 12 97 18 :=
  @merge 12 97 9 9 row12a97n9 row12a106n9

theorem row12a115n1 : Block 12 115 1 :=
  certified 11 115 1 (by decide) (by decide) (by decide +kernel)

theorem row12a116n1 : Block 12 116 1 :=
  certified 11 116 1 (by decide) (by decide) (by decide +kernel)

theorem row12a115n2 : Block 12 115 2 :=
  @merge 12 115 1 1 row12a115n1 row12a116n1

theorem row12a117n1 : Block 12 117 1 :=
  certified 11 117 1 (by decide) (by decide) (by decide +kernel)

theorem row12a118n1 : Block 12 118 1 :=
  certified 11 118 1 (by decide) (by decide) (by decide +kernel)

theorem row12a117n2 : Block 12 117 2 :=
  @merge 12 117 1 1 row12a117n1 row12a118n1

theorem row12a115n4 : Block 12 115 4 :=
  @merge 12 115 2 2 row12a115n2 row12a117n2

theorem row12a119n1 : Block 12 119 1 :=
  certified 11 119 1 (by decide) (by decide) (by decide +kernel)

theorem row12a120n1 : Block 12 120 1 :=
  certified 11 120 1 (by decide) (by decide) (by decide +kernel)

theorem row12a119n2 : Block 12 119 2 :=
  @merge 12 119 1 1 row12a119n1 row12a120n1

theorem row12a121n1 : Block 12 121 1 :=
  certified 11 121 1 (by decide) (by decide) (by decide +kernel)

theorem row12a122n1 : Block 12 122 1 :=
  certified 11 122 1 (by decide) (by decide) (by decide +kernel)

theorem row12a123n1 : Block 12 123 1 :=
  certified 11 123 1 (by decide) (by decide) (by decide +kernel)

theorem row12a122n2 : Block 12 122 2 :=
  @merge 12 122 1 1 row12a122n1 row12a123n1

theorem row12a121n3 : Block 12 121 3 :=
  @merge 12 121 1 2 row12a121n1 row12a122n2

theorem row12a119n5 : Block 12 119 5 :=
  @merge 12 119 2 3 row12a119n2 row12a121n3

theorem row12a115n9 : Block 12 115 9 :=
  @merge 12 115 4 5 row12a115n4 row12a119n5

theorem row12a124n1 : Block 12 124 1 :=
  certified 11 124 1 (by decide) (by decide) (by decide +kernel)

theorem row12a125n1 : Block 12 125 1 :=
  certified 11 125 1 (by decide) (by decide) (by decide +kernel)

theorem row12a124n2 : Block 12 124 2 :=
  @merge 12 124 1 1 row12a124n1 row12a125n1

theorem row12a126n1 : Block 12 126 1 :=
  certified 11 126 1 (by decide) (by decide) (by decide +kernel)

theorem row12a127n1 : Block 12 127 1 :=
  certified 11 127 1 (by decide) (by decide) (by decide +kernel)

theorem row12a126n2 : Block 12 126 2 :=
  @merge 12 126 1 1 row12a126n1 row12a127n1

theorem row12a124n4 : Block 12 124 4 :=
  @merge 12 124 2 2 row12a124n2 row12a126n2

theorem row12a128n1 : Block 12 128 1 :=
  certified 11 128 1 (by decide) (by decide) (by decide +kernel)

theorem row12a129n1 : Block 12 129 1 :=
  certified 11 129 1 (by decide) (by decide) (by decide +kernel)

theorem row12a128n2 : Block 12 128 2 :=
  @merge 12 128 1 1 row12a128n1 row12a129n1

theorem row12a130n1 : Block 12 130 1 :=
  certified 11 130 1 (by decide) (by decide) (by decide +kernel)

theorem row12a131n1 : Block 12 131 1 :=
  certified 11 131 1 (by decide) (by decide) (by decide +kernel)

theorem row12a132n1 : Block 12 132 1 :=
  certified 11 132 1 (by decide) (by decide) (by decide +kernel)

theorem row12a131n2 : Block 12 131 2 :=
  @merge 12 131 1 1 row12a131n1 row12a132n1

theorem row12a130n3 : Block 12 130 3 :=
  @merge 12 130 1 2 row12a130n1 row12a131n2

theorem row12a128n5 : Block 12 128 5 :=
  @merge 12 128 2 3 row12a128n2 row12a130n3

theorem row12a124n9 : Block 12 124 9 :=
  @merge 12 124 4 5 row12a124n4 row12a128n5

theorem row12a115n18 : Block 12 115 18 :=
  @merge 12 115 9 9 row12a115n9 row12a124n9

theorem row12a97n36 : Block 12 97 36 :=
  @merge 12 97 18 18 row12a97n18 row12a115n18

theorem row12a133n1 : Block 12 133 1 :=
  certified 11 133 1 (by decide) (by decide) (by decide +kernel)

theorem row12a134n1 : Block 12 134 1 :=
  certified 11 134 1 (by decide) (by decide) (by decide +kernel)

theorem row12a133n2 : Block 12 133 2 :=
  @merge 12 133 1 1 row12a133n1 row12a134n1

theorem row12a135n1 : Block 12 135 1 :=
  certified 11 135 1 (by decide) (by decide) (by decide +kernel)

theorem row12a136n1 : Block 12 136 1 :=
  certified 11 136 1 (by decide) (by decide) (by decide +kernel)

theorem row12a135n2 : Block 12 135 2 :=
  @merge 12 135 1 1 row12a135n1 row12a136n1

theorem row12a133n4 : Block 12 133 4 :=
  @merge 12 133 2 2 row12a133n2 row12a135n2

theorem row12a137n1 : Block 12 137 1 :=
  certified 11 137 1 (by decide) (by decide) (by decide +kernel)

theorem row12a138n1 : Block 12 138 1 :=
  certified 11 138 1 (by decide) (by decide) (by decide +kernel)

theorem row12a137n2 : Block 12 137 2 :=
  @merge 12 137 1 1 row12a137n1 row12a138n1

theorem row12a139n1 : Block 12 139 1 :=
  certified 11 139 1 (by decide) (by decide) (by decide +kernel)

theorem row12a140n1 : Block 12 140 1 :=
  certified 11 140 1 (by decide) (by decide) (by decide +kernel)

theorem row12a141n1 : Block 12 141 1 :=
  certified 11 141 1 (by decide) (by decide) (by decide +kernel)

theorem row12a140n2 : Block 12 140 2 :=
  @merge 12 140 1 1 row12a140n1 row12a141n1

theorem row12a139n3 : Block 12 139 3 :=
  @merge 12 139 1 2 row12a139n1 row12a140n2

theorem row12a137n5 : Block 12 137 5 :=
  @merge 12 137 2 3 row12a137n2 row12a139n3

theorem row12a133n9 : Block 12 133 9 :=
  @merge 12 133 4 5 row12a133n4 row12a137n5

theorem row12a142n1 : Block 12 142 1 :=
  certified 11 142 1 (by decide) (by decide) (by decide +kernel)

theorem row12a143n1 : Block 12 143 1 :=
  certified 11 143 1 (by decide) (by decide) (by decide +kernel)

theorem row12a142n2 : Block 12 142 2 :=
  @merge 12 142 1 1 row12a142n1 row12a143n1

theorem row12a144n1 : Block 12 144 1 :=
  certified 11 144 1 (by decide) (by decide) (by decide +kernel)

theorem row12a145n1 : Block 12 145 1 :=
  certified 11 145 1 (by decide) (by decide) (by decide +kernel)

theorem row12a144n2 : Block 12 144 2 :=
  @merge 12 144 1 1 row12a144n1 row12a145n1

theorem row12a142n4 : Block 12 142 4 :=
  @merge 12 142 2 2 row12a142n2 row12a144n2

theorem row12a146n1 : Block 12 146 1 :=
  certified 11 146 1 (by decide) (by decide) (by decide +kernel)

theorem row12a147n1 : Block 12 147 1 :=
  certified 11 147 1 (by decide) (by decide) (by decide +kernel)

theorem row12a146n2 : Block 12 146 2 :=
  @merge 12 146 1 1 row12a146n1 row12a147n1

theorem row12a148n1 : Block 12 148 1 :=
  certified 11 148 1 (by decide) (by decide) (by decide +kernel)

theorem row12a149n1 : Block 12 149 1 :=
  certified 11 149 1 (by decide) (by decide) (by decide +kernel)

theorem row12a150n1 : Block 12 150 1 :=
  certified 11 150 1 (by decide) (by decide) (by decide +kernel)

theorem row12a149n2 : Block 12 149 2 :=
  @merge 12 149 1 1 row12a149n1 row12a150n1

theorem row12a148n3 : Block 12 148 3 :=
  @merge 12 148 1 2 row12a148n1 row12a149n2

theorem row12a146n5 : Block 12 146 5 :=
  @merge 12 146 2 3 row12a146n2 row12a148n3

theorem row12a142n9 : Block 12 142 9 :=
  @merge 12 142 4 5 row12a142n4 row12a146n5

theorem row12a133n18 : Block 12 133 18 :=
  @merge 12 133 9 9 row12a133n9 row12a142n9

theorem row12a151n1 : Block 12 151 1 :=
  certified 11 151 1 (by decide) (by decide) (by decide +kernel)

theorem row12a152n1 : Block 12 152 1 :=
  certified 11 152 1 (by decide) (by decide) (by decide +kernel)

theorem row12a151n2 : Block 12 151 2 :=
  @merge 12 151 1 1 row12a151n1 row12a152n1

theorem row12a153n1 : Block 12 153 1 :=
  certified 11 153 1 (by decide) (by decide) (by decide +kernel)

theorem row12a154n1 : Block 12 154 1 :=
  certified 11 154 1 (by decide) (by decide) (by decide +kernel)

theorem row12a153n2 : Block 12 153 2 :=
  @merge 12 153 1 1 row12a153n1 row12a154n1

theorem row12a151n4 : Block 12 151 4 :=
  @merge 12 151 2 2 row12a151n2 row12a153n2

theorem row12a155n1 : Block 12 155 1 :=
  certified 11 155 1 (by decide) (by decide) (by decide +kernel)

theorem row12a156n1 : Block 12 156 1 :=
  certified 11 156 1 (by decide) (by decide) (by decide +kernel)

theorem row12a155n2 : Block 12 155 2 :=
  @merge 12 155 1 1 row12a155n1 row12a156n1

theorem row12a157n1 : Block 12 157 1 :=
  certified 11 157 1 (by decide) (by decide) (by decide +kernel)

theorem row12a158n1 : Block 12 158 1 :=
  certified 11 158 1 (by decide) (by decide) (by decide +kernel)

theorem row12a159n1 : Block 12 159 1 :=
  certified 11 159 1 (by decide) (by decide) (by decide +kernel)

theorem row12a158n2 : Block 12 158 2 :=
  @merge 12 158 1 1 row12a158n1 row12a159n1

theorem row12a157n3 : Block 12 157 3 :=
  @merge 12 157 1 2 row12a157n1 row12a158n2

theorem row12a155n5 : Block 12 155 5 :=
  @merge 12 155 2 3 row12a155n2 row12a157n3

theorem row12a151n9 : Block 12 151 9 :=
  @merge 12 151 4 5 row12a151n4 row12a155n5

theorem row12a160n1 : Block 12 160 1 :=
  certified 11 160 1 (by decide) (by decide) (by decide +kernel)

theorem row12a161n1 : Block 12 161 1 :=
  certified 11 161 1 (by decide) (by decide) (by decide +kernel)

theorem row12a160n2 : Block 12 160 2 :=
  @merge 12 160 1 1 row12a160n1 row12a161n1

theorem row12a162n1 : Block 12 162 1 :=
  certified 11 162 1 (by decide) (by decide) (by decide +kernel)

theorem row12a163n1 : Block 12 163 1 :=
  certified 11 163 1 (by decide) (by decide) (by decide +kernel)

theorem row12a162n2 : Block 12 162 2 :=
  @merge 12 162 1 1 row12a162n1 row12a163n1

theorem row12a160n4 : Block 12 160 4 :=
  @merge 12 160 2 2 row12a160n2 row12a162n2

theorem row12a164n1 : Block 12 164 1 :=
  certified 11 164 1 (by decide) (by decide) (by decide +kernel)

theorem row12a165n1 : Block 12 165 1 :=
  certified 11 165 1 (by decide) (by decide) (by decide +kernel)

theorem row12a164n2 : Block 12 164 2 :=
  @merge 12 164 1 1 row12a164n1 row12a165n1

theorem row12a166n1 : Block 12 166 1 :=
  certified 11 166 1 (by decide) (by decide) (by decide +kernel)

theorem row12a167n1 : Block 12 167 1 :=
  certified 11 167 1 (by decide) (by decide) (by decide +kernel)

theorem row12a168n1 : Block 12 168 1 :=
  certified 11 168 1 (by decide) (by decide) (by decide +kernel)

theorem row12a167n2 : Block 12 167 2 :=
  @merge 12 167 1 1 row12a167n1 row12a168n1

theorem row12a166n3 : Block 12 166 3 :=
  @merge 12 166 1 2 row12a166n1 row12a167n2

theorem row12a164n5 : Block 12 164 5 :=
  @merge 12 164 2 3 row12a164n2 row12a166n3

theorem row12a160n9 : Block 12 160 9 :=
  @merge 12 160 4 5 row12a160n4 row12a164n5

theorem row12a151n18 : Block 12 151 18 :=
  @merge 12 151 9 9 row12a151n9 row12a160n9

theorem row12a133n36 : Block 12 133 36 :=
  @merge 12 133 18 18 row12a133n18 row12a151n18

theorem row12a97n72 : Block 12 97 72 :=
  @merge 12 97 36 36 row12a97n36 row12a133n36

theorem row12a26n143 : Block 12 26 143 :=
  @merge 12 26 71 72 row12a26n71 row12a97n72

end PathPeriods.BatchMid
