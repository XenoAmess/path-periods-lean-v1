module

public import PathPeriods.BatchRange

@[expose] public section
noncomputable section

namespace PathPeriods.BatchMid
open PathPeriods.PathBatch
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem row6a14n1 : Block 6 14 1 :=
  certified 5 14 1 (by decide) (by decide) (by decide +kernel)

theorem part6a15s00 : Part 6 15 [false,false] :=
  @free_part 15 3 [false,false] (by decide) (by decide) (by decide +kernel)

theorem part6a15s010 : Part 6 15 [false,true,false] :=
  @free_part 15 2 [false,true,false] (by decide) (by decide) (by decide +kernel)

theorem part6a15s00110 : Part 6 15 [false,false,true,true,false] :=
  @free_part 15 0 [false,false,true,true,false] (by decide) (by decide) (by decide +kernel)

theorem part6a15s10110 : Part 6 15 [true,false,true,true,false] :=
  @free_part 15 0 [true,false,true,true,false] (by decide) (by decide) (by decide +kernel)

theorem part6a15s0110 : Part 6 15 [false,true,true,false] :=
  @combine 6 15 [false,true,true,false] (by decide) part6a15s00110 part6a15s10110

theorem part6a15s1110 : Part 6 15 [true,true,true,false] :=
  @free_part 15 1 [true,true,true,false] (by decide) (by decide) (by decide +kernel)

theorem part6a15s110 : Part 6 15 [true,true,false] :=
  @combine 6 15 [true,true,false] (by decide) part6a15s0110 part6a15s1110

theorem part6a15s10 : Part 6 15 [true,false] :=
  @combine 6 15 [true,false] (by decide) part6a15s010 part6a15s110

theorem part6a15s0 : Part 6 15 [false] :=
  @combine 6 15 [false] (by decide) part6a15s00 part6a15s10

theorem part6a15s1 : Part 6 15 [true] :=
  @free_part 15 4 [true] (by decide) (by decide) (by decide +kernel)

theorem part6a15s : Part 6 15 [] :=
  @combine 6 15 [] (by decide) part6a15s0 part6a15s1

theorem row6a15n1 : Block 6 15 1 := by
  intro i hl hu
  rw [show i=15 by omega]
  exact finish part6a15s

theorem row6a16n4 : Block 6 16 4 :=
  certified 5 16 4 (by decide) (by decide) (by decide +kernel)

theorem row6a20n4 : Block 6 20 4 :=
  certified 5 20 4 (by decide) (by decide) (by decide +kernel)

theorem row6a16n8 : Block 6 16 8 :=
  @merge 6 16 4 4 row6a16n4 row6a20n4

theorem row6a24n4 : Block 6 24 4 :=
  certified 5 24 4 (by decide) (by decide) (by decide +kernel)

theorem row6a28n5 : Block 6 28 5 :=
  certified 5 28 5 (by decide) (by decide) (by decide +kernel)

theorem row6a24n9 : Block 6 24 9 :=
  @merge 6 24 4 5 row6a24n4 row6a28n5

theorem row6a16n17 : Block 6 16 17 :=
  @merge 6 16 8 9 row6a16n8 row6a24n9

theorem row6a33n4 : Block 6 33 4 :=
  certified 5 33 4 (by decide) (by decide) (by decide +kernel)

theorem row6a37n4 : Block 6 37 4 :=
  certified 5 37 4 (by decide) (by decide) (by decide +kernel)

theorem row6a33n8 : Block 6 33 8 :=
  @merge 6 33 4 4 row6a33n4 row6a37n4

theorem row6a41n4 : Block 6 41 4 :=
  certified 5 41 4 (by decide) (by decide) (by decide +kernel)

theorem row6a45n5 : Block 6 45 5 :=
  certified 5 45 5 (by decide) (by decide) (by decide +kernel)

theorem row6a41n9 : Block 6 41 9 :=
  @merge 6 41 4 5 row6a41n4 row6a45n5

theorem row6a33n17 : Block 6 33 17 :=
  @merge 6 33 8 9 row6a33n8 row6a41n9

theorem row6a16n34 : Block 6 16 34 :=
  @merge 6 16 17 17 row6a16n17 row6a33n17

theorem row6a50n4 : Block 6 50 4 :=
  certified 5 50 4 (by decide) (by decide) (by decide +kernel)

theorem row6a54n4 : Block 6 54 4 :=
  certified 5 54 4 (by decide) (by decide) (by decide +kernel)

theorem row6a50n8 : Block 6 50 8 :=
  @merge 6 50 4 4 row6a50n4 row6a54n4

theorem row6a58n4 : Block 6 58 4 :=
  certified 5 58 4 (by decide) (by decide) (by decide +kernel)

theorem row6a62n5 : Block 6 62 5 :=
  certified 5 62 5 (by decide) (by decide) (by decide +kernel)

theorem row6a58n9 : Block 6 58 9 :=
  @merge 6 58 4 5 row6a58n4 row6a62n5

theorem row6a50n17 : Block 6 50 17 :=
  @merge 6 50 8 9 row6a50n8 row6a58n9

theorem row6a67n4 : Block 6 67 4 :=
  certified 5 67 4 (by decide) (by decide) (by decide +kernel)

theorem row6a71n5 : Block 6 71 5 :=
  certified 5 71 5 (by decide) (by decide) (by decide +kernel)

theorem row6a67n9 : Block 6 67 9 :=
  @merge 6 67 4 5 row6a67n4 row6a71n5

theorem row6a76n4 : Block 6 76 4 :=
  certified 5 76 4 (by decide) (by decide) (by decide +kernel)

theorem row6a80n5 : Block 6 80 5 :=
  certified 5 80 5 (by decide) (by decide) (by decide +kernel)

theorem row6a76n9 : Block 6 76 9 :=
  @merge 6 76 4 5 row6a76n4 row6a80n5

theorem row6a67n18 : Block 6 67 18 :=
  @merge 6 67 9 9 row6a67n9 row6a76n9

theorem row6a50n35 : Block 6 50 35 :=
  @merge 6 50 17 18 row6a50n17 row6a67n18

theorem row6a16n69 : Block 6 16 69 :=
  @merge 6 16 34 35 row6a16n34 row6a50n35

theorem row6a14n71 : Block 6 14 71 :=
  @merge 6 14 1 70 row6a14n1 (@merge 6 15 1 69 row6a15n1 row6a16n69)

theorem row7a16n5 : Block 7 16 5 :=
  certified 6 16 5 (by decide) (by decide) (by decide +kernel)

theorem row7a21n5 : Block 7 21 5 :=
  certified 6 21 5 (by decide) (by decide) (by decide +kernel)

theorem row7a16n10 : Block 7 16 10 :=
  @merge 7 16 5 5 row7a16n5 row7a21n5

theorem row7a26n5 : Block 7 26 5 :=
  certified 6 26 5 (by decide) (by decide) (by decide +kernel)

theorem row7a31n5 : Block 7 31 5 :=
  certified 6 31 5 (by decide) (by decide) (by decide +kernel)

theorem row7a26n10 : Block 7 26 10 :=
  @merge 7 26 5 5 row7a26n5 row7a31n5

theorem row7a16n20 : Block 7 16 20 :=
  @merge 7 16 10 10 row7a16n10 row7a26n10

theorem row7a36n5 : Block 7 36 5 :=
  certified 6 36 5 (by decide) (by decide) (by decide +kernel)

theorem row7a41n5 : Block 7 41 5 :=
  certified 6 41 5 (by decide) (by decide) (by decide +kernel)

theorem row7a36n10 : Block 7 36 10 :=
  @merge 7 36 5 5 row7a36n5 row7a41n5

theorem row7a46n5 : Block 7 46 5 :=
  certified 6 46 5 (by decide) (by decide) (by decide +kernel)

theorem row7a51n6 : Block 7 51 6 :=
  certified 6 51 6 (by decide) (by decide) (by decide +kernel)

theorem row7a46n11 : Block 7 46 11 :=
  @merge 7 46 5 6 row7a46n5 row7a51n6

theorem row7a36n21 : Block 7 36 21 :=
  @merge 7 36 10 11 row7a36n10 row7a46n11

theorem row7a16n41 : Block 7 16 41 :=
  @merge 7 16 20 21 row7a16n20 row7a36n21

theorem row7a57n5 : Block 7 57 5 :=
  certified 6 57 5 (by decide) (by decide) (by decide +kernel)

theorem row7a62n5 : Block 7 62 5 :=
  certified 6 62 5 (by decide) (by decide) (by decide +kernel)

theorem row7a57n10 : Block 7 57 10 :=
  @merge 7 57 5 5 row7a57n5 row7a62n5

theorem row7a67n5 : Block 7 67 5 :=
  certified 6 67 5 (by decide) (by decide) (by decide +kernel)

theorem row7a72n6 : Block 7 72 6 :=
  certified 6 72 6 (by decide) (by decide) (by decide +kernel)

theorem row7a67n11 : Block 7 67 11 :=
  @merge 7 67 5 6 row7a67n5 row7a72n6

theorem row7a57n21 : Block 7 57 21 :=
  @merge 7 57 10 11 row7a57n10 row7a67n11

theorem row7a78n5 : Block 7 78 5 :=
  certified 6 78 5 (by decide) (by decide) (by decide +kernel)

theorem row7a83n5 : Block 7 83 5 :=
  certified 6 83 5 (by decide) (by decide) (by decide +kernel)

theorem row7a78n10 : Block 7 78 10 :=
  @merge 7 78 5 5 row7a78n5 row7a83n5

theorem row7a88n5 : Block 7 88 5 :=
  certified 6 88 5 (by decide) (by decide) (by decide +kernel)

theorem row7a93n6 : Block 7 93 6 :=
  certified 6 93 6 (by decide) (by decide) (by decide +kernel)

theorem row7a88n11 : Block 7 88 11 :=
  @merge 7 88 5 6 row7a88n5 row7a93n6

theorem row7a78n21 : Block 7 78 21 :=
  @merge 7 78 10 11 row7a78n10 row7a88n11

theorem row7a57n42 : Block 7 57 42 :=
  @merge 7 57 21 21 row7a57n21 row7a78n21

theorem row7a16n83 : Block 7 16 83 :=
  @merge 7 16 41 42 row7a16n41 row7a57n42

theorem row8a18n2 : Block 8 18 2 :=
  certified 7 18 2 (by decide) (by decide) (by decide +kernel)

theorem row8a20n3 : Block 8 20 3 :=
  certified 7 20 3 (by decide) (by decide) (by decide +kernel)

theorem row8a18n5 : Block 8 18 5 :=
  @merge 8 18 2 3 row8a18n2 row8a20n3

theorem row8a23n3 : Block 8 23 3 :=
  certified 7 23 3 (by decide) (by decide) (by decide +kernel)

theorem row8a26n3 : Block 8 26 3 :=
  certified 7 26 3 (by decide) (by decide) (by decide +kernel)

theorem row8a23n6 : Block 8 23 6 :=
  @merge 8 23 3 3 row8a23n3 row8a26n3

theorem row8a18n11 : Block 8 18 11 :=
  @merge 8 18 5 6 row8a18n5 row8a23n6

theorem row8a29n3 : Block 8 29 3 :=
  certified 7 29 3 (by decide) (by decide) (by decide +kernel)

theorem row8a32n3 : Block 8 32 3 :=
  certified 7 32 3 (by decide) (by decide) (by decide +kernel)

theorem row8a29n6 : Block 8 29 6 :=
  @merge 8 29 3 3 row8a29n3 row8a32n3

theorem row8a35n3 : Block 8 35 3 :=
  certified 7 35 3 (by decide) (by decide) (by decide +kernel)

theorem row8a38n3 : Block 8 38 3 :=
  certified 7 38 3 (by decide) (by decide) (by decide +kernel)

theorem row8a35n6 : Block 8 35 6 :=
  @merge 8 35 3 3 row8a35n3 row8a38n3

theorem row8a29n12 : Block 8 29 12 :=
  @merge 8 29 6 6 row8a29n6 row8a35n6

theorem row8a18n23 : Block 8 18 23 :=
  @merge 8 18 11 12 row8a18n11 row8a29n12

theorem row8a41n3 : Block 8 41 3 :=
  certified 7 41 3 (by decide) (by decide) (by decide +kernel)

theorem row8a44n3 : Block 8 44 3 :=
  certified 7 44 3 (by decide) (by decide) (by decide +kernel)

theorem row8a41n6 : Block 8 41 6 :=
  @merge 8 41 3 3 row8a41n3 row8a44n3

theorem row8a47n3 : Block 8 47 3 :=
  certified 7 47 3 (by decide) (by decide) (by decide +kernel)

theorem row8a50n3 : Block 8 50 3 :=
  certified 7 50 3 (by decide) (by decide) (by decide +kernel)

theorem row8a47n6 : Block 8 47 6 :=
  @merge 8 47 3 3 row8a47n3 row8a50n3

theorem row8a41n12 : Block 8 41 12 :=
  @merge 8 41 6 6 row8a41n6 row8a47n6

theorem row8a53n3 : Block 8 53 3 :=
  certified 7 53 3 (by decide) (by decide) (by decide +kernel)

theorem row8a56n3 : Block 8 56 3 :=
  certified 7 56 3 (by decide) (by decide) (by decide +kernel)

theorem row8a53n6 : Block 8 53 6 :=
  @merge 8 53 3 3 row8a53n3 row8a56n3

theorem row8a59n3 : Block 8 59 3 :=
  certified 7 59 3 (by decide) (by decide) (by decide +kernel)

theorem row8a62n3 : Block 8 62 3 :=
  certified 7 62 3 (by decide) (by decide) (by decide +kernel)

theorem row8a59n6 : Block 8 59 6 :=
  @merge 8 59 3 3 row8a59n3 row8a62n3

theorem row8a53n12 : Block 8 53 12 :=
  @merge 8 53 6 6 row8a53n6 row8a59n6

theorem row8a41n24 : Block 8 41 24 :=
  @merge 8 41 12 12 row8a41n12 row8a53n12

theorem row8a18n47 : Block 8 18 47 :=
  @merge 8 18 23 24 row8a18n23 row8a41n24

theorem row8a65n3 : Block 8 65 3 :=
  certified 7 65 3 (by decide) (by decide) (by decide +kernel)

theorem row8a68n3 : Block 8 68 3 :=
  certified 7 68 3 (by decide) (by decide) (by decide +kernel)

theorem row8a65n6 : Block 8 65 6 :=
  @merge 8 65 3 3 row8a65n3 row8a68n3

theorem row8a71n3 : Block 8 71 3 :=
  certified 7 71 3 (by decide) (by decide) (by decide +kernel)

theorem row8a74n3 : Block 8 74 3 :=
  certified 7 74 3 (by decide) (by decide) (by decide +kernel)

theorem row8a71n6 : Block 8 71 6 :=
  @merge 8 71 3 3 row8a71n3 row8a74n3

theorem row8a65n12 : Block 8 65 12 :=
  @merge 8 65 6 6 row8a65n6 row8a71n6

theorem row8a77n3 : Block 8 77 3 :=
  certified 7 77 3 (by decide) (by decide) (by decide +kernel)

theorem row8a80n3 : Block 8 80 3 :=
  certified 7 80 3 (by decide) (by decide) (by decide +kernel)

theorem row8a77n6 : Block 8 77 6 :=
  @merge 8 77 3 3 row8a77n3 row8a80n3

theorem row8a83n3 : Block 8 83 3 :=
  certified 7 83 3 (by decide) (by decide) (by decide +kernel)

theorem row8a86n3 : Block 8 86 3 :=
  certified 7 86 3 (by decide) (by decide) (by decide +kernel)

theorem row8a83n6 : Block 8 83 6 :=
  @merge 8 83 3 3 row8a83n3 row8a86n3

theorem row8a77n12 : Block 8 77 12 :=
  @merge 8 77 6 6 row8a77n6 row8a83n6

theorem row8a65n24 : Block 8 65 24 :=
  @merge 8 65 12 12 row8a65n12 row8a77n12

theorem row8a89n3 : Block 8 89 3 :=
  certified 7 89 3 (by decide) (by decide) (by decide +kernel)

theorem row8a92n3 : Block 8 92 3 :=
  certified 7 92 3 (by decide) (by decide) (by decide +kernel)

theorem row8a89n6 : Block 8 89 6 :=
  @merge 8 89 3 3 row8a89n3 row8a92n3

theorem row8a95n3 : Block 8 95 3 :=
  certified 7 95 3 (by decide) (by decide) (by decide +kernel)

theorem row8a98n3 : Block 8 98 3 :=
  certified 7 98 3 (by decide) (by decide) (by decide +kernel)

theorem row8a95n6 : Block 8 95 6 :=
  @merge 8 95 3 3 row8a95n3 row8a98n3

theorem row8a89n12 : Block 8 89 12 :=
  @merge 8 89 6 6 row8a89n6 row8a95n6

theorem row8a101n3 : Block 8 101 3 :=
  certified 7 101 3 (by decide) (by decide) (by decide +kernel)

theorem row8a104n3 : Block 8 104 3 :=
  certified 7 104 3 (by decide) (by decide) (by decide +kernel)

theorem row8a101n6 : Block 8 101 6 :=
  @merge 8 101 3 3 row8a101n3 row8a104n3

theorem row8a107n3 : Block 8 107 3 :=
  certified 7 107 3 (by decide) (by decide) (by decide +kernel)

theorem row8a110n3 : Block 8 110 3 :=
  certified 7 110 3 (by decide) (by decide) (by decide +kernel)

theorem row8a107n6 : Block 8 107 6 :=
  @merge 8 107 3 3 row8a107n3 row8a110n3

theorem row8a101n12 : Block 8 101 12 :=
  @merge 8 101 6 6 row8a101n6 row8a107n6

theorem row8a89n24 : Block 8 89 24 :=
  @merge 8 89 12 12 row8a89n12 row8a101n12

theorem row8a65n48 : Block 8 65 48 :=
  @merge 8 65 24 24 row8a65n24 row8a89n24

theorem row8a18n95 : Block 8 18 95 :=
  @merge 8 18 47 48 row8a18n47 row8a65n48

end PathPeriods.BatchMid
