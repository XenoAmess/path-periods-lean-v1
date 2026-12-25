module

public import PathPeriods.LightProof
public import PathPeriods.CombineY1
public import PathPeriods.DataM24A180N65
public import PathPeriods.DataM24A245N65
public import PathPeriods.DataM24A310N27

@[expose] public section
noncomputable section

namespace PathPeriods.SearchBatch
open PathBatch SearchIndex SearchRegion
set_option maxRecDepth 40000
set_option maxHeartbeats 50000000

theorem s24a180u0 : After 24 180 0 23 :=
  after_end 180 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a180u0)

theorem row24a180n1 : Block 24 180 1 :=
  after_row 180 23 (by decide) s24a180u0

theorem s24a181u0 : After 24 181 0 23 :=
  after_end 181 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a181u0)

theorem row24a181n1 : Block 24 181 1 :=
  after_row 181 23 (by decide) s24a181u0

theorem row24a180n2 : Block 24 180 2 :=
  @merge 24 180 1 1 row24a180n1 row24a181n1

theorem s24a182u0 : After 24 182 0 23 :=
  after_end 182 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a182u0)

theorem row24a182n1 : Block 24 182 1 :=
  after_row 182 23 (by decide) s24a182u0

theorem s24a183u0 : After 24 183 0 23 :=
  after_end 183 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a183u0)

theorem row24a183n1 : Block 24 183 1 :=
  after_row 183 23 (by decide) s24a183u0

theorem row24a182n2 : Block 24 182 2 :=
  @merge 24 182 1 1 row24a182n1 row24a183n1

theorem row24a180n4 : Block 24 180 4 :=
  @merge 24 180 2 2 row24a180n2 row24a182n2

theorem s24a184u0 : After 24 184 0 23 :=
  after_end 184 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a184u0)

theorem row24a184n1 : Block 24 184 1 :=
  after_row 184 23 (by decide) s24a184u0

theorem s24a185u0 : After 24 185 0 23 :=
  after_end 185 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a185u0)

theorem row24a185n1 : Block 24 185 1 :=
  after_row 185 23 (by decide) s24a185u0

theorem row24a184n2 : Block 24 184 2 :=
  @merge 24 184 1 1 row24a184n1 row24a185n1

theorem s24a186u0 : After 24 186 0 23 :=
  after_end 186 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a186u0)

theorem row24a186n1 : Block 24 186 1 :=
  after_row 186 23 (by decide) s24a186u0

theorem s24a187u0 : After 24 187 0 23 :=
  after_end 187 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a187u0)

theorem row24a187n1 : Block 24 187 1 :=
  after_row 187 23 (by decide) s24a187u0

theorem row24a186n2 : Block 24 186 2 :=
  @merge 24 186 1 1 row24a186n1 row24a187n1

theorem row24a184n4 : Block 24 184 4 :=
  @merge 24 184 2 2 row24a184n2 row24a186n2

theorem row24a180n8 : Block 24 180 8 :=
  @merge 24 180 4 4 row24a180n4 row24a184n4

theorem s24a188u0 : After 24 188 0 23 :=
  after_end 188 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a188u0)

theorem row24a188n1 : Block 24 188 1 :=
  after_row 188 23 (by decide) s24a188u0

theorem s24a189u0 : After 24 189 0 23 :=
  after_end 189 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a189u0)

theorem row24a189n1 : Block 24 189 1 :=
  after_row 189 23 (by decide) s24a189u0

theorem row24a188n2 : Block 24 188 2 :=
  @merge 24 188 1 1 row24a188n1 row24a189n1

theorem s24a190u0 : After 24 190 0 23 :=
  after_end 190 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a190u0)

theorem row24a190n1 : Block 24 190 1 :=
  after_row 190 23 (by decide) s24a190u0

theorem s24a191u0 : After 24 191 0 23 :=
  after_end 191 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a191u0)

theorem row24a191n1 : Block 24 191 1 :=
  after_row 191 23 (by decide) s24a191u0

theorem row24a190n2 : Block 24 190 2 :=
  @merge 24 190 1 1 row24a190n1 row24a191n1

theorem row24a188n4 : Block 24 188 4 :=
  @merge 24 188 2 2 row24a188n2 row24a190n2

theorem s24a192u0 : After 24 192 0 23 :=
  after_end 192 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a192u0)

theorem row24a192n1 : Block 24 192 1 :=
  after_row 192 23 (by decide) s24a192u0

theorem s24a193u0 : After 24 193 0 23 :=
  after_end 193 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a193u0)

theorem row24a193n1 : Block 24 193 1 :=
  after_row 193 23 (by decide) s24a193u0

theorem row24a192n2 : Block 24 192 2 :=
  @merge 24 192 1 1 row24a192n1 row24a193n1

theorem s24a194u0 : After 24 194 0 23 :=
  after_end 194 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a194u0)

theorem row24a194n1 : Block 24 194 1 :=
  after_row 194 23 (by decide) s24a194u0

theorem s24a195u0 : After 24 195 0 23 :=
  after_end 195 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a195u0)

theorem row24a195n1 : Block 24 195 1 :=
  after_row 195 23 (by decide) s24a195u0

theorem row24a194n2 : Block 24 194 2 :=
  @merge 24 194 1 1 row24a194n1 row24a195n1

theorem row24a192n4 : Block 24 192 4 :=
  @merge 24 192 2 2 row24a192n2 row24a194n2

theorem row24a188n8 : Block 24 188 8 :=
  @merge 24 188 4 4 row24a188n4 row24a192n4

theorem row24a180n16 : Block 24 180 16 :=
  @merge 24 180 8 8 row24a180n8 row24a188n8

theorem s24a196u0 : After 24 196 0 23 :=
  after_end 196 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a196u0)

theorem row24a196n1 : Block 24 196 1 :=
  after_row 196 23 (by decide) s24a196u0

theorem s24a197u0 : After 24 197 0 23 :=
  after_end 197 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a197u0)

theorem row24a197n1 : Block 24 197 1 :=
  after_row 197 23 (by decide) s24a197u0

theorem row24a196n2 : Block 24 196 2 :=
  @merge 24 196 1 1 row24a196n1 row24a197n1

theorem s24a198u0 : After 24 198 0 23 :=
  after_end 198 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a198u0)

theorem row24a198n1 : Block 24 198 1 :=
  after_row 198 23 (by decide) s24a198u0

theorem s24a199u0 : After 24 199 0 23 :=
  after_end 199 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a199u0)

theorem row24a199n1 : Block 24 199 1 :=
  after_row 199 23 (by decide) s24a199u0

theorem row24a198n2 : Block 24 198 2 :=
  @merge 24 198 1 1 row24a198n1 row24a199n1

theorem row24a196n4 : Block 24 196 4 :=
  @merge 24 196 2 2 row24a196n2 row24a198n2

theorem s24a200u0 : After 24 200 0 23 :=
  after_end 200 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a200u0)

theorem row24a200n1 : Block 24 200 1 :=
  after_row 200 23 (by decide) s24a200u0

theorem s24a201u0 : After 24 201 0 23 :=
  after_end 201 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a201u0)

theorem row24a201n1 : Block 24 201 1 :=
  after_row 201 23 (by decide) s24a201u0

theorem row24a200n2 : Block 24 200 2 :=
  @merge 24 200 1 1 row24a200n1 row24a201n1

theorem s24a202u0 : After 24 202 0 23 :=
  after_end 202 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a202u0)

theorem row24a202n1 : Block 24 202 1 :=
  after_row 202 23 (by decide) s24a202u0

theorem s24a203u0 : After 24 203 0 23 :=
  after_end 203 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a203u0)

theorem row24a203n1 : Block 24 203 1 :=
  after_row 203 23 (by decide) s24a203u0

theorem row24a202n2 : Block 24 202 2 :=
  @merge 24 202 1 1 row24a202n1 row24a203n1

theorem row24a200n4 : Block 24 200 4 :=
  @merge 24 200 2 2 row24a200n2 row24a202n2

theorem row24a196n8 : Block 24 196 8 :=
  @merge 24 196 4 4 row24a196n4 row24a200n4

theorem s24a204u0 : After 24 204 0 23 :=
  after_end 204 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a204u0)

theorem row24a204n1 : Block 24 204 1 :=
  after_row 204 23 (by decide) s24a204u0

theorem s24a205u0 : After 24 205 0 23 :=
  after_end 205 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a205u0)

theorem row24a205n1 : Block 24 205 1 :=
  after_row 205 23 (by decide) s24a205u0

theorem row24a204n2 : Block 24 204 2 :=
  @merge 24 204 1 1 row24a204n1 row24a205n1

theorem s24a206u0 : After 24 206 0 23 :=
  after_end 206 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a206u0)

theorem row24a206n1 : Block 24 206 1 :=
  after_row 206 23 (by decide) s24a206u0

theorem s24a207u0 : After 24 207 0 23 :=
  after_end 207 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a207u0)

theorem row24a207n1 : Block 24 207 1 :=
  after_row 207 23 (by decide) s24a207u0

theorem row24a206n2 : Block 24 206 2 :=
  @merge 24 206 1 1 row24a206n1 row24a207n1

theorem row24a204n4 : Block 24 204 4 :=
  @merge 24 204 2 2 row24a204n2 row24a206n2

theorem s24a208u0 : After 24 208 0 23 :=
  after_end 208 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a208u0)

theorem row24a208n1 : Block 24 208 1 :=
  after_row 208 23 (by decide) s24a208u0

theorem s24a209u0 : After 24 209 0 23 :=
  after_end 209 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a209u0)

theorem row24a209n1 : Block 24 209 1 :=
  after_row 209 23 (by decide) s24a209u0

theorem row24a208n2 : Block 24 208 2 :=
  @merge 24 208 1 1 row24a208n1 row24a209n1

theorem s24a210u0 : After 24 210 0 23 :=
  after_end 210 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a210u0)

theorem row24a210n1 : Block 24 210 1 :=
  after_row 210 23 (by decide) s24a210u0

theorem s24a211u0 : After 24 211 0 23 :=
  after_end 211 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a211u0)

theorem row24a211n1 : Block 24 211 1 :=
  after_row 211 23 (by decide) s24a211u0

theorem row24a210n2 : Block 24 210 2 :=
  @merge 24 210 1 1 row24a210n1 row24a211n1

theorem row24a208n4 : Block 24 208 4 :=
  @merge 24 208 2 2 row24a208n2 row24a210n2

theorem row24a204n8 : Block 24 204 8 :=
  @merge 24 204 4 4 row24a204n4 row24a208n4

theorem row24a196n16 : Block 24 196 16 :=
  @merge 24 196 8 8 row24a196n8 row24a204n8

theorem row24a180n32 : Block 24 180 32 :=
  @merge 24 180 16 16 row24a180n16 row24a196n16

theorem s24a212u0 : After 24 212 0 23 :=
  after_end 212 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a212u0)

theorem row24a212n1 : Block 24 212 1 :=
  after_row 212 23 (by decide) s24a212u0

theorem s24a213u0 : After 24 213 0 23 :=
  after_end 213 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a213u0)

theorem row24a213n1 : Block 24 213 1 :=
  after_row 213 23 (by decide) s24a213u0

theorem row24a212n2 : Block 24 212 2 :=
  @merge 24 212 1 1 row24a212n1 row24a213n1

theorem s24a214u0 : After 24 214 0 23 :=
  after_end 214 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a214u0)

theorem row24a214n1 : Block 24 214 1 :=
  after_row 214 23 (by decide) s24a214u0

theorem s24a215u0 : After 24 215 0 23 :=
  after_end 215 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a215u0)

theorem row24a215n1 : Block 24 215 1 :=
  after_row 215 23 (by decide) s24a215u0

theorem row24a214n2 : Block 24 214 2 :=
  @merge 24 214 1 1 row24a214n1 row24a215n1

theorem row24a212n4 : Block 24 212 4 :=
  @merge 24 212 2 2 row24a212n2 row24a214n2

theorem s24a216u0 : After 24 216 0 23 :=
  after_end 216 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a216u0)

theorem row24a216n1 : Block 24 216 1 :=
  after_row 216 23 (by decide) s24a216u0

theorem s24a217u0 : After 24 217 0 23 :=
  after_end 217 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a217u0)

theorem row24a217n1 : Block 24 217 1 :=
  after_row 217 23 (by decide) s24a217u0

theorem row24a216n2 : Block 24 216 2 :=
  @merge 24 216 1 1 row24a216n1 row24a217n1

theorem s24a218u0 : After 24 218 0 23 :=
  after_end 218 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a218u0)

theorem row24a218n1 : Block 24 218 1 :=
  after_row 218 23 (by decide) s24a218u0

theorem s24a219u0 : After 24 219 0 23 :=
  after_end 219 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a219u0)

theorem row24a219n1 : Block 24 219 1 :=
  after_row 219 23 (by decide) s24a219u0

theorem row24a218n2 : Block 24 218 2 :=
  @merge 24 218 1 1 row24a218n1 row24a219n1

theorem row24a216n4 : Block 24 216 4 :=
  @merge 24 216 2 2 row24a216n2 row24a218n2

theorem row24a212n8 : Block 24 212 8 :=
  @merge 24 212 4 4 row24a212n4 row24a216n4

theorem s24a220u0 : After 24 220 0 23 :=
  after_end 220 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a220u0)

theorem row24a220n1 : Block 24 220 1 :=
  after_row 220 23 (by decide) s24a220u0

theorem s24a221u0 : After 24 221 0 23 :=
  after_end 221 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a221u0)

theorem row24a221n1 : Block 24 221 1 :=
  after_row 221 23 (by decide) s24a221u0

theorem row24a220n2 : Block 24 220 2 :=
  @merge 24 220 1 1 row24a220n1 row24a221n1

theorem s24a222u0 : After 24 222 0 23 :=
  after_end 222 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a222u0)

theorem row24a222n1 : Block 24 222 1 :=
  after_row 222 23 (by decide) s24a222u0

theorem s24a223u0 : After 24 223 0 23 :=
  after_end 223 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a223u0)

theorem row24a223n1 : Block 24 223 1 :=
  after_row 223 23 (by decide) s24a223u0

theorem row24a222n2 : Block 24 222 2 :=
  @merge 24 222 1 1 row24a222n1 row24a223n1

theorem row24a220n4 : Block 24 220 4 :=
  @merge 24 220 2 2 row24a220n2 row24a222n2

theorem s24a224u0 : After 24 224 0 23 :=
  after_end 224 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a224u0)

theorem row24a224n1 : Block 24 224 1 :=
  after_row 224 23 (by decide) s24a224u0

theorem s24a225u0 : After 24 225 0 23 :=
  after_end 225 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a225u0)

theorem row24a225n1 : Block 24 225 1 :=
  after_row 225 23 (by decide) s24a225u0

theorem row24a224n2 : Block 24 224 2 :=
  @merge 24 224 1 1 row24a224n1 row24a225n1

theorem s24a226u0 : After 24 226 0 23 :=
  after_end 226 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a226u0)

theorem row24a226n1 : Block 24 226 1 :=
  after_row 226 23 (by decide) s24a226u0

theorem s24a227u0 : After 24 227 0 23 :=
  after_end 227 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a227u0)

theorem row24a227n1 : Block 24 227 1 :=
  after_row 227 23 (by decide) s24a227u0

theorem row24a226n2 : Block 24 226 2 :=
  @merge 24 226 1 1 row24a226n1 row24a227n1

theorem row24a224n4 : Block 24 224 4 :=
  @merge 24 224 2 2 row24a224n2 row24a226n2

theorem row24a220n8 : Block 24 220 8 :=
  @merge 24 220 4 4 row24a220n4 row24a224n4

theorem row24a212n16 : Block 24 212 16 :=
  @merge 24 212 8 8 row24a212n8 row24a220n8

theorem s24a228u0 : After 24 228 0 23 :=
  after_end 228 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a228u0)

theorem row24a228n1 : Block 24 228 1 :=
  after_row 228 23 (by decide) s24a228u0

theorem s24a229u0 : After 24 229 0 23 :=
  after_end 229 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a229u0)

theorem row24a229n1 : Block 24 229 1 :=
  after_row 229 23 (by decide) s24a229u0

theorem row24a228n2 : Block 24 228 2 :=
  @merge 24 228 1 1 row24a228n1 row24a229n1

theorem s24a230u0 : After 24 230 0 23 :=
  after_end 230 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a230u0)

theorem row24a230n1 : Block 24 230 1 :=
  after_row 230 23 (by decide) s24a230u0

theorem s24a231u0 : After 24 231 0 23 :=
  after_end 231 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a231u0)

theorem row24a231n1 : Block 24 231 1 :=
  after_row 231 23 (by decide) s24a231u0

theorem row24a230n2 : Block 24 230 2 :=
  @merge 24 230 1 1 row24a230n1 row24a231n1

theorem row24a228n4 : Block 24 228 4 :=
  @merge 24 228 2 2 row24a228n2 row24a230n2

theorem s24a232u0 : After 24 232 0 23 :=
  after_end 232 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a232u0)

theorem row24a232n1 : Block 24 232 1 :=
  after_row 232 23 (by decide) s24a232u0

theorem s24a233u0 : After 24 233 0 23 :=
  after_end 233 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a233u0)

theorem row24a233n1 : Block 24 233 1 :=
  after_row 233 23 (by decide) s24a233u0

theorem row24a232n2 : Block 24 232 2 :=
  @merge 24 232 1 1 row24a232n1 row24a233n1

theorem s24a234u0 : After 24 234 0 23 :=
  after_end 234 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a234u0)

theorem row24a234n1 : Block 24 234 1 :=
  after_row 234 23 (by decide) s24a234u0

theorem s24a235u0 : After 24 235 0 23 :=
  after_end 235 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a235u0)

theorem row24a235n1 : Block 24 235 1 :=
  after_row 235 23 (by decide) s24a235u0

theorem row24a234n2 : Block 24 234 2 :=
  @merge 24 234 1 1 row24a234n1 row24a235n1

theorem row24a232n4 : Block 24 232 4 :=
  @merge 24 232 2 2 row24a232n2 row24a234n2

theorem row24a228n8 : Block 24 228 8 :=
  @merge 24 228 4 4 row24a228n4 row24a232n4

theorem s24a236u0 : After 24 236 0 23 :=
  after_end 236 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a236u0)

theorem row24a236n1 : Block 24 236 1 :=
  after_row 236 23 (by decide) s24a236u0

theorem s24a237u0 : After 24 237 0 23 :=
  after_end 237 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a237u0)

theorem row24a237n1 : Block 24 237 1 :=
  after_row 237 23 (by decide) s24a237u0

theorem row24a236n2 : Block 24 236 2 :=
  @merge 24 236 1 1 row24a236n1 row24a237n1

theorem s24a238u0 : After 24 238 0 23 :=
  after_end 238 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a238u0)

theorem row24a238n1 : Block 24 238 1 :=
  after_row 238 23 (by decide) s24a238u0

theorem s24a239u0 : After 24 239 0 23 :=
  after_end 239 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a239u0)

theorem row24a239n1 : Block 24 239 1 :=
  after_row 239 23 (by decide) s24a239u0

theorem row24a238n2 : Block 24 238 2 :=
  @merge 24 238 1 1 row24a238n1 row24a239n1

theorem row24a236n4 : Block 24 236 4 :=
  @merge 24 236 2 2 row24a236n2 row24a238n2

theorem s24a240u0 : After 24 240 0 23 :=
  after_end 240 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a240u0)

theorem row24a240n1 : Block 24 240 1 :=
  after_row 240 23 (by decide) s24a240u0

theorem s24a241u0 : After 24 241 0 23 :=
  after_end 241 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a241u0)

theorem row24a241n1 : Block 24 241 1 :=
  after_row 241 23 (by decide) s24a241u0

theorem row24a240n2 : Block 24 240 2 :=
  @merge 24 240 1 1 row24a240n1 row24a241n1

theorem s24a242u0 : After 24 242 0 23 :=
  after_end 242 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a242u0)

theorem row24a242n1 : Block 24 242 1 :=
  after_row 242 23 (by decide) s24a242u0

theorem s24a243u0 : After 24 243 0 23 :=
  after_end 243 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a243u0)

theorem row24a243n1 : Block 24 243 1 :=
  after_row 243 23 (by decide) s24a243u0

theorem s24a244u0 : After 24 244 0 23 :=
  after_end 244 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a244u0)

theorem row24a244n1 : Block 24 244 1 :=
  after_row 244 23 (by decide) s24a244u0

theorem row24a243n2 : Block 24 243 2 :=
  @merge 24 243 1 1 row24a243n1 row24a244n1

theorem row24a242n3 : Block 24 242 3 :=
  @merge 24 242 1 2 row24a242n1 row24a243n2

theorem row24a240n5 : Block 24 240 5 :=
  @merge 24 240 2 3 row24a240n2 row24a242n3

theorem row24a236n9 : Block 24 236 9 :=
  @merge 24 236 4 5 row24a236n4 row24a240n5

theorem row24a228n17 : Block 24 228 17 :=
  @merge 24 228 8 9 row24a228n8 row24a236n9

theorem row24a212n33 : Block 24 212 33 :=
  @merge 24 212 16 17 row24a212n16 row24a228n17

theorem row24a180n65 : Block 24 180 65 :=
  @merge 24 180 32 33 row24a180n32 row24a212n33

theorem s24a245u0 : After 24 245 0 23 :=
  after_end 245 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a245u0)

theorem row24a245n1 : Block 24 245 1 :=
  after_row 245 23 (by decide) s24a245u0

theorem s24a246u0 : After 24 246 0 23 :=
  after_end 246 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a246u0)

theorem row24a246n1 : Block 24 246 1 :=
  after_row 246 23 (by decide) s24a246u0

theorem row24a245n2 : Block 24 245 2 :=
  @merge 24 245 1 1 row24a245n1 row24a246n1

theorem s24a247u0 : After 24 247 0 23 :=
  after_end 247 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a247u0)

theorem row24a247n1 : Block 24 247 1 :=
  after_row 247 23 (by decide) s24a247u0

theorem s24a248u0 : After 24 248 0 23 :=
  after_end 248 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a248u0)

theorem row24a248n1 : Block 24 248 1 :=
  after_row 248 23 (by decide) s24a248u0

theorem row24a247n2 : Block 24 247 2 :=
  @merge 24 247 1 1 row24a247n1 row24a248n1

theorem row24a245n4 : Block 24 245 4 :=
  @merge 24 245 2 2 row24a245n2 row24a247n2

theorem s24a249u0 : After 24 249 0 23 :=
  after_end 249 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a249u0)

theorem row24a249n1 : Block 24 249 1 :=
  after_row 249 23 (by decide) s24a249u0

theorem s24a250u0 : After 24 250 0 23 :=
  after_end 250 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a250u0)

theorem row24a250n1 : Block 24 250 1 :=
  after_row 250 23 (by decide) s24a250u0

theorem row24a249n2 : Block 24 249 2 :=
  @merge 24 249 1 1 row24a249n1 row24a250n1

theorem s24a251u0 : After 24 251 0 23 :=
  after_end 251 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a251u0)

theorem row24a251n1 : Block 24 251 1 :=
  after_row 251 23 (by decide) s24a251u0

theorem s24a252u0 : After 24 252 0 23 :=
  after_end 252 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a252u0)

theorem row24a252n1 : Block 24 252 1 :=
  after_row 252 23 (by decide) s24a252u0

theorem row24a251n2 : Block 24 251 2 :=
  @merge 24 251 1 1 row24a251n1 row24a252n1

theorem row24a249n4 : Block 24 249 4 :=
  @merge 24 249 2 2 row24a249n2 row24a251n2

theorem row24a245n8 : Block 24 245 8 :=
  @merge 24 245 4 4 row24a245n4 row24a249n4

theorem s24a253u0 : After 24 253 0 23 :=
  after_end 253 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a253u0)

theorem row24a253n1 : Block 24 253 1 :=
  after_row 253 23 (by decide) s24a253u0

theorem s24a254u0 : After 24 254 0 23 :=
  after_end 254 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a254u0)

theorem row24a254n1 : Block 24 254 1 :=
  after_row 254 23 (by decide) s24a254u0

theorem row24a253n2 : Block 24 253 2 :=
  @merge 24 253 1 1 row24a253n1 row24a254n1

theorem s24a255u0 : After 24 255 0 23 :=
  after_end 255 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a255u0)

theorem row24a255n1 : Block 24 255 1 :=
  after_row 255 23 (by decide) s24a255u0

theorem s24a256u0 : After 24 256 0 23 :=
  after_end 256 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a256u0)

theorem row24a256n1 : Block 24 256 1 :=
  after_row 256 23 (by decide) s24a256u0

theorem row24a255n2 : Block 24 255 2 :=
  @merge 24 255 1 1 row24a255n1 row24a256n1

theorem row24a253n4 : Block 24 253 4 :=
  @merge 24 253 2 2 row24a253n2 row24a255n2

theorem s24a257u0 : After 24 257 0 23 :=
  after_end 257 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a257u0)

theorem row24a257n1 : Block 24 257 1 :=
  after_row 257 23 (by decide) s24a257u0

theorem s24a258u0 : After 24 258 0 23 :=
  after_end 258 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a258u0)

theorem row24a258n1 : Block 24 258 1 :=
  after_row 258 23 (by decide) s24a258u0

theorem row24a257n2 : Block 24 257 2 :=
  @merge 24 257 1 1 row24a257n1 row24a258n1

theorem s24a259u0 : After 24 259 0 23 :=
  after_end 259 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a259u0)

theorem row24a259n1 : Block 24 259 1 :=
  after_row 259 23 (by decide) s24a259u0

theorem s24a260u0 : After 24 260 0 23 :=
  after_end 260 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a260u0)

theorem row24a260n1 : Block 24 260 1 :=
  after_row 260 23 (by decide) s24a260u0

theorem row24a259n2 : Block 24 259 2 :=
  @merge 24 259 1 1 row24a259n1 row24a260n1

theorem row24a257n4 : Block 24 257 4 :=
  @merge 24 257 2 2 row24a257n2 row24a259n2

theorem row24a253n8 : Block 24 253 8 :=
  @merge 24 253 4 4 row24a253n4 row24a257n4

theorem row24a245n16 : Block 24 245 16 :=
  @merge 24 245 8 8 row24a245n8 row24a253n8

theorem s24a261u0 : After 24 261 0 23 :=
  after_end 261 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a261u0)

theorem row24a261n1 : Block 24 261 1 :=
  after_row 261 23 (by decide) s24a261u0

theorem s24a262u0 : After 24 262 0 23 :=
  after_end 262 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a262u0)

theorem row24a262n1 : Block 24 262 1 :=
  after_row 262 23 (by decide) s24a262u0

theorem row24a261n2 : Block 24 261 2 :=
  @merge 24 261 1 1 row24a261n1 row24a262n1

theorem s24a263u0 : After 24 263 0 23 :=
  after_end 263 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a263u0)

theorem row24a263n1 : Block 24 263 1 :=
  after_row 263 23 (by decide) s24a263u0

theorem s24a264u0 : After 24 264 0 23 :=
  after_end 264 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a264u0)

theorem row24a264n1 : Block 24 264 1 :=
  after_row 264 23 (by decide) s24a264u0

theorem row24a263n2 : Block 24 263 2 :=
  @merge 24 263 1 1 row24a263n1 row24a264n1

theorem row24a261n4 : Block 24 261 4 :=
  @merge 24 261 2 2 row24a261n2 row24a263n2

theorem s24a265u0 : After 24 265 0 23 :=
  after_end 265 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a265u0)

theorem row24a265n1 : Block 24 265 1 :=
  after_row 265 23 (by decide) s24a265u0

theorem s24a266u0 : After 24 266 0 23 :=
  after_end 266 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a266u0)

theorem row24a266n1 : Block 24 266 1 :=
  after_row 266 23 (by decide) s24a266u0

theorem row24a265n2 : Block 24 265 2 :=
  @merge 24 265 1 1 row24a265n1 row24a266n1

theorem s24a267u0 : After 24 267 0 23 :=
  after_end 267 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a267u0)

theorem row24a267n1 : Block 24 267 1 :=
  after_row 267 23 (by decide) s24a267u0

theorem s24a268u0 : After 24 268 0 23 :=
  after_end 268 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a268u0)

theorem row24a268n1 : Block 24 268 1 :=
  after_row 268 23 (by decide) s24a268u0

theorem row24a267n2 : Block 24 267 2 :=
  @merge 24 267 1 1 row24a267n1 row24a268n1

theorem row24a265n4 : Block 24 265 4 :=
  @merge 24 265 2 2 row24a265n2 row24a267n2

theorem row24a261n8 : Block 24 261 8 :=
  @merge 24 261 4 4 row24a261n4 row24a265n4

theorem s24a269u0 : After 24 269 0 23 :=
  after_end 269 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a269u0)

theorem row24a269n1 : Block 24 269 1 :=
  after_row 269 23 (by decide) s24a269u0

theorem s24a270u0 : After 24 270 0 23 :=
  after_end 270 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a270u0)

theorem row24a270n1 : Block 24 270 1 :=
  after_row 270 23 (by decide) s24a270u0

theorem row24a269n2 : Block 24 269 2 :=
  @merge 24 269 1 1 row24a269n1 row24a270n1

theorem s24a271u0 : After 24 271 0 23 :=
  after_end 271 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a271u0)

theorem row24a271n1 : Block 24 271 1 :=
  after_row 271 23 (by decide) s24a271u0

theorem s24a272u0 : After 24 272 0 23 :=
  after_end 272 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a272u0)

theorem row24a272n1 : Block 24 272 1 :=
  after_row 272 23 (by decide) s24a272u0

theorem row24a271n2 : Block 24 271 2 :=
  @merge 24 271 1 1 row24a271n1 row24a272n1

theorem row24a269n4 : Block 24 269 4 :=
  @merge 24 269 2 2 row24a269n2 row24a271n2

theorem s24a273u0 : After 24 273 0 23 :=
  after_end 273 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a273u0)

theorem row24a273n1 : Block 24 273 1 :=
  after_row 273 23 (by decide) s24a273u0

theorem s24a274u0 : After 24 274 0 23 :=
  after_end 274 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a274u0)

theorem row24a274n1 : Block 24 274 1 :=
  after_row 274 23 (by decide) s24a274u0

theorem row24a273n2 : Block 24 273 2 :=
  @merge 24 273 1 1 row24a273n1 row24a274n1

theorem s24a275u0 : After 24 275 0 23 :=
  after_end 275 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a275u0)

theorem row24a275n1 : Block 24 275 1 :=
  after_row 275 23 (by decide) s24a275u0

theorem s24a276u0 : After 24 276 0 23 :=
  after_end 276 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a276u0)

theorem row24a276n1 : Block 24 276 1 :=
  after_row 276 23 (by decide) s24a276u0

theorem row24a275n2 : Block 24 275 2 :=
  @merge 24 275 1 1 row24a275n1 row24a276n1

theorem row24a273n4 : Block 24 273 4 :=
  @merge 24 273 2 2 row24a273n2 row24a275n2

theorem row24a269n8 : Block 24 269 8 :=
  @merge 24 269 4 4 row24a269n4 row24a273n4

theorem row24a261n16 : Block 24 261 16 :=
  @merge 24 261 8 8 row24a261n8 row24a269n8

theorem row24a245n32 : Block 24 245 32 :=
  @merge 24 245 16 16 row24a245n16 row24a261n16

theorem s24a277u0 : After 24 277 0 23 :=
  after_end 277 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a277u0)

theorem row24a277n1 : Block 24 277 1 :=
  after_row 277 23 (by decide) s24a277u0

theorem s24a278u0 : After 24 278 0 23 :=
  after_end 278 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a278u0)

theorem row24a278n1 : Block 24 278 1 :=
  after_row 278 23 (by decide) s24a278u0

theorem row24a277n2 : Block 24 277 2 :=
  @merge 24 277 1 1 row24a277n1 row24a278n1

theorem s24a279u0 : After 24 279 0 23 :=
  after_end 279 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a279u0)

theorem row24a279n1 : Block 24 279 1 :=
  after_row 279 23 (by decide) s24a279u0

theorem s24a280u0 : After 24 280 0 23 :=
  after_end 280 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a280u0)

theorem row24a280n1 : Block 24 280 1 :=
  after_row 280 23 (by decide) s24a280u0

theorem row24a279n2 : Block 24 279 2 :=
  @merge 24 279 1 1 row24a279n1 row24a280n1

theorem row24a277n4 : Block 24 277 4 :=
  @merge 24 277 2 2 row24a277n2 row24a279n2

theorem s24a281u0 : After 24 281 0 23 :=
  after_end 281 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a281u0)

theorem row24a281n1 : Block 24 281 1 :=
  after_row 281 23 (by decide) s24a281u0

theorem s24a282u0 : After 24 282 0 23 :=
  after_end 282 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a282u0)

theorem row24a282n1 : Block 24 282 1 :=
  after_row 282 23 (by decide) s24a282u0

theorem row24a281n2 : Block 24 281 2 :=
  @merge 24 281 1 1 row24a281n1 row24a282n1

theorem s24a283u0 : After 24 283 0 23 :=
  after_end 283 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a283u0)

theorem row24a283n1 : Block 24 283 1 :=
  after_row 283 23 (by decide) s24a283u0

theorem s24a284u0 : After 24 284 0 23 :=
  after_end 284 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a284u0)

theorem row24a284n1 : Block 24 284 1 :=
  after_row 284 23 (by decide) s24a284u0

theorem row24a283n2 : Block 24 283 2 :=
  @merge 24 283 1 1 row24a283n1 row24a284n1

theorem row24a281n4 : Block 24 281 4 :=
  @merge 24 281 2 2 row24a281n2 row24a283n2

theorem row24a277n8 : Block 24 277 8 :=
  @merge 24 277 4 4 row24a277n4 row24a281n4

theorem s24a285u0 : After 24 285 0 23 :=
  after_end 285 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a285u0)

theorem row24a285n1 : Block 24 285 1 :=
  after_row 285 23 (by decide) s24a285u0

theorem s24a286u0 : After 24 286 0 23 :=
  after_end 286 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a286u0)

theorem row24a286n1 : Block 24 286 1 :=
  after_row 286 23 (by decide) s24a286u0

theorem row24a285n2 : Block 24 285 2 :=
  @merge 24 285 1 1 row24a285n1 row24a286n1

theorem s24a287u0 : After 24 287 0 23 :=
  after_end 287 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a287u0)

theorem row24a287n1 : Block 24 287 1 :=
  after_row 287 23 (by decide) s24a287u0

theorem s24a288u0 : After 24 288 0 23 :=
  after_end 288 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a288u0)

theorem row24a288n1 : Block 24 288 1 :=
  after_row 288 23 (by decide) s24a288u0

theorem row24a287n2 : Block 24 287 2 :=
  @merge 24 287 1 1 row24a287n1 row24a288n1

theorem row24a285n4 : Block 24 285 4 :=
  @merge 24 285 2 2 row24a285n2 row24a287n2

theorem s24a289u0 : After 24 289 0 23 :=
  after_end 289 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a289u0)

theorem row24a289n1 : Block 24 289 1 :=
  after_row 289 23 (by decide) s24a289u0

theorem s24a290u0 : After 24 290 0 23 :=
  after_end 290 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a290u0)

theorem row24a290n1 : Block 24 290 1 :=
  after_row 290 23 (by decide) s24a290u0

theorem row24a289n2 : Block 24 289 2 :=
  @merge 24 289 1 1 row24a289n1 row24a290n1

theorem s24a291u0 : After 24 291 0 23 :=
  after_end 291 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a291u0)

theorem row24a291n1 : Block 24 291 1 :=
  after_row 291 23 (by decide) s24a291u0

theorem s24a292u0 : After 24 292 0 23 :=
  after_end 292 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a292u0)

theorem row24a292n1 : Block 24 292 1 :=
  after_row 292 23 (by decide) s24a292u0

theorem row24a291n2 : Block 24 291 2 :=
  @merge 24 291 1 1 row24a291n1 row24a292n1

theorem row24a289n4 : Block 24 289 4 :=
  @merge 24 289 2 2 row24a289n2 row24a291n2

theorem row24a285n8 : Block 24 285 8 :=
  @merge 24 285 4 4 row24a285n4 row24a289n4

theorem row24a277n16 : Block 24 277 16 :=
  @merge 24 277 8 8 row24a277n8 row24a285n8

theorem s24a293u0 : After 24 293 0 23 :=
  after_end 293 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a293u0)

theorem row24a293n1 : Block 24 293 1 :=
  after_row 293 23 (by decide) s24a293u0

theorem s24a294u0 : After 24 294 0 23 :=
  after_end 294 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a294u0)

theorem row24a294n1 : Block 24 294 1 :=
  after_row 294 23 (by decide) s24a294u0

theorem row24a293n2 : Block 24 293 2 :=
  @merge 24 293 1 1 row24a293n1 row24a294n1

theorem s24a295u0 : After 24 295 0 23 :=
  after_end 295 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a295u0)

theorem row24a295n1 : Block 24 295 1 :=
  after_row 295 23 (by decide) s24a295u0

theorem s24a296u0 : After 24 296 0 23 :=
  after_end 296 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a296u0)

theorem row24a296n1 : Block 24 296 1 :=
  after_row 296 23 (by decide) s24a296u0

theorem row24a295n2 : Block 24 295 2 :=
  @merge 24 295 1 1 row24a295n1 row24a296n1

theorem row24a293n4 : Block 24 293 4 :=
  @merge 24 293 2 2 row24a293n2 row24a295n2

theorem s24a297u0 : After 24 297 0 23 :=
  after_end 297 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a297u0)

theorem row24a297n1 : Block 24 297 1 :=
  after_row 297 23 (by decide) s24a297u0

theorem s24a298u0 : After 24 298 0 23 :=
  after_end 298 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a298u0)

theorem row24a298n1 : Block 24 298 1 :=
  after_row 298 23 (by decide) s24a298u0

theorem row24a297n2 : Block 24 297 2 :=
  @merge 24 297 1 1 row24a297n1 row24a298n1

theorem s24a299u0 : After 24 299 0 23 :=
  after_end 299 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a299u0)

theorem row24a299n1 : Block 24 299 1 :=
  after_row 299 23 (by decide) s24a299u0

theorem s24a300u0 : After 24 300 0 23 :=
  after_end 300 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a300u0)

theorem row24a300n1 : Block 24 300 1 :=
  after_row 300 23 (by decide) s24a300u0

theorem row24a299n2 : Block 24 299 2 :=
  @merge 24 299 1 1 row24a299n1 row24a300n1

theorem row24a297n4 : Block 24 297 4 :=
  @merge 24 297 2 2 row24a297n2 row24a299n2

theorem row24a293n8 : Block 24 293 8 :=
  @merge 24 293 4 4 row24a293n4 row24a297n4

theorem s24a301u0 : After 24 301 0 23 :=
  after_end 301 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a301u0)

theorem row24a301n1 : Block 24 301 1 :=
  after_row 301 23 (by decide) s24a301u0

theorem s24a302u0 : After 24 302 0 23 :=
  after_end 302 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a302u0)

theorem row24a302n1 : Block 24 302 1 :=
  after_row 302 23 (by decide) s24a302u0

theorem row24a301n2 : Block 24 301 2 :=
  @merge 24 301 1 1 row24a301n1 row24a302n1

theorem s24a303u0 : After 24 303 0 23 :=
  after_end 303 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a303u0)

theorem row24a303n1 : Block 24 303 1 :=
  after_row 303 23 (by decide) s24a303u0

theorem s24a304u0 : After 24 304 0 23 :=
  after_end 304 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a304u0)

theorem row24a304n1 : Block 24 304 1 :=
  after_row 304 23 (by decide) s24a304u0

theorem row24a303n2 : Block 24 303 2 :=
  @merge 24 303 1 1 row24a303n1 row24a304n1

theorem row24a301n4 : Block 24 301 4 :=
  @merge 24 301 2 2 row24a301n2 row24a303n2

theorem s24a305u0 : After 24 305 0 23 :=
  after_end 305 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a305u0)

theorem row24a305n1 : Block 24 305 1 :=
  after_row 305 23 (by decide) s24a305u0

theorem s24a306u0 : After 24 306 0 23 :=
  after_end 306 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a306u0)

theorem row24a306n1 : Block 24 306 1 :=
  after_row 306 23 (by decide) s24a306u0

theorem row24a305n2 : Block 24 305 2 :=
  @merge 24 305 1 1 row24a305n1 row24a306n1

theorem s24a307u0 : After 24 307 0 23 :=
  after_end 307 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a307u0)

theorem row24a307n1 : Block 24 307 1 :=
  after_row 307 23 (by decide) s24a307u0

theorem s24a308u0 : After 24 308 0 23 :=
  after_end 308 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a308u0)

theorem row24a308n1 : Block 24 308 1 :=
  after_row 308 23 (by decide) s24a308u0

theorem s24a309u0 : After 24 309 0 23 :=
  after_end 309 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a309u0)

theorem row24a309n1 : Block 24 309 1 :=
  after_row 309 23 (by decide) s24a309u0

theorem row24a308n2 : Block 24 308 2 :=
  @merge 24 308 1 1 row24a308n1 row24a309n1

theorem row24a307n3 : Block 24 307 3 :=
  @merge 24 307 1 2 row24a307n1 row24a308n2

theorem row24a305n5 : Block 24 305 5 :=
  @merge 24 305 2 3 row24a305n2 row24a307n3

theorem row24a301n9 : Block 24 301 9 :=
  @merge 24 301 4 5 row24a301n4 row24a305n5

theorem row24a293n17 : Block 24 293 17 :=
  @merge 24 293 8 9 row24a293n8 row24a301n9

theorem row24a277n33 : Block 24 277 33 :=
  @merge 24 277 16 17 row24a277n16 row24a293n17

theorem row24a245n65 : Block 24 245 65 :=
  @merge 24 245 32 33 row24a245n32 row24a277n33

theorem s24a310u0 : After 24 310 0 23 :=
  after_end 310 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a310u0)

theorem row24a310n1 : Block 24 310 1 :=
  after_row 310 23 (by decide) s24a310u0

theorem s24a311u0 : After 24 311 0 23 :=
  after_end 311 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a311u0)

theorem row24a311n1 : Block 24 311 1 :=
  after_row 311 23 (by decide) s24a311u0

theorem s24a312u0 : After 24 312 0 23 :=
  after_end 312 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a312u0)

theorem row24a312n1 : Block 24 312 1 :=
  after_row 312 23 (by decide) s24a312u0

theorem row24a311n2 : Block 24 311 2 :=
  @merge 24 311 1 1 row24a311n1 row24a312n1

theorem row24a310n3 : Block 24 310 3 :=
  @merge 24 310 1 2 row24a310n1 row24a311n2

theorem s24a313u0 : After 24 313 0 23 :=
  after_end 313 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a313u0)

theorem row24a313n1 : Block 24 313 1 :=
  after_row 313 23 (by decide) s24a313u0

theorem s24a314u0 : After 24 314 0 23 :=
  after_end 314 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a314u0)

theorem row24a314n1 : Block 24 314 1 :=
  after_row 314 23 (by decide) s24a314u0

theorem s24a315u0 : After 24 315 0 23 :=
  after_end 315 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a315u0)

theorem row24a315n1 : Block 24 315 1 :=
  after_row 315 23 (by decide) s24a315u0

theorem row24a314n2 : Block 24 314 2 :=
  @merge 24 314 1 1 row24a314n1 row24a315n1

theorem row24a313n3 : Block 24 313 3 :=
  @merge 24 313 1 2 row24a313n1 row24a314n2

theorem row24a310n6 : Block 24 310 6 :=
  @merge 24 310 3 3 row24a310n3 row24a313n3

theorem s24a316u0 : After 24 316 0 23 :=
  after_end 316 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a316u0)

theorem row24a316n1 : Block 24 316 1 :=
  after_row 316 23 (by decide) s24a316u0

theorem s24a317u0 : After 24 317 0 23 :=
  after_end 317 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a317u0)

theorem row24a317n1 : Block 24 317 1 :=
  after_row 317 23 (by decide) s24a317u0

theorem s24a318u0 : After 24 318 0 23 :=
  after_end 318 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a318u0)

theorem row24a318n1 : Block 24 318 1 :=
  after_row 318 23 (by decide) s24a318u0

theorem row24a317n2 : Block 24 317 2 :=
  @merge 24 317 1 1 row24a317n1 row24a318n1

theorem row24a316n3 : Block 24 316 3 :=
  @merge 24 316 1 2 row24a316n1 row24a317n2

theorem s24a319u0 : After 24 319 0 23 :=
  after_end 319 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a319u0)

theorem row24a319n1 : Block 24 319 1 :=
  after_row 319 23 (by decide) s24a319u0

theorem s24a320u0 : After 24 320 0 23 :=
  after_end 320 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a320u0)

theorem row24a320n1 : Block 24 320 1 :=
  after_row 320 23 (by decide) s24a320u0

theorem row24a319n2 : Block 24 319 2 :=
  @merge 24 319 1 1 row24a319n1 row24a320n1

theorem s24a321u0 : After 24 321 0 23 :=
  after_end 321 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a321u0)

theorem row24a321n1 : Block 24 321 1 :=
  after_row 321 23 (by decide) s24a321u0

theorem s24a322u0 : After 24 322 0 23 :=
  after_end 322 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a322u0)

theorem row24a322n1 : Block 24 322 1 :=
  after_row 322 23 (by decide) s24a322u0

theorem row24a321n2 : Block 24 321 2 :=
  @merge 24 321 1 1 row24a321n1 row24a322n1

theorem row24a319n4 : Block 24 319 4 :=
  @merge 24 319 2 2 row24a319n2 row24a321n2

theorem row24a316n7 : Block 24 316 7 :=
  @merge 24 316 3 4 row24a316n3 row24a319n4

theorem row24a310n13 : Block 24 310 13 :=
  @merge 24 310 6 7 row24a310n6 row24a316n7

theorem s24a323u0 : After 24 323 0 23 :=
  after_end 323 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a323u0)

theorem row24a323n1 : Block 24 323 1 :=
  after_row 323 23 (by decide) s24a323u0

theorem s24a324u0 : After 24 324 0 23 :=
  after_end 324 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a324u0)

theorem row24a324n1 : Block 24 324 1 :=
  after_row 324 23 (by decide) s24a324u0

theorem s24a325u0 : After 24 325 0 23 :=
  after_end 325 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a325u0)

theorem row24a325n1 : Block 24 325 1 :=
  after_row 325 23 (by decide) s24a325u0

theorem row24a324n2 : Block 24 324 2 :=
  @merge 24 324 1 1 row24a324n1 row24a325n1

theorem row24a323n3 : Block 24 323 3 :=
  @merge 24 323 1 2 row24a323n1 row24a324n2

theorem s24a326u0 : After 24 326 0 23 :=
  after_end 326 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a326u0)

theorem row24a326n1 : Block 24 326 1 :=
  after_row 326 23 (by decide) s24a326u0

theorem s24a327u0 : After 24 327 0 23 :=
  after_end 327 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a327u0)

theorem row24a327n1 : Block 24 327 1 :=
  after_row 327 23 (by decide) s24a327u0

theorem row24a326n2 : Block 24 326 2 :=
  @merge 24 326 1 1 row24a326n1 row24a327n1

theorem s24a328u0 : After 24 328 0 23 :=
  after_end 328 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a328u0)

theorem row24a328n1 : Block 24 328 1 :=
  after_row 328 23 (by decide) s24a328u0

theorem s24a329u0 : After 24 329 0 23 :=
  after_end 329 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a329u0)

theorem row24a329n1 : Block 24 329 1 :=
  after_row 329 23 (by decide) s24a329u0

theorem row24a328n2 : Block 24 328 2 :=
  @merge 24 328 1 1 row24a328n1 row24a329n1

theorem row24a326n4 : Block 24 326 4 :=
  @merge 24 326 2 2 row24a326n2 row24a328n2

theorem row24a323n7 : Block 24 323 7 :=
  @merge 24 323 3 4 row24a323n3 row24a326n4

theorem s24a330u0 : After 24 330 0 23 :=
  after_end 330 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a330u0)

theorem row24a330n1 : Block 24 330 1 :=
  after_row 330 23 (by decide) s24a330u0

theorem s24a331u0 : After 24 331 0 23 :=
  after_end 331 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a331u0)

theorem row24a331n1 : Block 24 331 1 :=
  after_row 331 23 (by decide) s24a331u0

theorem s24a332u0 : After 24 332 0 23 :=
  after_end 332 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a332u0)

theorem row24a332n1 : Block 24 332 1 :=
  after_row 332 23 (by decide) s24a332u0

theorem row24a331n2 : Block 24 331 2 :=
  @merge 24 331 1 1 row24a331n1 row24a332n1

theorem row24a330n3 : Block 24 330 3 :=
  @merge 24 330 1 2 row24a330n1 row24a331n2

theorem s24a333u0 : After 24 333 0 23 :=
  after_end 333 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a333u0)

theorem row24a333n1 : Block 24 333 1 :=
  after_row 333 23 (by decide) s24a333u0

theorem s24a334u0 : After 24 334 0 23 :=
  after_end 334 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a334u0)

theorem row24a334n1 : Block 24 334 1 :=
  after_row 334 23 (by decide) s24a334u0

theorem row24a333n2 : Block 24 333 2 :=
  @merge 24 333 1 1 row24a333n1 row24a334n1

theorem s24a335u0 : After 24 335 0 23 :=
  after_end 335 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a335u0)

theorem row24a335n1 : Block 24 335 1 :=
  after_row 335 23 (by decide) s24a335u0

theorem s24a336u0 : After 24 336 0 23 :=
  after_end 336 0 23 (by decide) (by decide) (Light.liftFew Light.cs24a336u0)

theorem row24a336n1 : Block 24 336 1 :=
  after_row 336 23 (by decide) s24a336u0

theorem row24a335n2 : Block 24 335 2 :=
  @merge 24 335 1 1 row24a335n1 row24a336n1

theorem row24a333n4 : Block 24 333 4 :=
  @merge 24 333 2 2 row24a333n2 row24a335n2

theorem row24a330n7 : Block 24 330 7 :=
  @merge 24 330 3 4 row24a330n3 row24a333n4

theorem row24a323n14 : Block 24 323 14 :=
  @merge 24 323 7 7 row24a323n7 row24a330n7

theorem row24a310n27 : Block 24 310 27 :=
  @merge 24 310 13 14 row24a310n13 row24a323n14

theorem row24a50n130 : Block 24 50 130 :=
  @merge 24 50 65 65 row24a50n65 row24a115n65

theorem row24a245n92 : Block 24 245 92 :=
  @merge 24 245 65 27 row24a245n65 row24a310n27

theorem row24a180n157 : Block 24 180 157 :=
  @merge 24 180 65 92 row24a180n65 row24a245n92

theorem row24a50n287 : Block 24 50 287 :=
  @merge 24 50 130 157 row24a50n130 row24a180n157

end PathPeriods.SearchBatch
