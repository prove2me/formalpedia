-- Prove2me | Theorems.hex_f8.hex_11.Thm_GlobalTheory_NonDomVanish_weylTwoBlockMatrix_mul_weylTwoBlockMatrixInv
-- name    : GlobalTheory.NonDomVanish.weylTwoBlockMatrix_mul_weylTwoBlockMatrixInv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:36.415793+00:00
-- url     : https://prove2.me/theorems/f811f5e5-73c8-5bf7-a643-000fe96f83ee
-- title:
--   Non Dom Vanish: weyl Two Block Matrix mul weyl Two Block Matrix Inv
-- statement:
--   The Non Dom Vanish construction uses the weyl Two Block Matrix mul weyl Two Block Matrix Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L61-L71

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {S : Type} [CommRing S]

theorem GlobalTheory.NonDomVanish.weylTwoBlockMatrix_mul_weylTwoBlockMatrixInv (a b : n) (hab : a ≠ b) (y : S) : weylTwoBlockMatrix a b y * weylTwoBlockMatrixInv a b y = 1 := by sorry
