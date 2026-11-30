-- Prove2me | Theorems.hex_fb.hex_36.Thm_GlobalTheory_OrthoCoord_coordB_sum
-- name    : GlobalTheory.OrthoCoord.coordB_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:40.345156+00:00
-- url     : https://prove2.me/theorems/fb367cab-2541-515a-bfed-3fb07aaa6c91
-- title:
--   Ortho Coord: coord B sum
-- statement:
--   The Ortho Coord construction uses the coord B sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthonormalRealBasisComplexCoordinates.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthonormalRealBasisComplexCoordinates.lean#L44-L52

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_43.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalRealBasisComplexCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.OrthoCoord
variable {D : D7}

theorem GlobalTheory.OrthoCoord.coordB_sum (T : Tor D) {a d r : ℕ} (b : Fin r → Matrix (Fin d) (Fin a) D.host.E) (j : Fin r)
    (c : Fin r → ℂ) (v : Fin r → VC D a d) :
    coordB D T b j (∑ k, c k • v k) = ∑ k, c k * coordB D T b j (v k) := by sorry
