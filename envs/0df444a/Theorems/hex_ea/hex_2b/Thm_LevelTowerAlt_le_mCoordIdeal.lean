-- Prove2me | Theorems.hex_ea.hex_2b.Thm_LevelTowerAlt_le_mCoordIdeal
-- name    : LevelTowerAlt.le_mCoordIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:10.699993+00:00
-- url     : https://prove2.me/theorems/ea2b2fee-c092-5e93-8746-3bd1a96bc880
-- title:
--   Level Tower Alt: le m Coord Ideal
-- statement:
--   The Level Tower Alt construction uses the le m Coord Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AevalZeroOfMem.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AevalZeroOfMem.lean#L48-L53

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_d0.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideRest
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem LevelTowerAlt.le_mCoordIdeal {Ω : Type} [Field Ω] {P : Ideal (MRing J)} (hP : IsMultiHomogIdeal P) {w : (Σ k, J k) → Ω}
    (h : ∀ g ∈ P, aeval w g = 0) : P ≤ mCoordIdeal w := by sorry
