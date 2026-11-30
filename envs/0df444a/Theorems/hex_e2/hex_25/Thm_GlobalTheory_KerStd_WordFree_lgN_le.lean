-- Prove2me | Theorems.hex_e2.hex_25.Thm_GlobalTheory_KerStd_WordFree_lgN_le
-- name    : GlobalTheory.KerStd.WordFree.lgN_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:18:01.861712+00:00
-- url     : https://prove2.me/theorems/e225aa1d-495c-5c41-b3d5-f5870b727e99
-- title:
--   Word Free: lg N le
-- statement:
--   The Word Free construction uses the lg N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WordFreeNumberLeOrbitBound.lean#L90-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WordFreeNumberLeOrbitBound.lean#L90-L105

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}

theorem GlobalTheory.KerStd.WordFree.lgN_le {p x : ℕ} (hp : 1 < p) {y : ℝ} (hy : 1 ≤ y) (hx : (x : ℝ) ≤ y) :
    (lgN p x : ℝ) ≤ Real.logb p y + 1 := by sorry
