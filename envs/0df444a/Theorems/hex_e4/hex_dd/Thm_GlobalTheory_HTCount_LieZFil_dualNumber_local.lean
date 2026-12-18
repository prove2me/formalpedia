-- Prove2me | Theorems.hex_e4.hex_dd.Thm_GlobalTheory_HTCount_LieZFil_dualNumber_local
-- name    : GlobalTheory.HTCount.LieZFil.dualNumber_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:02:14.163854+00:00
-- url     : https://prove2.me/theorems/e4ddb8ee-24b2-5bdc-a63f-e6d80a480f19
-- title:
--   Lie ZFil: dual Number local
-- statement:
--   The Lie ZFil construction uses the dual Number local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceConstantLiftMemFil.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceConstantLiftMemFil.lean#L73-L81

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_d6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionHodgeSubspaceConstantLiftMemFil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTCount GlobalTheory.HTCount.LieZFil

theorem GlobalTheory.HTCount.LieZFil.dualNumber_local (k : Type) [Field k] : IsLocalRing (DualNumber k) := by sorry
