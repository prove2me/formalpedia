-- Prove2me | Theorems.hex_e7.hex_6b.Thm_GlobalTheory_HTW_RecS_Model_latId_onto
-- name    : GlobalTheory.HTW.RecS.Model.latId_onto
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:21:40.556487+00:00
-- url     : https://prove2.me/theorems/e76b2b53-4a64-5efc-8894-116d5f001566
-- title:
--   Model: lat Id onto
-- statement:
--   The Model construction uses the lat Id onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousTwistedDualRhoO.lean#L72-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousTwistedDualRhoO.lean#L72-L72

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_5e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMemJumpTypeTwo
import Definitions.hex_0d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodCoefficientRingIntegersPadicFiniteExtension
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS GlobalTheory.HTW.RecS.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW.Rec GlobalTheory.HTW.RecS
variable {l : ℕ} [Fact l.Prime] {K LL : FinExt l} {k : ℕ}

theorem GlobalTheory.HTW.RecS.Model.latId_onto (T : Lat K LL) : (latId T).Onto := by sorry
