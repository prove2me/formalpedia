-- Prove2me | Theorems.hex_dd.hex_06.Thm_GlobalTheory_HaarFinVol_ent_mul
-- name    : GlobalTheory.HaarFinVol.ent_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:52:17.035202+00:00
-- url     : https://prove2.me/theorems/dd065ac0-538b-5d1a-9a4a-779951de018d
-- title:
--   Haar Fin Vol: ent mul
-- statement:
--   The Haar Fin Vol construction uses the ent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop.lean#L45-L50

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.HaarFinVol
open GlobalTheory.FlagMeas
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.HaarFinVol.ent_mul (x y : GL (Fin j) (Cinf E)) : ent E j (x * y) = ent E j x * ent E j y := by sorry
