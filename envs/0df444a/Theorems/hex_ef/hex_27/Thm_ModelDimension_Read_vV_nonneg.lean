-- Prove2me | Theorems.hex_ef.hex_27.Thm_ModelDimension_Read_vV_nonneg
-- name    : ModelDimension.Read.vV_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:33:19.196148+00:00
-- url     : https://prove2.me/theorems/ef270c0a-750f-5d76-ad30-df42176d8793
-- title:
--   Read: v V nonneg
-- statement:
--   The Read construction uses the v V nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/AevalRatioForm.lean#L95-L101

import Mathlib
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Definitions.hex_f5.hex_7b.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AevalRatioForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_Reg_ChartInt_vV_nonneg
import Theorems.hex_4c.hex_bf.Thm_GlobalTheory_Reg_Transfer_vV_nonneg
import Theorems.hex_94.hex_20.Thm_GlobalTheory_Reg_TrivBound_vV_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
noncomputable section
open ModelDimension ModelDimension.Read
variable {p : ℕ} [hp : Fact p.Prime]

theorem ModelDimension.Read.vV_nonneg (T : CDVR) (a : T.V) : 0 ≤ vV T.V (algebraMap T.V T.Fr a) := by sorry
