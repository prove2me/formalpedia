-- Prove2me | Theorems.hex_e4.hex_c3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_cA_inclR
-- name    : GlobalTheory.ThK.UnipDom.CoSkew.cA_inclR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:33:50.076626+00:00
-- url     : https://prove2.me/theorems/e4c3d758-562f-5510-a87f-4d96641a2f3b
-- title:
--   Co Skew: c A incl R
-- statement:
--   The Co Skew construction uses the c A incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L13-L14

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.CoSkew.cA_inclR (σ : E →ₐ[F] E) (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (AF F) (σ e) := by sorry
