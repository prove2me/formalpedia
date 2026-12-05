-- Prove2me | Theorems.hex_ed.hex_9a.Thm_GlobalTheory_ThK_UnipDom_CoSkew_det_ne_zero
-- name    : GlobalTheory.ThK.UnipDom.CoSkew.det_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:40:52.845198+00:00
-- url     : https://prove2.me/theorems/ed9ad1e1-fe58-504a-b1e8-741addcb5263
-- title:
--   Co Skew: det ne zero
-- statement:
--   The Co Skew construction uses the det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L108-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L108-L127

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

theorem GlobalTheory.ThK.UnipDom.CoSkew.det_ne_zero {σ : E →ₐ[F] E} {B : Base F E} {d : ℕ} {W : Spc F E d} {r s : ℕ} (h : W.IsSkew σ B r s) :
    W.J.det ≠ 0 := by sorry
