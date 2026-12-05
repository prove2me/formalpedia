-- Prove2me | Theorems.hex_f9.hex_65.Thm_GlobalTheory_RealWeilF_CMChart_tensor_span
-- name    : GlobalTheory.RealWeilF.CMChart.tensor_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:44:55.09129+00:00
-- url     : https://prove2.me/theorems/f9659f25-a88e-5050-8e62-b9e507ec1132
-- title:
--   CMChart: tensor span
-- statement:
--   The CMChart construction uses the tensor span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBase.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBase.lean#L62-L73

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBase
import Theorems.hex_61.hex_95.Thm_GlobalTheory_FockCompare_RealChart_tensor_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.CMChart
open Formalism.L2.Fam.ThC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealWeilF.CMChart.tensor_span {M : Type} [AddCommGroup M] [Module F M] (δ : E)
    (h : ∀ x : E, ∃ u v : F, u • (1 : E) + v • δ = x) (a : M ⊗[F] E) :
    ∃ a₀ a₁ : M, a = a₀ ⊗ₜ[F] (1 : E) + a₁ ⊗ₜ[F] δ := by sorry
