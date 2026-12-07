-- Prove2me | Theorems.hex_f4.hex_3f.Thm_GlobalTheory_ThetaOfSmF_continuous_theta_infPartF
-- name    : GlobalTheory.ThetaOfSmF.continuous_theta_infPartF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:13.475265+00:00
-- url     : https://prove2.me/theorems/f43fc26f-6a74-51bc-b5d8-728946efe7b3
-- title:
--   Theta Of Sm F: continuous theta inf Part F
-- statement:
--   The Theta Of Sm F construction uses the continuous theta inf Part F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunOfSmoothRealHeisenbergLevel.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunOfSmoothRealHeisenbergLevel.lean#L16-L33

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCMStatement
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtZeroHeisenbergCMRealLineTheta
import Definitions.hex_6e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOfSmoothRealHeisenbergLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaOfSmF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaOfSmF.continuous_theta_infPartF {τ : E →+* ℂ} {θ : Ainf F ⊗[F] E →+* ℂ} (hθ : IsInfEmbF τ θ) :
    Continuous fun z : AEF F E => θ (infPartF F E z) := by sorry
