-- Prove2me | Theorems.hex_de.hex_21.Thm_GlobalTheory_ThK_evZero_stepB
-- name    : GlobalTheory.ThK.evZero_stepB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:41:25.678992+00:00
-- url     : https://prove2.me/theorems/de21e59e-d62b-5577-97b9-967d98b31771
-- title:
--   Th K: ev Zero step B
-- statement:
--   The Th K construction uses the ev Zero step B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleDescendsToSmallerGeometry.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleDescendsToSmallerGeometry.lean#L16-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_7e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenThetaTorus
import Definitions.hex_6b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDescendsToSmallerGeometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.LeviEvalZero

theorem GlobalTheory.ThK.evZero_stepB : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∃ ea : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F a (a + b), IsEv B G.M G₁.M 1 H'.ι (iso0 a H') ea := by sorry
