-- Prove2me | Theorems.hex_ec.hex_ff.Thm_GlobalTheory_PlaneSU_planeFacts_mulVec_apply
-- name    : GlobalTheory.PlaneSU.planeFacts_mulVec_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:10.576766+00:00
-- url     : https://prove2.me/theorems/ecffc188-0b9e-51ae-a210-e170a56053d2
-- title:
--   Plane SU: plane Facts mul Vec apply
-- statement:
--   The Plane SU construction uses the plane Facts mul Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalAnisotropicPairPlaneMatricesFacts.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthogonalAnisotropicPairPlaneMatricesFacts.lean#L37-L43

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.PlaneSU
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {M : ℕ}

theorem GlobalTheory.PlaneSU.planeFacts_mulVec_apply (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (e₁ e₂ : Fin M → E)
    (v : Fin M → E) (k : Fin 2) :
    ((Formalism.UG.cT (σ : E →+* E) (planeA e₁ e₂) * J) *ᵥ v) k = hE σ J (![e₁, e₂] k) v := by sorry
