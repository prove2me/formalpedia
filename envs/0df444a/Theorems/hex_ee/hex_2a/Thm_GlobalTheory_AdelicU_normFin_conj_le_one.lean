-- Prove2me | Theorems.hex_ee.hex_2a.Thm_GlobalTheory_AdelicU_normFin_conj_le_one
-- name    : GlobalTheory.AdelicU.normFin_conj_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:38.712149+00:00
-- url     : https://prove2.me/theorems/ee2aa334-56eb-5786-bb6c-d9fa196f537e
-- title:
--   Adelic U: norm Fin conj le one
-- statement:
--   The Adelic U construction uses the norm Fin conj le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L415-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HermitianSpaceBaseLatticeEqFrameLattice.lean#L415-L426

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}

theorem GlobalTheory.AdelicU.normFin_conj_le_one {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
    (ha : IsLatticeFrame L a) {v : HeightOneSpectrum (𝓞 F)} {k : GLoc σ J v} (hk : k ∈ stabLoc σ J L v) :
    normFin F v ((bc (compFin F E v) a)⁻¹ * matHom _ σ J k * bc (compFin F E v) a).1 ≤ 1 := by sorry
