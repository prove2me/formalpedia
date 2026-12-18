-- Prove2me | Theorems.hex_db.hex_75.Thm_GlobalTheory_RingChain_Exist_exists_j_rho
-- name    : GlobalTheory.RingChain.Exist.exists_j_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:54:43.254485+00:00
-- url     : https://prove2.me/theorems/db753c16-a64c-59e0-8677-d5721d7d097b
-- title:
--   Exist: exists j rho
-- statement:
--   The Exist construction uses the exists j rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainExists.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainExists.lean#L67-L93

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneSmulMemBase
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Definitions.hex_fa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusSemilinearCompatibleStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TeichmullerExtensionOfScalarsStatement
import Definitions.hex_ee.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReductionStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeNakayamaApproximationStatement
import Definitions.hex_b0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainExists
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.Exist
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
variable {A R : Type} [CommRing A] [CommRing R] {σ : A →+* R} {M N M' N' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

theorem GlobalTheory.RingChain.Exist.exists_j_rho {X P Ω : Type} [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P] [AddCommGroup Ω]
    [Module R Ω] (H B : Submodule R X) (al : P →ₗ[R] X) (hr : LinearMap.range al ≤ H) (pr : H →ₗ[R] Ω)
    (hs : Function.Surjective pr) (hk : ∀ x : H, pr x = 0 ↔ (x : X) ∈ LinearMap.range al) :
    ∃ (j : P →ₗ[R] Qt H B) (ρ : Ω →ₗ[R] Qt H B ⧸ LinearMap.range j),
      (∀ y, j y = Submodule.Quotient.mk ⟨al y, hr ⟨y, rfl⟩⟩) ∧
      (∀ x, ρ (pr x) = Submodule.Quotient.mk (Submodule.Quotient.mk x)) ∧
      ∀ x x' : H, (Submodule.Quotient.mk (Submodule.Quotient.mk x) : Qt H B ⧸ LinearMap.range j) =
        Submodule.Quotient.mk (Submodule.Quotient.mk x') ↔ (x' : X) - x ∈ B ⊔ LinearMap.range al := by sorry
