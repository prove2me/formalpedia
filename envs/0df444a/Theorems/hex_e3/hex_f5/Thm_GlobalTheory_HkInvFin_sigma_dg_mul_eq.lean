-- Prove2me | Theorems.hex_e3.hex_f5.Thm_GlobalTheory_HkInvFin_sigma_dg_mul_eq
-- name    : GlobalTheory.HkInvFin.sigma_dg_mul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:19.593422+00:00
-- url     : https://prove2.me/theorems/e3f552f2-a5a4-5861-a6e7-05f4a65ef95f
-- title:
--   Hk Inv Fin: sigma dg mul eq
-- statement:
--   The Hk Inv Fin construction uses the sigma dg mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerL.lean#L10-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerL.lean#L10-L80

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_28.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
open GlobalTheory GlobalTheory.HkInvFin

theorem GlobalTheory.HkInvFin.sigma_dg_mul_eq : ∀ (N l q : ℕ) (σ γ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ →
    γ ∈ GlobalTheory.Hk.lev N l → ¬ (q : ℤ) ∣ mat γ 1 0 → ∃ j' < q, ∃ γ' ∈ GlobalTheory.Hk.lev N l,
      mat σ * dg q 1 * mat γ = mat γ' * !![(1 : ℤ), (j' : ℤ); 0, (q : ℤ)] := by sorry
