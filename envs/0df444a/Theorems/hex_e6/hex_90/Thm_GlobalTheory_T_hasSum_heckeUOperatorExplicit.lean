-- Prove2me | Theorems.hex_e6.hex_90.Thm_GlobalTheory_T_hasSum_heckeUOperatorExplicit
-- name    : GlobalTheory.T.hasSum_heckeUOperatorExplicit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:03.747961+00:00
-- url     : https://prove2.me/theorems/e6904ed7-fed7-592a-837c-b5792cc125da
-- title:
--   T: has Sum hecke UOperator Explicit
-- statement:
--   The T construction uses the has Sum hecke UOperator Explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSumHeckeUOperatorExplicitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSumHeckeUOperatorExplicitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeUOperatorExplicit
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_0e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeUOperatorExplicitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasSum_heckeUOperatorExplicit : ∀ (q : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < q → (∀ τ : ℍ, HasSum (fun m => a m • Function.Periodic.qParam 1 τ ^ m) (f τ)) → ∀ τ : ℍ, HasSum (fun m => a (q * m) • Function.Periodic.qParam 1 τ ^ m) (GlobalTheory.Hk.uOp q f τ) := by sorry
