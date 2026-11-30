-- Prove2me | Theorems.hex_dd.hex_b9.Thm_GlobalTheory_KZ_GalCont_cyc_sub_one_mem
-- name    : GlobalTheory.KZ.GalCont.cyc_sub_one_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:00.926458+00:00
-- url     : https://prove2.me/theorems/ddb9fbc4-cda7-4e23-983b-0d2e3e954af4
-- title:
--   Gal Cont: cyc sub one mem
-- statement:
--   The Gal Cont construction uses the cyc sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KmapSubMemOfASet.lean#L126-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KmapSubMemOfASet.lean#L126-L146

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.GalCont.cyc_sub_one_mem [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (n : ℕ) :
    ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) →
      ((cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) - 1) ∈ (idl l) ^ n := by sorry
