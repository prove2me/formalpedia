-- Prove2me | Theorems.hex_ec.hex_0f.Thm_P2M_GlobalTheory_K4_rowSection_e__e78fb2dc583d
-- name    : P2M_GlobalTheory_K4_rowSection_e__e78fb2dc583d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:39:38.714995+00:00
-- url     : https://prove2.me/theorems/ec0f9400-1f8f-52ab-8a8b-de1c08134108
-- title:
--   P2 M Global Theory K4 row Section e  e78fb2dc583d: P2 M Global Theory K4 row Section e  e78fb2dc583d
-- statement:
--   The P2 M Global Theory K4 row Section e  e78fb2dc583d construction uses the P2 M Global Theory K4 row Section e  e78fb2dc583d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftSLMapMulInvMem.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/LiftSLMapMulInvMem.lean#L82-L83

import Mathlib
import Definitions.hex_46.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSL
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem P2M_GlobalTheory_K4_rowSection_e__e78fb2dc583d (l : ℕ) [Fact l.Prime] (u : Fin 2 → ℤ_[l]) : (![1, 0] : Fin 2 → ℤ_[l]) ⬝ᵥ u = u 0 := by sorry

alias «GlobalTheory».«K4».«rowSection_e₁» := P2M_GlobalTheory_K4_rowSection_e__e78fb2dc583d
