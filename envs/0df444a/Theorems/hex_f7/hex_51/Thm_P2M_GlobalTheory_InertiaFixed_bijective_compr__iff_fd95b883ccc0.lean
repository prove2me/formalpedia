-- Prove2me | Theorems.hex_f7.hex_51.Thm_P2M_GlobalTheory_InertiaFixed_bijective_compr__iff_fd95b883ccc0
-- name    : P2M_GlobalTheory_InertiaFixed_bijective_compr__iff_fd95b883ccc0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:23:11.107072+00:00
-- url     : https://prove2.me/theorems/f7519885-0212-5dd6-9bf9-912cd79abe5d
-- title:
--   P2 M Global Theory Inertia Fixed bijective compr  iff fd95b883ccc0: P2 M Global Theory Inertia Fixed bijective compr  iff fd95b883ccc0
-- statement:
--   The P2 M Global Theory Inertia Fixed bijective compr  iff fd95b883ccc0 construction uses the P2 M Global Theory Inertia Fixed bijective compr  iff fd95b883ccc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductFixedSubmoduleRestrictDual.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductFixedSubmoduleRestrictDual.lean#L141-L144

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedH1CardInvariantsStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_79.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardKerMulCardEq
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductFixedSubmoduleRestrictDual
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertiaFixed
open ReciprocityTheory.Gal

theorem P2M_GlobalTheory_InertiaFixed_bijective_compr__iff_fd95b883ccc0 {R A B C : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (b : A →ₗ[R] B →ₗ[R] C)
    (j : C ≃ₗ[R] R) : Function.Bijective (b.compr₂ j.toLinearMap) ↔ Function.Bijective b := by sorry

alias «GlobalTheory».«InertiaFixed».«bijective_compr₂_iff» := P2M_GlobalTheory_InertiaFixed_bijective_compr__iff_fd95b883ccc0
