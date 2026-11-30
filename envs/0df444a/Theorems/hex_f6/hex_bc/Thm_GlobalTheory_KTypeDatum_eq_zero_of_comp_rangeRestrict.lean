-- Prove2me | Theorems.hex_f6.hex_bc.Thm_GlobalTheory_KTypeDatum_eq_zero_of_comp_rangeRestrict
-- name    : GlobalTheory.KTypeDatum.eq_zero_of_comp_rangeRestrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:44.786723+00:00
-- url     : https://prove2.me/theorems/f6bce3c1-690d-5302-866c-3e3adc4be7fe
-- title:
--   KType Datum: eq zero of comp range Restrict
-- statement:
--   The KType Datum construction uses the eq zero of comp range Restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfCompRangeRestrict.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfCompRangeRestrict.lean#L66-L71

import Mathlib
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKTypeDatum
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfCompRangeRestrict
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KTypeTest GlobalTheory.KTypeDatum
open GlobalTheory GlobalTheory.KTypeDatum
variable {G : Type} [Group G] {K : Subgroup G} {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
  [Module ℂ V] {σ : Representation ℂ K U} {ρ : Representation ℂ G V} {e : Module.End ℂ U}

theorem GlobalTheory.KTypeDatum.eq_zero_of_comp_rangeRestrict (he : e * e = e) {f : LinearMap.range e →ₗ[ℂ] V}
    (h0 : f ∘ₗ e.rangeRestrict = 0) : f = 0 := by sorry
