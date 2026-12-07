-- Prove2me | Theorems.hex_ed.hex_27.Thm_GroundTheory_ProfCoh_exists_modulus_congruenceSubgroup_le
-- name    : GroundTheory.ProfCoh.exists_modulus_congruenceSubgroup_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:12.365644+00:00
-- url     : https://prove2.me/theorems/ed276e03-bfa4-5ace-b740-2143e72640eb
-- title:
--   Prof Coh: exists modulus congruence Subgroup le
-- statement:
--   The Prof Coh construction uses the exists modulus congruence Subgroup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSUnram.lean#L92-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSUnram.lean#L92-L130

import Mathlib
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.SemiLocal Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.ProfCoh.exists_modulus_congruenceSubgroup_le (hS : S.Finite) {n : ℕ} (hn : n ≠ 0) :
    ∃ 𝔪 : Modulus K, (∀ v ∉ S, 𝔪.exponent v = 0) ∧
      𝔪.congruenceSubgroup ≤ (powMonoidHom n : IdeleGroup K →* IdeleGroup K).range ⊔ unitsOutsidePos S := by sorry
