-- Prove2me | Theorems.hex_dd.hex_8c.Thm_GroundTheory_ProfCoh_eq_zero_of_coprime_nsmul_of_pow_nsmul
-- name    : GroundTheory.ProfCoh.eq_zero_of_coprime_nsmul_of_pow_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:55:15.38316+00:00
-- url     : https://prove2.me/theorems/dd8cefe9-95b3-5244-a8aa-162f95a26f5d
-- title:
--   Prof Coh: eq zero of coprime nsmul of pow nsmul
-- statement:
--   The Prof Coh construction uses the eq zero of coprime nsmul of pow nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/EqZeroOfCohomologyInflThreeEqZero.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/EqZeroOfCohomologyInflThreeEqZero.lean#L14-L19

import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_9b.hex_bb.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_EqZeroOfCohomologyInflThreeEqZero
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
open CategoryTheory Limits
universe u

theorem GroundTheory.ProfCoh.eq_zero_of_coprime_nsmul_of_pow_nsmul {M : Type*} [AddCommGroup M] {ℓ m j : ℕ}
    (hm : m.Coprime ℓ) {x : M} (h1 : m • x = 0) (h2 : ℓ ^ j • x = 0) : x = 0 := by sorry
