-- Prove2me | Theorems.hex_e4.hex_16.Thm_GroundTheory_ProfCoh_mul_pow_dvd_of_dvd_of_pow_add_dvd
-- name    : GroundTheory.ProfCoh.mul_pow_dvd_of_dvd_of_pow_add_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:58.178437+00:00
-- url     : https://prove2.me/theorems/e4163325-9670-501f-b990-3bed31483eee
-- title:
--   Prof Coh: mul pow dvd of dvd of pow add dvd
-- statement:
--   The Prof Coh construction uses the mul pow dvd of dvd of pow add dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L165-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighProcyclic.lean#L165-L181

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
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

theorem GroundTheory.ProfCoh.mul_pow_dvd_of_dvd_of_pow_add_dvd {ℓ N L e : ℕ} (hℓ : ℓ.Prime) (hN : 0 < N) (h1 : N ∣ L)
    (h2 : ℓ ^ (e + N) ∣ L) : N * ℓ ^ e ∣ L := by sorry
