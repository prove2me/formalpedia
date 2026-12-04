-- Prove2me | Theorems.hex_f4.hex_d0.Thm_GroundTheory_ProfCoh_isIntegral_integer_iff_placesOver
-- name    : GroundTheory.ProfCoh.isIntegral_integer_iff_placesOver
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:41.227647+00:00
-- url     : https://prove2.me/theorems/f4d08946-dfdd-58f3-b165-b4afdc137190
-- title:
--   Prof Coh: is Integral integer iff places Over
-- statement:
--   The Prof Coh construction uses the is Integral integer iff places Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L341-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L341-L366

import Mathlib
import Definitions.hex_db.hex_c6.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SDivisor
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_19.hex_73.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SInvariantToInvariantsEqZeroIff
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field E]
  [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
variable (S : Set (HeightOneSpectrum (𝓞 F)))

theorem GroundTheory.ProfCoh.isIntegral_integer_iff_placesOver (x : E) :
    IsIntegral (S.integer F) x ↔
      IsIntegral ((placesOver S : Set (HeightOneSpectrum (𝓞 L))).integer L) x := by sorry
