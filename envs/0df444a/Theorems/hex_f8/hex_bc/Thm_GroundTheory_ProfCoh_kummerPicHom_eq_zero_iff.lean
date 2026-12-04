-- Prove2me | Theorems.hex_f8.hex_bc.Thm_GroundTheory_ProfCoh_kummerPicHom_eq_zero_iff
-- name    : GroundTheory.ProfCoh.kummerPicHom_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:17.201262+00:00
-- url     : https://prove2.me/theorems/f8bcbc5b-4ba5-5291-8e97-10a6c75a94c4
-- title:
--   Prof Coh: kummer Pic Hom eq zero iff
-- statement:
--   The Prof Coh construction uses the kummer Pic Hom eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L295-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SInvariantToInvariantsEqZeroIff.lean#L295-L313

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
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [IsSepClosed Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
  (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal)
include hnS

theorem GroundTheory.ProfCoh.kummerPicHom_eq_zero_iff (y : cohomology (galRootsOfUnity.{u} F (maxUnramifiedOutside F Ω S) n) 1) :
    kummerPicHom (Ω := Ω) S n y = 0 ↔ ∃ a, kummerSUnitsHom (Ω := Ω) S n hnS a = y := by sorry
