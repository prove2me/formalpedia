-- Prove2me | Theorems.hex_ea.hex_ca.Thm_UpperTheory_V_X_So_cobPlace
-- name    : UpperTheory.V.X.So.cobPlace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:12.763585+00:00
-- url     : https://prove2.me/theorems/eacab6c3-373a-5a5b-ba3c-3785816f85ad
-- title:
--   So: cob Place
-- statement:
--   The So construction uses the cob Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoCobPlace.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoCobPlace.lean#L7-L30

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ConjStableShaFam
import Definitions.hex_4a.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCobPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
open scoped Pointwise

theorem UpperTheory.V.X.So.cobPlace :
    ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (O : Type) [CommRing O] (θ : G k Ω →* Oˣ) (z : G k Ω → O), Coc θ z → ∀ (v : HeightOneSpectrum (𝓞 k)) (A A' : ValuationSubring Ω), IsPlaceOver A v → IsPlaceOver A' v → CobOn θ z (Dec (F := k) A) → CobOn θ z (Dec (F := k) A') := by sorry
