-- Prove2me | Theorems.hex_fb.hex_0b.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeMono
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeMono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:21:49.809972+00:00
-- url     : https://prove2.me/theorems/fb0b7428-6551-4a2f-af57-458cc9b51e22
-- title:
--   Torsion Bound Cyclotomic: free Mono
-- statement:
--   The Torsion Bound Cyclotomic construction uses the free Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/H2KilledByTateDuality.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/H2KilledByTateDuality.lean#L53-L60

import Definitions.hex_e3.hex_99.Def_Formalism_WachLatticeTwists_HodgeTateChains_H2KilledByTateDuality
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeMono {ℓ : ℕ} [Fact ℓ.Prime] {H0 H1 : Type} [AddCommGroup H0] [Module ℤ_[ℓ] H0]
    [AddCommGroup H1] [Module ℤ_[ℓ] H1] (cup : H0 →ₗ[ℤ_[ℓ]] H1) (al al' : ℕ) (h : al ≤ al')
    (hF : FreeIn ℓ cup al) : FreeIn ℓ cup al' := by sorry
