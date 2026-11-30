-- Prove2me | Theorems.hex_f4.hex_45.Thm_PI_RepsIndep_Tr_gmap_smul
-- name    : PI.RepsIndep.Tr.gmap_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:48:21.656956+00:00
-- url     : https://prove2.me/theorems/f445e491-14b6-5d86-84f8-8e3ad2a97940
-- title:
--   Tr: gmap smul
-- statement:
--   The Tr construction uses the gmap smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L59-L62

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.RepsIndep.Tr.gmap_smul (γ : S.V ≃ₗ[E] S.V) (I : Ideal (𝓞 E)) (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap γ (I • L) = I • Formalism.HermitianLatticesTheory.gmap γ L := by sorry
