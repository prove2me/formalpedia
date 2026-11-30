-- Prove2me | Theorems.hex_f3.hex_15.Thm_Formalism_MainNotions_G_LatticeSystems_mna_finite_of
-- name    : Formalism.MainNotions.G.LatticeSystems.mna_finite_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:08.21615+00:00
-- url     : https://prove2.me/theorems/f3152ba9-b305-5b7e-b034-35e5917fff48
-- title:
--   Lattice Systems: mna finite of
-- statement:
--   The Lattice Systems construction uses the mna finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2318-L2340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2318-L2340

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.mna_finite_of (G : GAtP p) (hH : RestHfin G) (h2 : G.FinClasses) : Module.Finite G.O G.Mna := by sorry
