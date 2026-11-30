-- Prove2me | Theorems.hex_dd.hex_c5.Thm_Formalism_MainNotions_G_LatticeSystems_restWalk_of_concrete
-- name    : Formalism.MainNotions.G.LatticeSystems.restWalk_of_concrete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:47:45.595685+00:00
-- url     : https://prove2.me/theorems/ddc594ed-455f-5697-b18f-828569dfdb83
-- title:
--   Lattice Systems: rest Walk of concrete
-- statement:
--   The Lattice Systems construction uses the rest Walk of concrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L823-L827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L823-L827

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.restWalk_of_concrete (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) (h1 : ∀ v ∈ VV, RestLocChain G v (t v)) (h2 : RestNat G VV t)
    (h3 : RestJ G VV t Dd κ) : RestWalk G VV t Dd κ := by sorry
