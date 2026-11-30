-- Prove2me | Theorems.hex_f9.hex_2b.Thm_Formalism_MainNotions_G_LatticeSystems_nt_map_inv
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_map_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:18:38.993699+00:00
-- url     : https://prove2.me/theorems/f92b1a46-5647-5dca-8749-929c897fdc44
-- title:
--   Lattice Systems: nt map inv
-- statement:
--   The Lattice Systems construction uses the nt map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1112-L1116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1112-L1116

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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.nt_map_inv (g : GL (Fin k) Qq) (A : Submodule W (Fin k → Qq)) :
    (A.map (nt_phi W g)).map (nt_phi W g⁻¹) = A := by sorry
