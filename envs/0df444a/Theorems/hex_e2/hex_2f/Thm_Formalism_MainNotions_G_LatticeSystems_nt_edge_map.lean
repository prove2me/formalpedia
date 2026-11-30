-- Prove2me | Theorems.hex_e2.hex_2f.Thm_Formalism_MainNotions_G_LatticeSystems_nt_edge_map
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_edge_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:14:30.597593+00:00
-- url     : https://prove2.me/theorems/e22fdf90-4044-49c1-8c8c-0fc0e2ef5db7
-- title:
--   Lattice Systems: nt edge map
-- statement:
--   The Lattice Systems construction uses the nt edge map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1139-L1155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1139-L1155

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

theorem Formalism.MainNotions.G.LatticeSystems.nt_edge_map (p n' r : ℕ) (g : GL (Fin k) Qq) (A B : Submodule W (Fin k → Qq))
    (h : IsEdge p n' r ⟨A, B⟩) : IsEdge p n' r ⟨A.map (nt_phi W g), B.map (nt_phi W g)⟩ := by sorry
