-- Prove2me | Theorems.hex_f0.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_jl_upd_ne
-- name    : Formalism.MainNotions.G.LatticeSystems.jl_upd_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:48:29.895843+00:00
-- url     : https://prove2.me/theorems/f0f2673b-5563-5ef8-ba02-1ee3fea5c8d4
-- title:
--   Lattice Systems: jl upd ne
-- statement:
--   The Lattice Systems construction uses the jl upd ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3866-L3868
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3866-L3868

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
open Pointwise
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jl_upd_ne (G : GAtP p) (L : G.P.Tup) (v : Fin G.P.nV) (A : Lat G v) (u : Fin G.P.nV) (h : u ≠ v) :
    upd G L v A u = L u := by sorry
