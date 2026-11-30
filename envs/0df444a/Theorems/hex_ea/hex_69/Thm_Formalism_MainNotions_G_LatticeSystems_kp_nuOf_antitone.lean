-- Prove2me | Theorems.hex_ea.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_kp_nuOf_antitone
-- name    : Formalism.MainNotions.G.LatticeSystems.kp_nuOf_antitone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:34:06.160567+00:00
-- url     : https://prove2.me/theorems/ea69cb1d-2709-5d6d-8815-50532748e663
-- title:
--   Lattice Systems: kp nu Of antitone
-- statement:
--   The Lattice Systems construction uses the kp nu Of antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L422-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L422-L425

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.kp_nuOf_antitone {m : ℕ} (lam : Fin (m + 1) → ℤ) (h : Antitone lam) : Antitone (nuOf lam) := by sorry
