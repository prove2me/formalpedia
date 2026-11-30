-- Prove2me | Theorems.hex_ed.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_extS_update
-- name    : Formalism.MainNotions.G.LatticeSystems.extS_update
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:50:53.09856+00:00
-- url     : https://prove2.me/theorems/ed3a58b4-505b-5b23-8cd5-0f921f953ea3
-- title:
--   Lattice Systems: ext S update
-- statement:
--   The Lattice Systems construction uses the ext S update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L156-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L156-L169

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

theorem Formalism.MainNotions.G.LatticeSystems.extS_update {V n : ℕ} (e : Fin V ↪ Fin n) (σ : Fin V → Slot) (i : Fin V) (s : Slot) :
    extS e (Function.update σ i s) = Function.update (extS e σ) (e i) s := by sorry
