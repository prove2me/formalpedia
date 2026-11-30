-- Prove2me | Theorems.hex_fc.hex_78.Thm_DiscreteGroups_sglob_LConvKir_InH_zero
-- name    : DiscreteGroups.sglob.LConvKir.InH_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:11.145787+00:00
-- url     : https://prove2.me/theorems/fc784319-392f-5d4b-925d-61f4340dc137
-- title:
--   LConv Kir: In H zero
-- statement:
--   The LConv Kir construction uses the In H zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirA.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirA.lean#L75-L76

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_3d.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConvKir.InH_zero (g : GL (Fin (m + 1)) k) (hg : InH 0 g) : g = 1 := by sorry
