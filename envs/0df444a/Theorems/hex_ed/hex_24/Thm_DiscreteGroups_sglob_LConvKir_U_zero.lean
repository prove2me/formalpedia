-- Prove2me | Theorems.hex_ed.hex_24.Thm_DiscreteGroups_sglob_LConvKir_U_zero
-- name    : DiscreteGroups.sglob.LConvKir.U_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:32:12.929817+00:00
-- url     : https://prove2.me/theorems/ed24dede-662b-5ef1-abbe-3ab3627734d3
-- title:
--   LConv Kir: U zero
-- statement:
--   The LConv Kir construction uses the U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/InHCorner.lean#L11-L11

import Mathlib
import Definitions.hex_3d.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirA
import Definitions.hex_bc.hex_65.Def_Development_DiscreteGroups_GlobalIrreducibility_InHCorner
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

theorem DiscreteGroups.sglob.LConvKir.U_zero (c : Fin (m + 1)) : U c (0 : Fin (m + 1) → k) = 1 := by sorry
