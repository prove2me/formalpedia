-- Prove2me | Theorems.hex_fb.hex_38.Thm_DiscreteGroups_sglob_LConv_isMirabolic_mul
-- name    : DiscreteGroups.sglob.LConv.isMirabolic_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:45.879135+00:00
-- url     : https://prove2.me/theorems/fb381b1c-7622-5cf0-aa22-9d96fd45ae45
-- title:
--   LConv: is Mirabolic mul
-- statement:
--   The LConv construction uses the is Mirabolic mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigB.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigB.lean#L28-L29

import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
import Definitions.hex_a6.hex_7c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConv.isMirabolic_mul {a b : GL (Fin (m + 1)) k} (ha : IsP a) (hb : IsP b) : IsP (a * b) := by sorry
