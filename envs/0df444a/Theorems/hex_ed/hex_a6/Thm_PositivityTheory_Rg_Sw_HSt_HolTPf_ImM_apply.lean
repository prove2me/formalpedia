-- Prove2me | Theorems.hex_ed.hex_a6.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ImM_apply
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.ImM_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:24.851482+00:00
-- url     : https://prove2.me/theorems/eda6df1a-d258-582e-a021-b0531001d9e2
-- title:
--   Hol TPf: Im M apply
-- statement:
--   The Hol TPf construction uses the Im M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L156-L158

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.ImM_apply (W : Fin n → Fin n → ℂ) (i j : Fin n) :
    ImM W i j = (-(Complex.I / 2)) * (W i j - star (W j i)) := by sorry
