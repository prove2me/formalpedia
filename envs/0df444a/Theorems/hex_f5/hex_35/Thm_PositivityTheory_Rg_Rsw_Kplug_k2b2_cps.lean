-- Prove2me | Theorems.hex_f5.hex_35.Thm_PositivityTheory_Rg_Rsw_Kplug_k2b2_cps
-- name    : PositivityTheory.Rg.Rsw.Kplug.k2b2_cps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:14:25.01125+00:00
-- url     : https://prove2.me/theorems/f535bbdd-0fa4-55c3-91f9-a085f837d233
-- title:
--   Kplug: k2b2 cps
-- statement:
--   The Kplug construction uses the k2b2 cps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/ContinuationPoleOrder.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/ContinuationPoleOrder.lean#L29-L32

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_82.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ContinuationPoleOrder
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set Metric GlobalTheory.Cont
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug

theorem PositivityTheory.Rg.Rsw.Kplug.k2b2_cps (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) :
    (cauchyPowerSeries f c R).coeff n =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (1 / (z - c)) ^ n • (z - c)⁻¹ • f z := by sorry
