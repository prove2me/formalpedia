-- Prove2me | Theorems.hex_f8.hex_ef.Thm_PositivityTheory_jumpWindows_HaarPairing_inv_E
-- name    : PositivityTheory.jumpWindows.HaarPairing.inv_E
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:46:26.663777+00:00
-- url     : https://prove2.me/theorems/f8efc45a-4cda-4970-9ade-0e97b6b31afb
-- title:
--   Haar Pairing: inv E
-- statement:
--   The Haar Pairing construction uses the inv E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean#L14-L25

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a2.hex_e6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_HaarPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.HaarPairing
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap

theorem PositivityTheory.jumpWindows.HaarPairing.inv_E {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ w, 𝐞 ⟪w, v⟫ • (∫ z, 𝐞 (-⟪z, w⟫) • g z) = g v := by sorry
