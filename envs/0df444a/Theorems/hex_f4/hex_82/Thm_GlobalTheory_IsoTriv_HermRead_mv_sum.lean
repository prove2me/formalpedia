-- Prove2me | Theorems.hex_f4.hex_82.Thm_GlobalTheory_IsoTriv_HermRead_mv_sum
-- name    : GlobalTheory.IsoTriv.HermRead.mv_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:42.970399+00:00
-- url     : https://prove2.me/theorems/f482686c-acd8-56b2-83a0-63662d22904a
-- title:
--   Herm Read: mv sum
-- statement:
--   The Herm Read construction uses the mv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugeHermitianCombinationOfSteps.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugeHermitianCombinationOfSteps.lean#L18-L22

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_78.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeHermitianCombinationOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.HermRead
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {d : ℕ} {σ : Type}

theorem GlobalTheory.IsoTriv.HermRead.mv_sum (A : Matrix (Fin d) (Fin d) C) {β : Type} (s : Finset β) (x : β → Fin d → MvPowerSeries σ C) :
    mv A (∑ b ∈ s, x b) = ∑ b ∈ s, mv A (x b) := by sorry
