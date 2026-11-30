-- Prove2me | Theorems.hex_ed.hex_0f.Thm_GlobalTheory_Lin_ZeroSum_layers
-- name    : GlobalTheory.Lin.ZeroSum.layers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:57.014421+00:00
-- url     : https://prove2.me/theorems/ed0fe91e-8c8b-52c5-bb2b-2e70c8b177c8
-- title:
--   Zero Sum: layers
-- statement:
--   The Zero Sum construction uses the layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLe.lean#L87-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLe.lean#L87-L122

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogFreeZeroDensityDirichletOneModulusStatement
import Definitions.hex_c4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedDerivLogDerivDirichletLViaNearbyZerosStatement
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.ZeroSum

theorem GlobalTheory.Lin.ZeroSum.layers {ι : Type*} (s : Finset ι) (w δ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {L η e : ℝ}
    (hL : 0 < L) (J : ℕ) (hJ : L * e < J) (hη : 0 ≤ η) :
    ∑ i ∈ s with η ≤ δ i, w i * Real.exp (-(L * δ i)) ≤
      ∑ j ∈ Finset.range J, Real.exp (-(L * η) - j) *
        (∑ i ∈ s with δ i ≤ min (η + (j + 1) / L) e, w i) + Real.exp (-(L * e)) * ∑ i ∈ s, w i := by sorry
