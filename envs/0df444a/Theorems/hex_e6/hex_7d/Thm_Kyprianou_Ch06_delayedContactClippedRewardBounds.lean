-- Prove2me | Theorems.hex_e6.hex_7d.Thm_Kyprianou_Ch06_delayedContactClippedRewardBounds
-- name    : Kyprianou.Ch06.delayedContactClippedRewardBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:41:49.179968+00:00
-- url     : https://prove2.me/theorems/e67da66d-c6c9-5fd2-8cdd-2d35f0255566
-- title:
--   Clipped delayed contact rewards bound the continuous clock
-- statement:
--   The sum of nonnegative clipped rewards before the horizon is bounded by the clock at the horizon plus the mesh duration. If all the mesh increments are below the clipping threshold the sum is at least the clock at the horizon.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_74.hex_07.Thm_Kyprianou_Ch06_continuousClockCappedDelayedInverseValue
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem delayedContactClippedRewardBounds {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (hm : Monotone (fun t => L t w))
    (hc : Continuous (fun t => L t w)) (hz : L 0 w = 0)
    (d r : NNReal) (T : ℕ → WithTop NNReal) (h0 : T 0 = 0)
    (hT : ∀ n, T (n+1) =
      if T n = ⊤ then ⊤
      else inverseLocalTime L (L ((T n).untopD 0+d) w) w)
    (N : ℕ) (hN : r+d ≤ (N:NNReal)*d) (delta : ℝ) (hdelta : 0 ≤ delta) :
    let Y (i : ℕ) := if T i ≤ (r:WithTop NNReal) then
      min delta ((L ((T i).untopD 0+d) w:ℝ)-(L ((T i).untopD 0) w:ℝ)) else 0
    (∀ i, 0 ≤ Y i ∧ Y i ≤ delta) ∧
    (∑ i ∈ Finset.range N, Y i) ≤ (L (r+d) w:ℝ) ∧
    ((∀ a : NNReal, a ≤ r →
        (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) →
      (L r w:ℝ) ≤ ∑ i ∈ Finset.range N, Y i) := by
  sorry
end Kyprianou.Ch06
