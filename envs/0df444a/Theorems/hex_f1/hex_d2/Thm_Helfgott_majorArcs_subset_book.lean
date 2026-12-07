-- Prove2me | Theorems.hex_f1.hex_d2.Thm_Helfgott_majorArcs_subset_book
-- name    : Helfgott.majorArcs_subset_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:48:37.301375+00:00
-- url     : https://prove2.me/theorems/f1d227e2-6d5f-5c31-a851-0061f53c5fef
-- title:
--   Monotonicity of the major arcs in width and level
-- statement:
--   The major arcs grow with the width parameter and with the level: for $0 \leq \delta_0 \leq \delta_0'$,
--   levels $r \leq r'$ (as real numbers) and $x > 0$, $\mathfrak M_{\delta_0,r}(x) \subseteq \mathfrak M_{\delta_0',r'}(x)$,
--   because each arc radius $\delta_0 r/(2qx)$ resp. $\delta_0 r/(qx)$ increases in both parameters.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/OffArcs.lean:98 majorArcs_subset

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem majorArcs_subset_book {δ₀ δ₀' x : ℝ} {r r' : ℕ} (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ ≤ δ₀')
    (hrr' : (r : ℝ) ≤ (r' : ℝ)) (hx : 0 < x) :
    majorArcs δ₀ r x ⊆ majorArcs δ₀' r' x := by sorry

end Helfgott
