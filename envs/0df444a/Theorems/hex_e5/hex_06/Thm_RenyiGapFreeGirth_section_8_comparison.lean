-- Prove2me | Theorems.hex_e5.hex_06.Thm_RenyiGapFreeGirth_section_8_comparison
-- name    : RenyiGapFreeGirth.section_8_comparison
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:44.947486+00:00
-- url     : https://prove2.me/theorems/e506bde2-14ae-548b-94e4-882b734bfb79
-- title:
--   Section 8 comparison: $15r<17\ell$ and the input-qubit rates $\Theta(g2^{60g})$ versus $\Theta(g^22^{85g/(2\log2)})$
-- statement:
--   With $r=\lceil2g\rceil$, $\ell=\lceil\frac54(6+g/\log2)\rceil$, $\theta=\min\{p_0,1/2\}$ and the prescriptions (133)-(134): $B^{ours}_{out}=15r<17\ell=B^{SG}_{out}$ for every $g>0$; for every fixed $p_0>0$, as $g\to\infty$, $B^{ours}_{in}=N(r,p_0)=\Theta(g2^{60g})$ and $B^{SG}_{in}=\Theta(g^22^{85g/(2\log2)})$; and since $85/(2\log2)>60$, this improves the large-gap growth rate of the explicit input-qubit bound: $B^{ours}_{in}/B^{SG}_{in}\to0$. (The numerical table is not part of the item.)
--
--   Differences from the source:
--   - encoding: as g → ∞, Θ(·) → Asymptotics.IsTheta along Filter.atTop on ℝ; reason: standard reading of Θ as g → ∞
--   - reading: "this improves the large-gap growth rate of the explicit input-qubit bound" → B_in^ours / B_in^SG → 0 as g → ∞; reason: the improvement of the growth rate that 85/(2 log 2) > 60 yields
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Section 8, comparison with [SG26] (p. 36), p. 36

import Mathlib
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

open Filter Asymptotics in
/-- **Section 8, comparison with [SG26]**, arXiv:2610.06533v1, p. 36.
With `r = ⌈2g⌉`, `ℓ = ⌈(5/4)(6 + g/log 2)⌉`, `θ = min{p₀, 1/2}` and the prescriptions (133)-(134):
`15r < 17ℓ` for every `g > 0`; for fixed `p₀ > 0`, as `g → ∞`,
`B_in^ours = Θ(g 2^{60g})` and `B_in^SG = Θ(g² 2^{85g/(2 log 2)})`; since `85/(2 log 2) > 60`, the
ratio `B_in^ours / B_in^SG` tends to `0` (the improved large-gap growth rate). -/
theorem section_8_comparison :
    (∀ g : ℝ, 0 < g → BoutOurs g < BoutSG g) ∧
    (∀ p0 : ℝ, 0 < p0 →
      (fun g : ℝ => (BinOurs g p0 : ℝ)) =Θ[atTop] (fun g : ℝ => g * (2 : ℝ) ^ (60 * g)) ∧
      (fun g : ℝ => (BinSG g p0 : ℝ)) =Θ[atTop]
        (fun g : ℝ => g ^ 2 * (2 : ℝ) ^ (85 * g / (2 * Real.log 2))) ∧
      Tendsto (fun g : ℝ => (BinOurs g p0 : ℝ) / (BinSG g p0 : ℝ)) atTop (nhds 0)) ∧
    (60 : ℝ) < 85 / (2 * Real.log 2) := by sorry

end RenyiGapFreeGirth
