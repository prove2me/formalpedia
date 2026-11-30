-- Prove2me | Theorems.hex_fe.hex_f2.Thm_LL_Gauss_upper_window_mid_negative_bottom_gaussian_upper_window_mid_upper
-- name    : LL_Gauss_upper_window_mid.negative_bottom_gaussian_upper_window_mid_upper
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-20T07:56:40.539395+00:00
-- url     : https://prove2.me/theorems/fef2bb83-814c-44fe-857d-8ae0f4895c38
-- title:
--   Modulus comparison for $F_\delta$ on $1/2+it$, $-13/12\le t\le-17/16$
-- statement:
--   For every real $\delta$ and every real $t$ with $-13/12\le t\le -17/16$, one has $|F_\delta(\tfrac12+it)|\le 3/2\,|F_\delta(\tfrac12-i)|$, where $F_\delta(s)=\int_0^\infty u^{s-1}e^{-u^2/2}e^{2\pi i\delta u}\,du$ is the Mellin transform defined above.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897, the Gaussian Mellin transform $F_\delta$ of display 4.42 to 4.43, page 43.

import Mathlib
import Definitions.hex_ec.hex_86.Def_LL_Gauss_upper_window_mid_e
import Definitions.hex_58.hex_58.Def_LL_Gauss_upper_window_mid_gaussianMellin

open Real

namespace LL_Gauss_upper_window_mid
theorem negative_bottom_gaussian_upper_window_mid_upper (δ : ℝ) {t : ℝ}
    (hlo : -(13 / 12) ≤ t) (hhi : t ≤ -(17 / 16)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by sorry
end LL_Gauss_upper_window_mid
