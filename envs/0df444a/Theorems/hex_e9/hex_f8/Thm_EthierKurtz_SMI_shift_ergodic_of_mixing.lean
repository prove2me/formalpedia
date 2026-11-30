-- Prove2me | Theorems.hex_e9.hex_f8.Thm_EthierKurtz_SMI_shift_ergodic_of_mixing
-- name    : EthierKurtz.SMI.shift_ergodic_of_mixing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:02.953597+00:00
-- url     : https://prove2.me/theorems/e9f88903-f2f4-58fe-9a68-46ea1852e9be
-- title:
--   A shift with vanishing $L^p$ mixing coefficients is ergodic
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R^{\mathbb Z}$ invariant under the left shift $\theta:(x_k)_k\mapsto(x_{k+1})_k$, and let $p\ge1$. If the $L^p$ mixing coefficients $\varphi_p(m)$ between $\sigma(x_k:k\le0)$ and $\sigma(x_k:k\ge m)$ tend to $0$ as $m\to\infty$, then $\theta$ is ergodic for $\mu$: every measurable shift-invariant set has measure $0$ or $1$.
--
--   Ergodicity identifies the limits in Birkhoff's ergodic theorem as constants, which is how the quadratic variation of the approximating martingale is shown to converge to a deterministic variance.
-- source:
--   Standard; cf. Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 2–3, pp. 345–351

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem shift_ergodic_of_mixing (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (p : ℝ) (hp : 1 ≤ p)
    (hmix : Tendsto (fun m => stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) p m) atTop (𝓝 0)) :
    Ergodic (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ := by sorry

end EthierKurtz.SMI
