-- Prove2me | Theorems.hex_ea.hex_7d.Thm_EthierKurtz_IsStandardBrownian_shift
-- name    : EthierKurtz.IsStandardBrownian.shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:29.436544+00:00
-- url     : https://prove2.me/theorems/ea7dc0dc-9fee-5b11-88f4-941c3fd2d4ea
-- title:
--   A time-shifted standard Brownian motion is a standard Brownian motion
-- statement:
--   Let $W=(W_t)_{t\ge0}$ be a standard $d$-dimensional Brownian motion on $(\Omega,\mathcal F,P)$ (in the sense of `EthierKurtz.IsStandardBrownian`) and let $t_0\ge0$. Then the shifted process
--
--   $$W'_t=W_{t_0+t}-W_{t_0},\qquad t\ge0,$$
--
--   is again a standard $d$-dimensional Brownian motion on the same probability space.
--
--   Together with the independence of $W'$ from the past of $W$ up to time $t_0$, this is the weak Markov property of Brownian motion; it is the basic tool behind the Markov property of Euler schemes driven by $W$.
-- source:
--   Weak Markov property of Brownian motion; d-dimensional version of Mathlib's ProbabilityTheory.IsBrownianReal.shift. Used in Egéa–Panloup, arXiv:2109.07753v2, p. 24, proof of Lemma 3.2.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EthierKurtz

theorem IsStandardBrownian.shift {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W) (t₀ : ℝ≥0) :
    IsStandardBrownian P (fun t ω => W (t₀ + t) ω - W t₀ ω) := by sorry

end EthierKurtz
