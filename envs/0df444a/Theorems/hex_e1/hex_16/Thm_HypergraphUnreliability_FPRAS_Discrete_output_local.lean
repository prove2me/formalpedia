-- Prove2me | Theorems.hex_e1.hex_16.Thm_HypergraphUnreliability_FPRAS_Discrete_output_local
-- name    : HypergraphUnreliability.FPRAS.Discrete.output_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:16.984327+00:00
-- url     : https://prove2.me/theorems/e116b617-f4e8-5156-96ea-f30f13bbf951
-- title:
--   The discrete sampler reads only its bit budget
-- statement:
--   Let $x$ be an input and $\omega,\omega'$ two bit streams that agree on the first $B(x)$ positions, where $B(x)=r\,S\,n^2\cdot 2mL\,Q$ is the sampler's bit budget. Then the discrete protected-pair sampler gives the same output on $\omega$ and $\omega'$:
--   $$\hat u(\omega)=\hat u(\omega').$$
--
--   So the output is a function of the first $B(x)$ fair bits, and running the sampler on a longer tape or on a list of exactly $B(x)$ coins makes no difference.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §7 (fixed bit budget), here for the discrete sampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem Discrete.output_local (x : RawInstance) (ω ω' : ℕ → Bool)
    (h : ∀ i < Discrete.totalBits x, ω i = ω' i) : Discrete.output x ω = Discrete.output x ω' := by sorry

end HypergraphUnreliability.FPRAS
