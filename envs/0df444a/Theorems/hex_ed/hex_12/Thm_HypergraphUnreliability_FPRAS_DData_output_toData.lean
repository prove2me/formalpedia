-- Prove2me | Theorems.hex_ed.hex_12.Thm_HypergraphUnreliability_FPRAS_DData_output_toData
-- name    : HypergraphUnreliability.FPRAS.DData.output_toData
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:45:12.488451+00:00
-- url     : https://prove2.me/theorems/ed12b1de-cffe-4e07-a27b-4b1da885c33f
-- title:
--   The plain-data sampler computes the discrete sampler
-- statement:
--   Let $x$ be an input (a hypergraph on $n$ vertices with edge failure probabilities and accuracy parameters $\varepsilon,\delta$) and let $\omega:\mathbb N\to\{0,1\}$ be a bit stream. Write $\hat u(x,\omega)$ for the output of the discrete protected-pair sampler on $x$ reading the bits $\omega$, and $\hat u^{\mathrm{data}}(d,\omega)$ for the output of the same sampler written on plain data $d$ (lists of representatives, deduplicated endpoint lists, list folds). Then
--   $$\hat u(x,\omega)=\hat u^{\mathrm{data}}(\mathrm{toData}(x),\omega),$$
--   where $\mathrm{toData}(x)$ is the plain data of $x$: its vertex count, the incidence lists of its edges with the numerators and denominators of their failure probabilities, and the numerators and denominators of $\varepsilon$ and $\delta$.
--
--   This identifies the sampler of the paper with a list program, which is the first step towards a polynomial-time implementation of its deterministic phase.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §§7.4–8 (the discrete sampler and its running time).

import Mathlib
import Definitions.hex_a2.hex_f7.Def_HypergraphUnreliability_FPRAS_DiscreteData
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

namespace HypergraphUnreliability.FPRAS

theorem DData.output_toData (x : RawInstance) (ω : ℕ → Bool) :
    Discrete.output x ω = DData.output (Parse.toData x) ω := by sorry

end HypergraphUnreliability.FPRAS
