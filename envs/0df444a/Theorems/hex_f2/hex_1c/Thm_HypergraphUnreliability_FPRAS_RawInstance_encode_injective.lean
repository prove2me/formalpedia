-- Prove2me | Theorems.hex_f2.hex_1c.Thm_HypergraphUnreliability_FPRAS_RawInstance_encode_injective
-- name    : HypergraphUnreliability.FPRAS.RawInstance.encode_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:40.710803+00:00
-- url     : https://prove2.me/theorems/f21caa32-f9f6-4637-a1d2-837cbe86d099
-- title:
--   The explicit encoding of inputs is injective
-- statement:
--   Two inputs of Theorem 1.1 with the same binary encoding are equal: if $\mathrm{enc}(x)=\mathrm{enc}(y)$ then $x=y$.
--
--   The encoding writes the vertex list $0,\dots,n-1$, then every edge with its incidence list and failure fraction, then $\varepsilon$ and $\delta$. All numbers use the self-delimiting code that gives the bit length in unary, then a $0$, then the binary digits. Lists are prefixed by their lengths. So a word can be parsed in at most one way, and every quantity the algorithm needs is determined by its input word.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance.

import Mathlib
import Definitions.hex_4f.hex_26.Def_HypergraphUnreliability_FPRAS_Instance

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem RawInstance.encode_injective (x y : RawInstance) (h : x.encode = y.encode) : x = y := by sorry

end HypergraphUnreliability.FPRAS
