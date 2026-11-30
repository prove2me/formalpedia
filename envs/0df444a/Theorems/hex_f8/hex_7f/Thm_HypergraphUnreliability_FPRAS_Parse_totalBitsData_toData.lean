-- Prove2me | Theorems.hex_f8.hex_7f.Thm_HypergraphUnreliability_FPRAS_Parse_totalBitsData_toData
-- name    : HypergraphUnreliability.FPRAS.Parse.totalBitsData_toData
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:11:22.365569+00:00
-- url     : https://prove2.me/theorems/f87fe942-080c-4f59-b3aa-858e3696ee62
-- title:
--   The bit budget from plain data is the sampler's bit budget
-- statement:
--   For every input $x$ of Theorem 1.1, the bit budget computed from the plain data of $x$ equals the total number of random bits of the discrete protected-pair sampler on $x$:
--   $$\mathrm{totalBitsData}(\mathrm{toData}(x))=r\,S\,n^2\cdot 2mL\,Q .$$
--
--   The only differences between the two definitions are that $\binom n2$ is written as $\lfloor n(n-1)/2\rfloor$, and that the sum over the edge labels is written as a sum over the list of edges.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance and parser of definition HypergraphUnreliability_FPRAS_EncodingParser.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

namespace HypergraphUnreliability.FPRAS

theorem Parse.totalBitsData_toData (x : RawInstance) :
    Parse.totalBitsData (Parse.toData x) = Discrete.totalBits x := by sorry

end HypergraphUnreliability.FPRAS
