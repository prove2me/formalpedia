-- Prove2me | Theorems.hex_df.hex_0a.Thm_HypergraphUnreliability_FPRAS_Parse_toData_injective
-- name    : HypergraphUnreliability.FPRAS.Parse.toData_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:08:43.034705+00:00
-- url     : https://prove2.me/theorems/df0ac29b-edcc-5e03-bbb6-ae913a3e0aaf
-- title:
--   An input is determined by its plain data
-- statement:
--   If two inputs $x,y$ of Theorem 1.1 have the same plain data (vertex count, incidence lists as natural numbers, failure fractions, $\varepsilon$ and $\delta$), then $x=y$.
--
--   The incidences of $x$ are elements of $\{0,\dots,n-1\}$, determined by their values, and fractions are determined by their numerators and denominators.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance and parser of definition HypergraphUnreliability_FPRAS_EncodingParser.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser

namespace HypergraphUnreliability.FPRAS

theorem Parse.toData_injective (x y : RawInstance) (h : Parse.toData x = Parse.toData y) :
    x = y := by sorry

end HypergraphUnreliability.FPRAS
