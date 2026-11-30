-- Prove2me | Theorems.hex_f9.hex_8d.Thm_HypergraphUnreliability_FPRAS_Parse_isEncoding_polytime
-- name    : HypergraphUnreliability.FPRAS.Parse.isEncoding_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:32:18.064688+00:00
-- url     : https://prove2.me/theorems/f98d3007-8995-4ca2-8790-85818e8ec0b6
-- title:
--   Recognizing encoded inputs is polynomial-time
-- statement:
--   The test $\mathrm{isEncoding}(w)$ is computable in polynomial time by a multi-tape Turing machine. It parses $w$ to plain data $d$ and checks that $n\le|w|$, that all incidences are $<n$, and that re-encoding $d$ gives $w$.
--
--   Together with its correctness, this lets polynomial-time machines answer on encodings of inputs and fall back to a default value on every other word.
--
--   **Formalization Note.** Polynomial time is Complexitylib's tidy multi-tape certificate `Turing.MultiTapeTM.ComputableTidilyInPolyTime`; words are encoded as themselves (`encBits`), Booleans by `encBool`, natural numbers in binary (`encNat`), and plain data by `Parse.encRawData` (framed pairs and lists).
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance and parser of definition HypergraphUnreliability_FPRAS_EncodingParser.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime

namespace HypergraphUnreliability.FPRAS

theorem Parse.isEncoding_polytime :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime Parse.isEncoding Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBool := by sorry

end HypergraphUnreliability.FPRAS
