-- Prove2me | Theorems.hex_ea.hex_76.Thm_TightPQRepetition_Main_PreImpl_preprocessor_efficient
-- name    : TightPQRepetition.Main.PreImpl.preprocessor_efficient
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T12:36:38.153941+00:00
-- url     : https://prove2.me/theorems/ea767bac-065b-5b2b-8f95-2e82e23bc8ac
-- title:
--   The concrete preprocessor is efficient
-- statement:
--   For an efficient encryption scheme $E$ and an efficient verifier $V$, the concrete transformation `TightPQRepetition.Main.PreImpl.TP E V` is efficient in the sense of `Preprocessor.IsEfficient`: its precision, its number of random bits, its number of executions of the prover and the sizes of the Boolean circuits computing its next query and its output on inputs of length $n$ are polynomially bounded in $\lambda+k+\lceil 1/\nu\rceil$ and $n$ (for indices with $t\le k$).
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 37, the running time of T (Lemma 3.7, part 1); a step of our proof of Lemma 3.7

import Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl

namespace TightPQRepetition.Main.PreImpl

open TightPQRepetition.Main

theorem preprocessor_efficient (E : EncScheme) (V : Verifier) (hE : E.IsEfficient)
    (hV : V.IsEfficient) : (TP E V).IsEfficient := by sorry

end TightPQRepetition.Main.PreImpl
