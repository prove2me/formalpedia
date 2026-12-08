-- Prove2me | Theorems.hex_ec.hex_b6.Thm_TCS500_Atlas_TCS2243
-- name    : TCS500.Atlas.TCS2243
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:43.526499+00:00
-- url     : https://prove2.me/theorems/ecb67618-578a-59e3-a6dd-12e6c6d68202
-- title:
--   A \(\mathrm{TC}^{0}/\mathrm{NC}^{1}\) dichotomy for visibly pushdown languages (TCS-2243)
-- statement:
--   For every visibly pushdown language $L$ of well-matched finite words, is $L\in\mathrm{TC}^{0}$ or is $L$ complete for $\mathrm{NC}^{1}$ under constant-depth truth-table reductions? The circuit families and reductions are nonuniform, as defined below; the alternatives are inclusive.
--
--   The alphabet is a fixed finite disjoint union $\Sigma=\Sigma_{\mathrm{call}}\cup\Sigma_{\mathrm{ret}}\cup\Sigma_{\mathrm{int}}$. A word is well-matched when every prefix has at least as many calls as returns and the whole word has equally many. A deterministic visibly pushdown automaton has finite control states, a finite stack alphabet with a bottom marker, an initial state and designated final states. It reads one letter per step, starting with just the bottom marker. A call pushes one non-bottom symbol, a return pops one symbol, and an internal letter leaves the stack unchanged; the finite transition table may inspect the state, letter and stack top. Acceptance requires a final control state and a stack containing just the bottom marker. Words that are not well-matched are rejected. Missing transitions reject. A language recognized by such an automaton is a visibly pushdown language (VPL); the automaton is fixed, while word length grows. Letters use a fixed-length injective binary code, and invalid codes are rejected. A nonuniform circuit family has one Boolean circuit for each input length, with no requirement that a machine generate the circuits. In $\mathrm{TC}^{0}$, circuits have polynomial size and constant depth and may use NOT and unbounded-fan-in AND, OR and majority gates. A majority gate returns one precisely when more than half its inputs are one. In $\mathrm{NC}^{1}$, circuits have polynomial size, depth $O(\log(n+2))$, and AND and OR gates of fan-in at most two, together with NOT gates. Constants and polynomial exponents may depend on the fixed language. The reduction $K\leq_{\mathrm{cd}}L$ consists of nonuniform constant-depth polynomial-size Boolean circuits with AND, OR and NOT gates and polynomial-length oracle gates for membership in $L$. No directed path goes from an oracle output to an oracle input. The circuit decides $K$, and its size includes the oracle-query wires. Completeness means $L\in\mathrm{NC}^{1}$ and $K\leq_{\mathrm{cd}}L$ for every $K\in\mathrm{NC}^{1}$.
--
--   Give a complete Lean-checked proof of the stated alternative for every VPL. Alternatively specify a VPL and prove in Lean both that it is outside $\mathrm{TC}^{0}$ and that it is not $\mathrm{NC}^{1}$-hard under the stated reductions. The target does not additionally require an algorithm assigning automata to the alternatives. A classification using a different reduction or uniformity convention must establish that it implies this proposition.
-- source:
--   TCS-2243, A \(\mathrm{TC}^{0}/\mathrm{NC}^{1}\) dichotomy for visibly pushdown languages, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-2243. Göller, Stefan; Grosshans, Nathan The \(\mathrm{AC}^{0}\)-Complexity of Visibly Pushdown Languages, Sections 1, 2 and 2.1 for VPLs, circuits and truth-table reductions; Section 6, PDF page 16, for the dichotomy. https://doi.org/10.4230/LIPIcs.STACS.2024.38. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Languages.lean (AtlasA.TCS2243).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS2243 :
    AtlasA.TCS2243 := by sorry
