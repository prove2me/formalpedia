-- Prove2me | Theorems.hex_f7.hex_c7.Thm_NetworkEquilibriumCLS_LinearNash_circuitflipB_to_norflip
-- name    : NetworkEquilibriumCLS.LinearNash.circuitflipB_to_norflip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:20:52.647169+00:00
-- url     : https://prove2.me/theorems/f7c7d602-bea6-428e-9ac9-fa1210e63a2e
-- title:
--   Size-bounded Circuit-Flip reduces to Circuit-Flip on normal-form NOR circuits
-- statement:
--   **Size-bounded Circuit-Flip reduces to Circuit-Flip on normal-form NOR circuits** under polynomial-time search reductions. This is the without-loss-of-generality step at the start of the proof of Theorem 4.4.2 of the dissertation (p.98).
--
--   The source problem `circuitFlipBSearch` is defined as follows. An instance is a feedback-free AND/OR/NOT circuit $C$ with $n$ inputs, at least $n$ gates and $m$ outputs. An answer is an input $s\in\{0,1\}^n$ whose output value $\mathrm{val}(C(s))$, read in binary, is at least that of every one-bit flip of $s$.
--
--   The target problem (`norFlipSearch`) has the same answers, but its instances are NOR circuits $D$ in the normal form of p.98:
--
--   1. the gates are fan-in-two NOR gates in topological order;
--   2. $G_1,\dots,G_m$ output the value bits and $G_{m+1},\dots,G_{2m}$ their negations;
--   3. the two gate blocks $G_{2m+1..2m+n}$ and $G_{2m+n+1..2m+2n}$ both output a strictly improving one-bit flip of the input if one exists, and the input itself otherwise;
--   4. the last $n$ gates are the input copies $G_{N-n+k}=\mathrm{NOR}(X_k,X_k)$, and no other gate reads an input.
--
--   Formally, there are polynomial-time maps $f$ and $g$ such that for every code $x$ of a valid instance $C$, $f(x)$ is the code of a well-formed normal-form NOR circuit $D$ satisfying the specification. Moreover, for every answer $t$ of $D$, $g(x,t)$ is an answer of $C$.
--
--   The normal form is obtained by rewriting $C$ with NOR gates (Proposition 2.4.3 of the dissertation) and extending it by $n$ copies of the circuit evaluating all one-bit flips, $m$-bit comparators and a priority selector for the first improving flip. The size bound $n\le|C|$ makes the instance size at least the number of inputs, as in the source, where circuit size counts input nodes.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Definition 4.4.1 and the five assumptions in the proof of Theorem 4.4.2, printed p.98 (PDF p.108); Proposition 2.4.3; D. S. Johnson, C. H. Papadimitriou, M. Yannakakis, How easy is local search?, J. Comput. System Sci. 37 (1988) 79-100, Section 4

import Definitions.hex_34.hex_e1.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlipB
import Definitions.hex_37.hex_ee.Def_NetworkEquilibriumCLS_LinearNash_NorFlip

theorem NetworkEquilibriumCLS.LinearNash.circuitflipB_to_norflip : NetworkEquilibriumCLS.LinearNash.SearchReduces NetworkEquilibriumCLS.LinearNash.circuitFlipBSearch NetworkEquilibriumCLS.LinearNash.norFlipSearch := by sorry
