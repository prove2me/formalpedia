-- Prove2me | Theorems.hex_fb.hex_ac.Thm_TCS500_Atlas_TCS0136
-- name    : TCS500.Atlas.TCS0136
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:57.736723+00:00
-- url     : https://prove2.me/theorems/fbaccd9e-d1b1-5031-93e7-03d1d0aa774a
-- title:
--   Universality of unambiguous register automata over ordered integers (TCS-0136)
-- statement:
--   Is universality decidable for unambiguous register automata with guessing over $(\mathbb Z,<,=)$ and finitely many named integer constants? Given a finite automaton description in the model below, promised to have at most one accepting run on every finite data word, must there be an algorithm deciding whether
--
--
--   $$
--   L(\mathcal A)=(\Sigma\times\mathbb Z)^*?
--   $$
--
--
--   The finite alphabet, number of registers, control states, guards and binary-encoded constants are all part of the input. This card makes the guessing convention explicit, using the relational register model discussed in the cited literature. Its main target is the decidability part of the source question; a tight complexity classification is a further question if the answer is positive.
--
--   The automaton has a finite nonempty alphabet $\Sigma$, a finite set of control states $Q$, one initial state $q_0$, a set $F\subseteq Q$ of accepting states, and $k\ge0$ registers with values in $\mathbb Z$. All registers initially contain zero. This fixed initialization is part of the selected convention; integer constants, including zero, are available in guards. A data word is any finite sequence $(a_1,z_1)\cdots(a_m,z_m)$, where $a_i\in\Sigma$ and $z_i\in\mathbb Z$. The empty word is included.
--
--   For each control-state pair and input letter, the transition table specifies a quantifier-free Boolean formula $g$ built using true, negation and conjunction from atoms $u=v$ and $u<v$. Terms $u,v$ are the current input datum, an old register value $r_i$, a proposed new register value $r'_i$, or one of the finitely many integer constants in the description. Disjunction can be expressed using negation and conjunction. There is no addition, successor, multiplication or arbitrary numerical predicate in a guard. Parallel descriptions of the same transition relation are combined by disjunction.
--
--   From state $(q,\bar r)$ on input $(a,z)$, the automaton may move to any $(q',\bar r')$ for which the corresponding guard is true over the ordinary integers. Thus new register values may be nondeterministically guessed; they are not required to be copies of the input or old values. The transition relation may have infinitely many successors. Each transition consumes exactly one input letter, with no epsilon moves. A run is its sequence of control states and register tuples, starting at $(q_0,0,\ldots,0)$. It accepts if its control state after the last input letter is in $F$. Acceptance depends on the existence of such a run, and no condition is imposed on final register contents. Different syntactic guard clauses producing the same sequence are not counted as different runs.
--
--   Unambiguity means that every word has at most one initialized accepting run, including all guessed values. There may be many rejecting or partial runs. In particular, a universal unambiguous automaton has exactly one accepting run for every word. This is a semantic promise on the supplied description, not a claim that all transition choices are unique.
--
--   Descriptions use finite binary encodings of states, letters, register indices, guard syntax and signed integer constants. A decision procedure is one deterministic Turing machine that halts and returns the correct universality answer on every description satisfying the promise. Its behavior on ambiguous or malformed descriptions is unrestricted, and it need not verify the promise. There is no complexity bound, bound on the number of registers, or bound on constant magnitudes beyond finiteness.
--
--   Give a complete mathematically correct Lean-checked proof of decidability in this promised class, or prove that no such decision procedure exists. A positive answer must cover arbitrary finite register counts and named integer constants, with the specified guessing transitions. An undecidability reduction must produce unambiguous automata. Algorithms over rational data, over equality alone, or for a fixed restricted register model do not settle this integer-order target.
-- source:
--   TCS-0136, Universality of unambiguous register automata over ordered integers, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0136. Karin Quaas (question); Thomas Colcombet, Karin Quaas and Michał Skrzypczak (editors) Unambiguity in Automata Theory (Dagstuhl Seminar 21452), Section 5.9 poses universality over integers with order and constants; Section 3.11 discusses the guessing register-automaton convention. Seminar held in 2021; report published 11 April 2022. https://doi.org/10.4230/DagRep.11.10.57. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Trees.lean (AtlasA.TCS0136).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS0136 :
    AtlasA.TCS0136 := by sorry
