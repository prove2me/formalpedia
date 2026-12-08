-- Prove2me | Theorems.hex_dc.hex_a6.Thm_TCS500_Atlas_TCS5651
-- name    : TCS500.Atlas.TCS5651
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:51.207188+00:00
-- url     : https://prove2.me/theorems/dca6c73f-f96c-57b9-9db1-553f32cefd61
-- title:
--   Can good-for-MDP Büchi automata be recognized in PSPACE? (TCS-5651)
-- statement:
--   Is there a deterministic Turing machine that decides in polynomial space whether an explicitly given nondeterministic Büchi word automaton is good for Markov decision processes? Equivalently, is $\mathrm{GFM}_{\mathrm B}\in\mathrm{PSPACE}$?
--
--   ### Definitions and conventions
--
--   An automaton has a finite nonempty state set $Q$, a finite nonempty alphabet $\Sigma$, an initial state $q_0$, and a complete transition relation $\Delta\subseteq Q\times\Sigma\times Q$. Completeness means that every state and letter admit a transition; a rejecting sink handles missing transitions. A run on $w=a_0a_1\cdots$ follows transitions $(q_i,a_i,q_{i+1})$ from $q_0$. A Büchi automaton has a marked set $F\subseteq\Delta$ and accepts a run when transitions in $F$ occur infinitely often. Its language $L(\mathcal A)$ contains the words with some accepting run.
--
--   A finite Markov decision process (MDP) over $\Sigma$ has finite state and action sets $S,U$, an initial state $s_0$, a nonempty set $U(s)$ of enabled actions at each state, a label $\ell(s,u)\in\Sigma$, and a distribution $P(s,u,\cdot)$ on $S$ for each enabled pair. Distribution entries are real numbers in $[0,1]$ summing to one. A policy maps the observed finite history of states and actions to a distribution on the enabled actions. It generates a path by choosing $u_i$, emitting $\ell(s_i,u_i)$, and sampling $s_{i+1}$ using $P$; products of these conditional probabilities give the path measure. Define
--   $$
--   V_{\mathrm{sem}}(M,\mathcal A)=\sup_\pi\Pr_M^\pi[\ell(s_0,u_0)\ell(s_1,u_1)\cdots\in L(\mathcal A)].
--   $$
--    In the product with $\mathcal A$, a policy observes the joint state $(s_i,q_i)$, chooses an enabled pair consisting of $u_i$ and a transition $(q_i,\ell(s_i,u_i),q_{i+1})$, then samples $s_{i+1}$ from $P(s_i,u_i,\cdot)$. Thus the automaton choice precedes that next random state and sees no future. Let $V_{\mathrm{syn}}(M,\mathcal A)$ be the supremum, over all such history-dependent randomized product policies, of the probability that the selected automaton run satisfies its Büchi condition. The automaton is good-for-MDP (GFM) if $V_{\mathrm{syn}}(M,\mathcal A)=V_{\mathrm{sem}}(M,\mathcal A)$ for every finite MDP over its alphabet and every initial MDP state. The product policy may depend on the MDP. This is exact equality of probabilities, without approximation or a probability-one promise.
--
--   Only the automaton is input to recognition. States, letters and transitions are explicitly enumerated, including one acceptance mark per transition. The input size $n$ is the total bit length. The numbers of states and letters are unbounded, and malformed descriptions are rejected. Computational bounds use uniform Turing machines and worst-case resource use over inputs of length at most $n$, with exact acceptance and no randomized error. Polynomial space means at most a polynomial in the input bit length on every run.
--
--   ### Answer criterion
--
--   Prove in Lean that $\mathrm{GFM}_{\mathrm B}$ belongs to deterministic polynomial space, or prove that it does not. The recognition problem is already PSPACE-hard under polynomial-time many-one reductions.
-- source:
--   TCS-5651, Can good-for-MDP Büchi automata be recognized in PSPACE?. https://vaclavrozhon.github.io/atlas/#TCS-5651
--   Li, Yong; Paul, Soumyajit; Schewe, Sven; Tang, Qiyi Word Automata with Limited Nondeterminism (Invited Talk) 2026 Published 24 August 2026; §2 automata and MDP conventions, §4 GFG semantics and unrestricted-priority complexity, §5 GFM semantics and Theorem 10, final open questions p. 3:16. https://doi.org/10.4230/LIPIcs.CONCUR.2026.3
--   Sven Schewe; Qiyi Tang; Tansholpan Zhanabekova Deciding What Is Good-For-MDPs 2023 CONCUR 2023; §§2.2–2.3 and Definition 2 give finite-MDP semantics; Theorem 9 gives PSPACE-hardness and Corollary 18 the EXPTIME upper bound. https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.35/LIPIcs.CONCUR.2023.35.pdf
--   Karoliina Lehtinen; Keya Prakash The 2-Token Theorem: Recognising History-Deterministic Parity Automata Efficiently 2025 Full version of STOC 2025 paper, 31 March 2025; 2-token characterization and polynomial-time recognition for each fixed parity index. https://arxiv.org/abs/2503.24244
--   Keya Prakash History-Deterministic Parity Automata: Games, Complexity, and the 2-Token Theorem 2025 2025 thesis; 2-token theorem and Chapter 8: unrestricted-index recognition is in PSPACE and NP-hard. Author name follows the current author-maintained arXiv metadata. https://arxiv.org/abs/2501.12302
--   Karoliina Lehtinen, Keya Prakash and Michał Skrzypczak Checking History Determinism for Parity Automata Is in NP 2026 LICS 2026, unrestricted history determinism for finite parity word automata and its NP upper bound. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.LICS.2026.64

import Definitions.hex_c0.hex_5c.Def_TCS500_Target_5651

theorem TCS500.Atlas.TCS5651 :
    AtlasA.goodForMDPInPSpace := by sorry
