-- Prove2me | Theorems.hex_f3.hex_c0.Thm_LinearChoresCLS_chores_to_iter
-- name    : LinearChoresCLS.chores_to_iter
-- status  : Open
-- author  : @Weiqiang
-- created : 2026-12-17T22:20:56.16369+00:00
-- url     : https://prove2.me/theorems/f3c03917-0b13-504d-836b-4820add8a5e3
-- title:
--   Exact linear Fisher chores equilibrium reduces to Iter
-- statement:
--   Consider a linear Fisher market with at least one agent and one divisible chore. All unit disutilities, earning requirements and supplies are strictly positive rationals. Write $\mathrm{ChoresCE}$ for the search problem of returning exact rational prices and an allocation that clear the market and minimize each agent's disutility subject to her earning requirement.
--
--   In Iter the input is a Boolean circuit $C$ on $n$ bits, regarded as a map on $\{1,\ldots,2^n\}$ with $C(1)>1$. An answer is a vertex $v$ with $C(v)<v$ or $v<C(v)=C(C(v))$. The reduction form of PLS membership is
--
--   $$
--   \mathrm{ChoresCE}\ \leq_p\ \mathrm{Iter}.
--   $$
--
--   The instance map and the decoder must run in polynomial time. On every valid market, the map must produce a valid circuit instance, and the decoder must turn every solution of that instance into a competitive equilibrium of the original market.
--
--   This is the local-search part of the membership argument for linear chores. It includes markets in which the agents have different earning requirements.
--
--   **Formalization Note** The search problem on the left accepts every exact rational equilibrium, with no additional answer-length cutoff. The circuit problem uses the public binary encoding of Boolean circuits.
-- source:
--   Chaudhury, Garg, McGlaughlin and Mehta, Competitive Equilibrium with Chores, arXiv:2205.11363, §4, Corollary 23 and the preceding paragraph (PDF p. 30). Fearnley et al., arXiv:2011.01929, §3.1.2, Definition 3 and Corollary 3.2 (PDF p. 14). Liu et al., arXiv:2611.06589, pp. 3–4.

import Mathlib
import Definitions.hex_b3.hex_6a.Def_LinearChoresCLS_ChoresSearch
import Definitions.hex_c0.hex_a9.Def_ConstrSOSP_Iter

open NetworkEquilibriumCLS.LinearNash

theorem LinearChoresCLS.chores_to_iter :
    SearchReduces LinearChoresCLS.choresCESearch ConstrSOSP.Iter := by sorry
