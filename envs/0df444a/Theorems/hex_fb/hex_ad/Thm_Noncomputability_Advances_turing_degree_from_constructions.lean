-- Prove2me | Theorems.hex_fb.hex_ad.Thm_Noncomputability_Advances_turing_degree_from_constructions
-- name    : Noncomputability.Advances.turing_degree_from_constructions
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:20.574768+00:00
-- url     : https://prove2.me/theorems/fbadc0c8-c975-5728-9b7d-560433365d66
-- title:
--   Reduction of the estimation degree to the permutation, entropy and sharing constructions
-- statement:
--   Assume two uniform constructions. First, a program is mapped computably to a finite permutation test whose value is one exactly when the program halts on zero. Second, a computably described family of such tests has a computable real rational channel simulation. Its minimum output entropy per use tracks the rejection probability times a growing scale, up to a baseline approximable within one bit and bounded errors uniform in the blocklength. The upper estimate is available at every stage and the converse for every sufficiently large stage of each test.
--
--   Assume also the sharing construction. It transforms tensor powers of a computably described channel into real rational channels whose coherent and Holevo rates at every length lie within a prescribed positive tolerance of a computable offset minus the source minimum output entropy per use. The logarithm of the larger dimension grows at most quadratically in the repetition count for each fixed source.
--
--   **Conclusion**
--
--   The input gives the dimensions and exact real rational entries of the unnormalized Choi matrix of a finite-dimensional channel $N$. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$. Write $h_\infty$ for the infimum over $n$ of the minimum output entropy per use.
--
--   For every rational $\delta,\varepsilon>0$ and each $F\in\{Q,P,C,h_\infty\}$,
--
--   $$
--   \text{uniform estimation of }F\ \equiv_T\ \text{the halting problem}.
--   $$
--
--   1. A halting oracle gives a rational estimate of $F$ to arbitrary accuracy on every valid input.
--   2. Conversely, access to estimates of $F$ with the single fixed additive error $\varepsilon$ suffices to decide halting. For $Q,P,C$ every query satisfies $c_n-q_n\le\delta$ at all positive lengths.
--
--   The query list in the second direction can be fixed before receiving any answers. The stopping rule succeeds for every legal sequence of answers, including different valid replies to repeated queries.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, Turing degree, lines 164–198. This is the reduction with the construction hypotheses explicit.

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.turing_degree_from_constructions
    (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ ε : ℚ) (hd : 0 < δ) (he : 0 < ε) :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf ∧
    EstimatesDecideHalting Channel.Q (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.P (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.C (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.hInf AllChannels ε := by sorry
