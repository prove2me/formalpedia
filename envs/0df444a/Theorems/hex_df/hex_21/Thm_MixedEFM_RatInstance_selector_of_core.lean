-- Prove2me | Theorems.hex_df.hex_21.Thm_MixedEFM_RatInstance_selector_of_core
-- name    : MixedEFM.RatInstance.selector_of_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:56:56.734425+00:00
-- url     : https://prove2.me/theorems/df215131-99b8-5def-9eae-c4e53e5e9f5c
-- title:
--   Polynomial-time selector from a polynomial-time core algorithm on rational matrices
-- statement:
--   **A polynomial-time selector for rational fair-division instances from a polynomial-time core algorithm.**
--
--   Let $P$ be a property of pairs $(I, A)$, where $I$ is a rational instance with $n$ agents and $m$ items and $A$ is an allocation of its items. Suppose there is a function $\mathrm{alg}$ with the following three properties.
--
--   1. $\mathrm{alg}$ is computable in polynomial time on a multi-tape Turing machine. Its input is the utility matrix $(u_i(g))_{i,g}$, given as a list of $n$ rows of rationals in binary. Its output is a list of natural numbers in unary.
--   2. For every instance with $n \ge 1$ and $m \ge 1$, $\mathrm{alg}$ applied to the utility matrix returns $[\mathrm{owner}_A(g_0), \dots, \mathrm{owner}_A(g_{m-1})]$ for some allocation $A$ with $P(I,A)$.
--   3. Every instance with $n \ge 1$ and $m = 0$ has some allocation $A$ with $P(I,A)$.
--
--   Then $P$ has a uniform polynomial-time selector in the sense of `RatInstance.HasPolytimeSelector`: a bit-string function, polynomial-time in the sense of `CookPvsNP.PolyTimeComputable`, which maps the canonical binary code of every instance with $n\ge 1$ to the code of an allocation satisfying $P$.
--
--   This lemma isolates the input/output layer of the polynomial-time claims in the source (Theorem 4.2 and Proposition 2.7): parsing the binary instance, and printing the allocation. Combinatorial algorithms can then be stated and verified on rational matrices.
--
--   **Formalization Note** The selector parses the code with frame-decoding loops of linear length, rebuilds the rows only when $m \ge 1$ (so a huge $n$ with $m = 0$ costs nothing), and prints owners with `RatInstance.encNat`. The resulting multi-tape polynomial-time certificate is transferred to `CookPvsNP.PolyTimeComputable` through the platform theorems `CookLevin.isPolyTimeComputable_of_multitape` and `TetrisHard.Rows.cookLevin_to_cookPvsNP`.
-- source:
--   arXiv:2511.04891v2 (Aziz, Lu, Mackenzie, Suzuki), Theorem 4.2 (p. 12) and Proposition 2.7 (p. 8): 'such an allocation can be computed in polynomial time'; input/output conventions of `MixedEFM.RatInstance.code`, `allocationCode`, `HasPolytimeSelector` (Def_MixedEFM_Model).

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open Turing.MultiTapeTM

namespace MixedEFM.RatInstance

theorem selector_of_core (P : ∀ I : RatInstance, Allocation (Fin I.n) (Fin I.m) → Prop)
    (alg : List (List ℚ) → List ℕ)
    (halg : ComputableInPolyTime alg (encList (encList Encoding.encRat)) (encList encUnary))
    (hcorr : ∀ I : RatInstance, 0 < I.n → 0 < I.m → ∃ A : Allocation (Fin I.n) (Fin I.m),
      alg (List.ofFn fun i => List.ofFn (I.value i)) = List.ofFn (fun g => ((A.owner g : Fin I.n) : ℕ)) ∧
        P I A)
    (hzero : ∀ I : RatInstance, 0 < I.n → I.m = 0 → ∃ A : Allocation (Fin I.n) (Fin I.m), P I A) :
    RatInstance.HasPolytimeSelector P := by sorry

end MixedEFM.RatInstance
