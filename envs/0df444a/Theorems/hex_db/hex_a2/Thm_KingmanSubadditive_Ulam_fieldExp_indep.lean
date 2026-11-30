-- Prove2me | Theorems.hex_db.hex_a2.Thm_KingmanSubadditive_Ulam_fieldExp_indep
-- name    : KingmanSubadditive.Ulam.fieldExp_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:57.576899+00:00
-- url     : https://prove2.me/theorems/dba2a6e7-7dcd-5bb9-89c7-3091cb46e43c
-- title:
--   Independence of the Bernoulli lattice field on disjoint sets of cells
-- statement:
--   Let $A$ and $B$ be disjoint sets of cells of the $W\times W$ grid, let $F$ depend only on the occupation of the cells of $A$, and let $G$ depend only on the cells of $B$. Then under the Bernoulli($p$) field (each cell occupied independently with probability $p$)
--   $$E_{W,p}[F\,G]=E_{W,p}[F]\;E_{W,p}[G].$$
--
--   This is the product structure of the field: the lattice analogue of the independence of a Poisson process on disjoint regions, which makes the increments of the greedy path independent.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem fieldExp_indep (W : ℕ) (p : ℝ) (A B : Finset (Fin W × Fin W)) (hAB : Disjoint A B)
    (F G : GridConfig W → ℝ)
    (hF : ∀ ω ω' : GridConfig W, (∀ c ∈ A, ω c = ω' c) → F ω = F ω')
    (hG : ∀ ω ω' : GridConfig W, (∀ c ∈ B, ω c = ω' c) → G ω = G ω') :
    fieldExp W p (fun ω => F ω * G ω) = fieldExp W p F * fieldExp W p G := by sorry

end KingmanSubadditive.Ulam
