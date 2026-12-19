-- Prove2me | Theorems.hex_f5.hex_47.Thm_ProperEqExtensive_Sec21_seqPoly_eq_hull
-- name    : ProperEqExtensive.Sec21.seqPoly_eq_hull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:33:38.618008+00:00
-- url     : https://prove2.me/theorems/f5479083-b4e2-51e4-a2ec-5a72da20b85e
-- title:
--   The sequence-form polytope is the convex hull of pure strategies
-- statement:
--   The sequence-form polytope is the convex hull of the pure sequence-form strategies (Romanovskii 1962, von Stengel 1996).
--
--   Let a tree-form decision problem have sequences $\Sigma$, decision points $J$, parent sequences $p_j$ and actions $A_j$. Let
--
--   $$
--   X=\Big\{x\in\mathbb R^{\Sigma}:\ x[\varnothing]=1,\ \ x[p_j]=\sum_{a\in A_j}x[ja]\ \ (j\in J),\ \ x\ge0\Big\}
--   $$
--
--   be the polytope given by the linear constraints of Section 2.1, and let $S=X\cap\{0,1\}^{\Sigma}$ be the set of pure sequence-form strategies. Then
--
--   $$
--   X=\operatorname{conv}S.
--   $$
--
--   Section 2.1 of the source recalls that "Romanovskii [1962] and von Stengel [1996] showed that $X_i$ for player $i$ can be described by a system of linear constraints". It also identifies the pure strategies with the vertices of $X$, which is how extensive-form games become polytope games. This theorem is the identity behind that description: the constraint polytope is exactly the convex hull of the pure strategies.
--
--   **Formalization Note** $X$ is `TFDP.seqPoly` and $S$ is `TFDP.pure`, from the platform definition `ProperEqExtensive_Seq`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 6 (PDF p. 8): sequence form and the constraint system 'x_i[∅]=1, x_i[p_j]=Σ_{a∈A_j} x_i[ja], x_i[σ]≥0' (Romanovskii 1962; von Stengel 1996); X = conv S (Section 4, p. 9).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem seqPoly_eq_hull (T : TFDP) :
    T.seqPoly = convexHull ℝ (↑T.pure : Set (Fin T.m → ℝ)) := by sorry

end ProperEqExtensive.Sec21
