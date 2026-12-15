-- Prove2me | Theorems.hex_e3.hex_68.Thm_BrownOzawa268_approximate
-- name    : BrownOzawa268.approximate
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:43.814968+00:00
-- url     : https://prove2.me/theorems/e368c8fd-e499-596f-acf4-b7fc894aadf0
-- title:
--   Følner sets give finitely supported positive definite approximations
-- statement:
--   Let $G$ be a group (no topology; a discrete group). Assume $G$ satisfies the (one-sided) Følner condition `Folner G`: for every finite $E \subseteq G$ and $\varepsilon > 0$ there is a nonempty finite $F \subseteq G$ with $|F \setminus gF| < \varepsilon |F|$ for all $g \in E$. Then for every finite $E \subseteq G$ and $\varepsilon > 0$ there is $u : G \to \mathbb{C}$ with $u(1) = 1$, finite support, $u$ positive definite, and $|u(g) - 1| < \varepsilon$ for all $g \in E$. `PositiveDefinite u` means that for every $n$ and $g_1, \dots, g_n \in G$ the matrix $\bigl(u(g_i^{-1} g_j)\bigr)_{i,j}$ is positive semidefinite.
--
--   _Role:_ the quantitative form of Theorem 2.6.8 (Følner condition implies approximation by positive definite functions).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 2.6.8. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 2.6.8

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

theorem BrownOzawa268.approximate (h : Folner G) (E : Finset G) {ε : ℝ} (he : 0 < ε) :
    ∃ u : G → ℂ, u 1 = 1 ∧ (Function.support u).Finite ∧ PositiveDefinite u ∧
      ∀ g ∈ E, dist (u g) 1 < ε := by sorry
