-- Prove2me | Theorems.hex_ee.hex_8a.Thm_CoupledMinMaxHardness_proposition_B_2
-- name    : CoupledMinMaxHardness.proposition_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:14.003647+00:00
-- url     : https://prove2.me/theorems/ee8a6372-5376-55b7-913c-3a0c06487678
-- title:
--   Proposition B.2 (corrected: b : [0,1]^d → ℝ^n) — with ν = 0, QuasiVI, LR-LocalMinMax and GDAFixedPoint may lack solutions; Kakutani always has one, possibly irrational
-- statement:
--   (1) There is a QuasiVI circuit instance satisfying every promise of Problem 8 except $\nu>0$, with $\nu=0$, that has no solution $z$ (real or rational). (2) There is an LR-LocalMinMax circuit instance with $\nu=0$ satisfying all promises of Problems 1-2 and the independent-constraint promise $K_1(y),K_2(x)\neq\emptyset$, without any $(\epsilon,\delta,0)$-solution. (3) There is a GDAFixedPoint circuit instance with $\nu=0$ satisfying all promises of Problem 3 and the independent-constraint promise, without any $\alpha$-approximate fixed point. (4) For all data $A,b$ that are $L$-Lipschitz with $Q(z)\neq\emptyset$ on the cube, some $z$ satisfies $z\in Q(z)$. (5) There is a Kakutani circuit instance (Problem 9) with $\nu=0$ that has a solution, and every solution has an irrational coordinate.
--
--   Differences from the source:
--   - reading: algebraic circuits: a directed acyclic graph with gates {+, ∗, max, ×c}, also described with out-degree one and as a tree (p. 24) → straight-line circuits whose gates may be reused, with gates +, ∗, max, ×c and rational constant leaves, well-behaved (at most log₂ size(C) multiplications on any path to an output); reason: the paper adopts the model of Fearnley et al. (footnote 11), whose circuits are DAGs with constants; the affine gradients Dx + c of the paper's own reductions (p. 46) need constants
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
--   - generalization: Kakutani always admits a solution (instances given by circuits) → every A, b with the Lipschitz and nonemptiness promises of Problem 9 have z ∈ Q(z), circuit-computed or not; reason: the proof (p. 34) uses only these properties; circuit instances are a special case
--   - reading: (potentially irrational) solution → clause (5): a promise-satisfying Kakutani instance with ν = 0 whose solutions all have an irrational coordinate; reason: the proof (pp. 34-35) shows 'All solutions might be irrational' by an example
-- source:
--   arXiv:2411.03248v3, Proposition B.2, p. 26 (proof pp. 34-35)

import Mathlib
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Proposition B.2** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3,
Proposition B.2, p. 26, proved pp. 34-35). "QuasiVI, LR-LocalMinMax, and GDAFixedPoint with ν = 0
do not always admit a solution. On the other hand, Kakutani always admits a (potentially
irrational) solution even when ν = 0."

1. There is a QuasiVI instance satisfying every promise of Problem 8 except `ν > 0`, with `ν = 0`,
   that has no solution (real or rational).
2. There is an LR-LocalMinMax instance with independent constraints (`K₁(y), K₂(x) ≠ ∅`) and
   `ν = 0`, satisfying every promise of Problems 1-2, without any `(ϵ, δ, 0)`-solution.
3. There is a GDAFixedPoint instance with independent constraints and `ν = 0`, satisfying every
   promise of Problem 3, without any `α`-approximate fixed point.
4. For all data `A, b` that are `L`-Lipschitz with `Q(z) ≠ ∅` on the cube (Problem 9), there is
   `z` with `z ∈ Q(z)`.
5. There is a Kakutani instance (Problem 9) with `ν = 0` that has a solution, all of whose solutions
   have an irrational coordinate.

**Formalization Note** Instances 1-3 and 5 are circuit instances; clause 4 holds for all
real-valued data with the Lipschitz and nonemptiness promises of Problem 9, which includes every
circuit instance. -/
theorem proposition_B_2 :
    (∃ I : QVIInst, I.Promised ∧ I.ν = 0 ∧ ¬ ∃ z : Fin I.d → ℝ, I.toFun.IsSol I.ε 0 z) ∧
    (∃ I : LMMInst, I.Base ∧ I.ν = 0 ∧ I.toMMCore.Indep ∧
      ¬ ∃ x y : Fin I.d → ℝ, I.IsSol x y) ∧
    (∃ I : GDAInst, I.Base ∧ I.ν = 0 ∧ I.toMMCore.Indep ∧
      ¬ ∃ x y : Fin I.d → ℝ, I.IsSol x y) ∧
    (∀ (d n : ℕ) (P : QVIFun d n) (L : ℝ), P.KakutaniPromise L → ∃ z, P.IsFixed 0 z) ∧
    (∃ I : KakInst, I.Promised ∧ I.ν = 0 ∧ (∃ z, I.toFun.IsFixed 0 z) ∧
      ∀ z, I.toFun.IsFixed 0 z → ∃ i, z i ∉ Set.range ((↑) : ℚ → ℝ)) := by sorry

end CoupledMinMaxHardness
