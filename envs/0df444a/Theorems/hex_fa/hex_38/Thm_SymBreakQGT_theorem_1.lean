-- Prove2me | Theorems.hex_fa.hex_38.Thm_SymBreakQGT_theorem_1
-- name    : SymBreakQGT.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:51.336686+00:00
-- url     : https://prove2.me/theorems/fa38cb41-4ae5-5e13-83b4-757fb8d254b7
-- title:
--   Theorem 1 — completeness of the metric adjusted QGT family: R(ρ→ρ′) = sup{r ≥ 0 : Q^q_ρ ≥ rQ^q_ρ′ ∀q ∈ [1/2,1]} = inf_q sup{…}, else 0
-- statement:
--   **Theorem 1** (completeness of the metric adjusted QGT family; arXiv:2609.11926v3, p. 4).
--   For a compact Lie group `G`, differentiable projective unitary representations `U` on `ℂ^d`
--   and `U'` on `ℂ^{d'}`, and any states `ρ`, `ρ'`: if `Sym_G(ρ) ⊆ Sym_G(ρ')` then
--   `R(ρ → ρ') = sup{r ≥ 0 : ∀ q ∈ [1/2, 1], Q^q_ρ ≥ r Q^q_ρ'}` (14)
--   `= inf_{q ∈ [1/2, 1]} sup{r ≥ 0 : Q^q_ρ ≥ r Q^q_ρ'}` (15); otherwise `R(ρ → ρ') = 0`.
--   The tensors are taken in one basis `b` of `T_eG` for both systems.
--
--   Differences from the source:
--   - encoding: compact Lie group G → Group G with a smooth charted structure modelled on a finite-dimensional ℝ-space E (LieGroup 𝓘(ℝ, E) ∞ G) and CompactSpace G; reason: Mathlib's Lie groups; same class
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: U differentiable → MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d→d→ℂ) of the matrix entries of U; reason: differentiability of a matrix-valued map on a manifold
--   - reading: generators X_i = −i∂_iU(g(θ))|_{θ=0} in exponential coordinates g(θ) = exp(iΣθ_iA_i) → tangents of g ↦ U(g)ρU(g)† at e along an arbitrary basis b of T_eG (mfderiv), the same b for input and output; reason: Mathlib has no exponential map for abstract Lie groups; the vectors ∂_{θ_i}g(0) form a basis of T_eG and every basis arises; the orbit map ignores the projective phase
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: quantum channels (CPTP maps) on finite-dimensional systems → ℂ-linear maps with the published WildeQIT.EntBreaking.IsQuantumChannel (CP and TP); reason: standard definition; no condition added
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem 1, p. 4

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem 1** (completeness of the metric adjusted QGT family; arXiv:2609.11926v3, p. 4).
For a compact Lie group `G`, differentiable projective unitary representations `U` on `ℂ^d`
and `U'` on `ℂ^{d'}`, and any states `ρ`, `ρ'`: if `Sym_G(ρ) ⊆ Sym_G(ρ')` then
`R(ρ → ρ') = sup{r ≥ 0 : ∀ q ∈ [1/2, 1], Q^q_ρ ≥ r Q^q_ρ'}` (14)
`= inf_{q ∈ [1/2, 1]} sup{r ≥ 0 : Q^q_ρ ≥ r Q^q_ρ'}` (15); otherwise `R(ρ → ρ') = 0`.
The tensors are taken in one basis `b` of `T_eG` for both systems. -/
theorem theorem_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (hU : IsProjUnitaryRep U) (hU' : IsProjUnitaryRep U')
    (hUd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j))
    (hU'd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) (hρ : IsState ρ) (hρ' : IsState ρ') :
    (Sym U ρ ⊆ Sym U' ρ' →
      convRate U U' ρ ρ' = supRatioFamily (QGTU 𝓘(ℝ, E) U ρ b) (QGTU 𝓘(ℝ, E) U' ρ' b) ∧
      convRate U U' ρ ρ' =
        ⨅ q ∈ Set.Icc (1 / 2 : ℝ) 1, supRatio (QGTU 𝓘(ℝ, E) U ρ b q) (QGTU 𝓘(ℝ, E) U' ρ' b q)) ∧
    (¬ Sym U ρ ⊆ Sym U' ρ' → convRate U U' ρ ρ' = 0) := by sorry

end SymBreakQGT
