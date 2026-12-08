-- Prove2me | Theorems.hex_ed.hex_e4.Thm_SymBreakQGT_corollary_3
-- name    : SymBreakQGT.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:02:05.712633+00:00
-- url     : https://prove2.me/theorems/ede49b82-f9e7-5b4b-aa21-9fa460f12aa9
-- title:
--   Corollary 3 — distillation into a pure target: R(ρ→ϕ) = sup{r ≥ 0 : Q^1_ρ ≥ rQ^1_ϕ}
-- statement:
--   **Corollary 3** (arXiv:2609.11926v3, p. 5). For an arbitrary state `ρ` and a pure state `ϕ`
--   with `Sym_G(ρ) ⊆ Sym_G(ϕ)`, `R(ρ → ϕ) = sup{r ≥ 0 : Q^1_ρ ≥ r Q^1_ϕ}` (21).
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
--   - encoding: ϕ pure → IsState ϕ and ϕ² = ϕ; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Corollary 3, p. 5

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Corollary 3** (arXiv:2609.11926v3, p. 5). For an arbitrary state `ρ` and a pure state `ϕ`
with `Sym_G(ρ) ⊆ Sym_G(ϕ)`, `R(ρ → ϕ) = sup{r ≥ 0 : Q^1_ρ ≥ r Q^1_ϕ}` (21). -/
theorem corollary_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (hU : IsProjUnitaryRep U) (hU' : IsProjUnitaryRep U')
    (hUd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j))
    (hU'd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (ρ : Matrix d d ℂ) (ϕ : Matrix d' d' ℂ) (hρ : IsState ρ) (hϕ : IsState ϕ)
    (hϕpure : ϕ * ϕ = ϕ) (hsym : Sym U ρ ⊆ Sym U' ϕ) :
    convRate U U' ρ ϕ = supRatio (QGTU 𝓘(ℝ, E) U ρ b 1) (QGTU 𝓘(ℝ, E) U' ϕ b 1) := by sorry

end SymBreakQGT
