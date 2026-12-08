-- Prove2me | Theorems.hex_de.hex_3e.Thm_SymBreakQGT_theorem_B_5
-- name    : SymBreakQGT.theorem_B_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:16.544287+00:00
-- url     : https://prove2.me/theorems/de3ecb4e-449b-5d79-973c-f2cb33c04847
-- title:
--   Theorem B.5 — converse part: an achievable rate r forces Q^q_ρ ≥ rQ^q_ρ′ for all q ∈ [1/2,1]; R(ρ→ρ′) ≤ sup{…}
-- statement:
--   **Theorem B.5** (converse part; arXiv:2609.11926v3, SM p. 16). Let `U`, `U'` be (nonprojective,
--   differentiable) unitary representations of a compact Lie group `G` on `ℂ^d`, `ℂ^{d'}` and `ρ`,
--   `ρ'` arbitrary states. If for some `r > 0` there are G-covariant channels `E_n` with
--   `‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊rn⌋}‖₁ → 0` (B.80), then `Q^q_ρ ≥ r Q^q_ρ'` for all `q ∈ [1/2, 1]` (B.81).
--   Consequently `R(ρ → ρ') ≤ sup{r ≥ 0 | ∀ q ∈ [1/2, 1], Q^q_ρ ≥ r Q^q_ρ'}` (B.82).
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
--   - reading: (nonprojective) unitary representations → IsUnitaryRep and differentiable; reason: the standing assumption of Section II A (p. 2); continuous representations of Lie groups are smooth
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem B.5, SM p. 16 (PDF 26)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem B.5** (converse part; arXiv:2609.11926v3, SM p. 16). Let `U`, `U'` be (nonprojective,
differentiable) unitary representations of a compact Lie group `G` on `ℂ^d`, `ℂ^{d'}` and `ρ`,
`ρ'` arbitrary states. If for some `r > 0` there are G-covariant channels `E_n` with
`‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊rn⌋}‖₁ → 0` (B.80), then `Q^q_ρ ≥ r Q^q_ρ'` for all `q ∈ [1/2, 1]` (B.81).
Consequently `R(ρ → ρ') ≤ sup{r ≥ 0 | ∀ q ∈ [1/2, 1], Q^q_ρ ≥ r Q^q_ρ'}` (B.82). -/
theorem theorem_B_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (hU : IsUnitaryRep U) (hU' : IsUnitaryRep U')
    (hUd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j))
    (hU'd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) (hρ : IsState ρ) (hρ' : IsState ρ') :
    (∀ r : ℝ, IsAchievableRate U U' ρ ρ' r →
      ∀ q ∈ Set.Icc (1 / 2 : ℝ) 1,
        (QGTU 𝓘(ℝ, E) U ρ b q - (r : ℂ) • QGTU 𝓘(ℝ, E) U' ρ' b q).PosSemidef) ∧
    convRate U U' ρ ρ' ≤ supRatioFamily (QGTU 𝓘(ℝ, E) U ρ b) (QGTU 𝓘(ℝ, E) U' ρ' b) := by sorry

end SymBreakQGT
