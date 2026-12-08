-- Prove2me | Theorems.hex_fb.hex_e8.Thm_SymBreakQGT_activation_eq_55_57
-- name    : SymBreakQGT.activation_eq_55_57
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:03:59.683366+00:00
-- url     : https://prove2.me/theorems/fbe8701d-d943-5c02-ae5d-4a5abfe13688
-- title:
--   Eqs. (55)-(57) — asymmetry activation: r₁(q) + r₂(q) = 1/2, R(ρ₁→σ) = 1/4, R(ρ₂→σ) = 0, R(ρ₁⊗ρ₂→σ) = 1/2
-- statement:
--   **Asymmetry activation, Eqs. (55)-(57)** (arXiv:2609.11926v3, Section V, p. 8). For `G = U(1)`,
--   the qubit states `ρ₁`, `ρ₂` (41) (`H₁ = H₂ = |1⟩⟨1|`) and the qutrit state `σ` (36)
--   (`H = |1⟩⟨1| + 2|2⟩⟨2|`), with `r_i(q) = Q^q_{ρ_i}/Q^q_σ` (52): `r₁(q) + r₂(q) = 1/2` for all
--   `q ∈ [1/2, 1)` (55); `R(ρ₁ → σ) = 1/4`, `R(ρ₂ → σ) = 0` (56) and `R(ρ₁ ⊗ ρ₂ → σ) = 1/2` (57),
--   the latter for the collective action `H₁ ⊗ I + I ⊗ H₂`.
--
--   Differences from the source:
--   - encoding: G = U(1) with U(e^{iθ}) = e^{−iHθ} → Mathlib's Circle; the QGT is taken along the tangent vector of θ ↦ e^{iθ} at 0 (thetaTangent); reason: the coordinate θ of (E.1)
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: ρ₁ ⊗ ρ₂ with the collective action H₁ ⊗ I + I ⊗ H₂ → Kronecker product on Fin 2 × Fin 2 with twoQubitRep; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Asymmetry activation, Eqs. (55)-(57) (Section V, p. 8), p. 8

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_49.hex_48.Def_SymBreakQGT_Examples

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Asymmetry activation, Eqs. (55)-(57)** (arXiv:2609.11926v3, Section V, p. 8). For `G = U(1)`,
the qubit states `ρ₁`, `ρ₂` (41) (`H₁ = H₂ = |1⟩⟨1|`) and the qutrit state `σ` (36)
(`H = |1⟩⟨1| + 2|2⟩⟨2|`), with `r_i(q) = Q^q_{ρ_i}/Q^q_σ` (52): `r₁(q) + r₂(q) = 1/2` for all
`q ∈ [1/2, 1)` (55); `R(ρ₁ → σ) = 1/4`, `R(ρ₂ → σ) = 0` (56) and `R(ρ₁ ⊗ ρ₂ → σ) = 1/2` (57),
the latter for the collective action `H₁ ⊗ I + I ⊗ H₂`. -/
theorem activation_eq_55_57 :
    (∀ q ∈ Set.Ico (1 / 2 : ℝ) 1,
      (scalarQGT qubitRep rho1 q / scalarQGT qutritRep sigmaClock q).re +
        (scalarQGT qubitRep rho2 q / scalarQGT qutritRep sigmaClock q).re = 1 / 2) ∧
    convRate qubitRep qutritRep rho1 sigmaClock = ENNReal.ofReal (1 / 4) ∧
    convRate qubitRep qutritRep rho2 sigmaClock = 0 ∧
    convRate twoQubitRep qutritRep (Matrix.kroneckerMap (· * ·) rho1 rho2) sigmaClock =
      ENNReal.ofReal (1 / 2) := by sorry

end SymBreakQGT
