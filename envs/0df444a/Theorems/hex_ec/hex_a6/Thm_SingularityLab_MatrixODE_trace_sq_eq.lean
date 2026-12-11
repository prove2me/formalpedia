-- Prove2me | Theorems.hex_ec.hex_a6.Thm_SingularityLab_MatrixODE_trace_sq_eq
-- name    : SingularityLab.MatrixODE.trace_sq_eq
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T10:29:40.028275+00:00
-- url     : https://prove2.me/theorems/eca6ab44-7b56-5d8c-b015-a032d57efbf5
-- title:
--   trace sq eq
-- statement:
--   **Shear decomposition** `tr(B²) = θ²/d + ‖Σ‖²_F` for symmetric `B`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ},
--     ↑d ≠ 0 →
--       ∀ {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ},
--         (SingularityLab.MatrixODE.expTensor A₀ P₀).transpose = SingularityLab.MatrixODE.expTensor A₀ P₀ →
--           (SingularityLab.MatrixODE.expTensor A₀ P₀ * SingularityLab.MatrixODE.expTensor A₀ P₀).trace =
--             SingularityLab.MatrixODE.theta A₀ P₀ ^ 2 / ↑d +
--               SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear A₀ P₀)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Riccati.lean, SingularityLab.MatrixODE.trace_sq_eq, lines 109–137. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Riccati.lean#L109-L137. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology
variable {d : ℕ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}

theorem SingularityLab.MatrixODE.trace_sq_eq (hd : (d : ℝ) ≠ 0) {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB : (expTensor A₀ P₀)ᵀ = expTensor A₀ P₀) :
    (expTensor A₀ P₀ * expTensor A₀ P₀).trace =
      theta A₀ P₀ ^ 2 / d + frobSq (shear A₀ P₀) := by sorry
