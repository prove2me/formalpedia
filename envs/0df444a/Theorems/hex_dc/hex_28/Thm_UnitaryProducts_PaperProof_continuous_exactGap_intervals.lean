-- Prove2me | Theorems.hex_dc.hex_28.Thm_UnitaryProducts_PaperProof_continuous_exactGap_intervals
-- name    : UnitaryProducts.PaperProof.continuous_exactGap_intervals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:03.035645+00:00
-- url     : https://prove2.me/theorems/dc285e77-c5a4-552e-977b-56ceae2bf9a6
-- title:
--   Paper Proof: continuous exact Gap intervals
-- statement:
--   Section 4.3: a continuous Hermitian path and continuous interval endpoints
--   which are never eigenvalues have a continuous exact band gap. Weyl's inequality
--   makes each ordered eigenvalue continuous; the selected indices are locally constant.
--   The minimum of their finitely many pairwise distances is therefore continuous.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L257-L346
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkBands.lean#L257-L346

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
set_option maxHeartbeats 1600000
omit [NeZero d]

theorem UnitaryProducts.PaperProof.continuous_exactGap_intervals (H : ℝ → 𝕄)
    (hH : ∀ s ∈ K, (H s).IsHermitian) (hc : ContinuousOn H K)
    (α β : ℝ → ℝ) (hα : ContinuousOn α K) (hβ : ContinuousOn β K)
    (hoff : ∀ s ∈ K, α s ∉ spectrum ℝ (H s) ∧ β s ∉ spectrum ℝ (H s)) :
    ContinuousOn (exactGap H hH (fun s ↦ Ioo (α s) (β s))) K := by sorry
