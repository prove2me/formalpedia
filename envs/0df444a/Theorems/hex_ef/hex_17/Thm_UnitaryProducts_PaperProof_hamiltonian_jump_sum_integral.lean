-- Prove2me | Theorems.hex_ef.hex_17.Thm_UnitaryProducts_PaperProof_hamiltonian_jump_sum_integral
-- name    : UnitaryProducts.PaperProof.hamiltonian_jump_sum_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:32.280185+00:00
-- url     : https://prove2.me/theorems/ef172b27-f957-57cc-b686-009f2de6e0e1
-- title:
--   Paper Proof: hamiltonian jump sum integral
-- statement:
--   the affine jump bound in Theorem 4.4: the three-term jump decomposition on each affine
--   cell, using its mean derivative at both ends and Lemma A.3 on the self-curve.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropJumps.lean#L97-L133
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropJumps.lean#L97-L133

module
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.hamiltonian_jump_sum_integral [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hd : ∀ s ∈ K, HasDerivWithinAt H (Hd s) K s)
    {h w : ℝ} (hlip : ∀ s ∈ K, ∀ t ∈ K, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w) :
    (∑ j ∈ Finset.Icc 1 T, ‖unitClockJump H Hd T j‖) ≤
      (1 / T : ℝ) * (frameBound w * h + (2 * frameLip w) * unitSupNorm Hd ^ 2) := by sorry
