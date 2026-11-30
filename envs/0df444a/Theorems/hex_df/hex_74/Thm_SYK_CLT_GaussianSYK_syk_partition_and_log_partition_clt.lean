-- Prove2me | Theorems.hex_df.hex_74.Thm_SYK_CLT_GaussianSYK_syk_partition_and_log_partition_clt
-- name    : SYK.CLT.GaussianSYK.syk_partition_and_log_partition_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:40.957136+00:00
-- url     : https://prove2.me/theorems/df74dcf9-ab5e-5eaf-945a-51c00df2dd55
-- title:
--   Gaussian SYK: syk partition and log partition clt
-- statement:
--   `thm:partition-clt` and `thm:free-energy-clt`, conditional on the
--   assertions of `prop:annealed-free-energy` supplied by `hFE`.
--   There exists one positive radius such that, for every $0<|\beta|<\beta_q$,
--   the relative, standardized, and centered log-partition CLTs hold with the
--   displayed limiting variance. The limiting and finite variances are positive.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean#L227-L253
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Main.lean#L227-L253

module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_32.hex_ab.Def_SYK_Main
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT SYK.CLT.GaussianSYK
noncomputable section
attribute [instance] Model.fintype Model.decidableEq Model.nonempty
variable {q : ℕ} (S : Model q)

theorem SYK.CLT.GaussianSYK.syk_partition_and_log_partition_clt (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 →
        PartitionCLTAt S hFE.ℓ β ∧ LogPartitionCLTAt S hFE.ℓ β := by sorry
