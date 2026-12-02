-- Prove2me | Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le
-- name    : UnitaryProducts.norm_sub_le_of_derivWithin_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:31.447284+00:00
-- url     : https://prove2.me/theorems/f75c178e-c686-530b-bea9-bd834ef2c11d
-- title:
--   Unitary Products: norm sub le of deriv Within le
-- statement:
--   A bound on the derivative within an interval is a Lipschitz constant there:
--   $\|H(t) - H(s)\| \le L|t - s|$ on $[a, b]$. A restatement of Mathlib's
--   `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectorDistance.lean#L60-L66
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectorDistance.lean#L60-L66

module
public import Definitions.hex_51.hex_28.Def_UnitaryProducts_Approximation_MaxEntryError
public import Mathlib
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_42.hex_15.Def_UnitaryProducts_Evolution_RegulatedDuhamel
public import Definitions.hex_96.hex_6a.Def_UnitaryProducts_Spectral_ProjectorDistance
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts

theorem UnitaryProducts.norm_sub_le_of_derivWithin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H Hd : ℝ → E} {a b L : ℝ}
    (hH : ∀ t ∈ Icc a b, HasDerivWithinAt H (Hd t) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, ‖Hd t‖ ≤ L) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖H t - H s‖ ≤ L * |t - s| := by sorry
