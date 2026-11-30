-- Prove2me | Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
-- name    : Complex.mvBeta_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:36:16.019557+00:00
-- url     : https://prove2.me/theorems/f06b2ae9-a013-55ae-823e-784eca58e021
-- title:
--   Complex: mv Beta of Real
-- statement:
--   The complex multivariate beta function specializes to the real one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L31-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L31-L33

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.mvBeta_ofReal (b : ι → ℝ) :
    mvBeta (fun i ↦ (b i : ℂ)) = (mvRealBeta b : ℂ) := by sorry
