-- Prove2me | Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
-- name    : Complex.isOpen_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:54.079059+00:00
-- url     : https://prove2.me/theorems/ed6bb23c-b103-55a2-aef3-17b0b461e8c2
-- title:
--   Complex: is Open mv Beta Convergent
-- statement:
--   The ordinary Dirichlet convergence region is open.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L35-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L35-L42

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.isOpen_mvBetaConvergent : IsOpen (mvBetaConvergent : Set (ι → ℂ)) := by sorry
