-- Prove2me | Theorems.hex_e0.hex_e6.Thm_ProbabilityTheory_mvRealBeta_pos
-- name    : ProbabilityTheory.mvRealBeta_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:58.186539+00:00
-- url     : https://prove2.me/theorems/e0e6b213-80b3-5c2a-b0ad-06a1e1630eab
-- title:
--   Probability Theory: mv Real Beta pos
-- statement:
--   `mvRealBeta` is positive on `mvRealBetaDomain`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Real.lean#L31-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Real.lean#L31-L34

module
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open ProbabilityTheory
open Real
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.mvRealBeta_pos [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    0 < mvRealBeta b := by sorry
