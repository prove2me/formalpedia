-- Prove2me | Theorems.hex_fc.hex_10.Thm_Auto_constantNReduction
-- name    : Auto.constantNReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:48.325133+00:00
-- url     : https://prove2.me/theorems/fc1087b3-f0f4-56c5-8c28-d9b267f164d8
-- title:
--   Auto: constant NReduction
-- statement:
--   **Lemma (constant $C_{\text{lem:N-reduction}}$).**
--
--   $$
--   C_{\text{lem:N-reduction}}
--   <\tfrac35 2^{75}<2^{75}.
--   $$
--
--   See also `Auto.nReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6064-L6070
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6064-L6070

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.constantNReduction : C_nReduction < (3 / 5 : ℝ) * (2 : ℝ) ^ (75 : ℕ) := by sorry
