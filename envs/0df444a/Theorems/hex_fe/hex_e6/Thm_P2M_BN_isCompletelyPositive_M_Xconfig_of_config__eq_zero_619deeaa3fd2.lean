-- Prove2me | Theorems.hex_fe.hex_e6.Thm_P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2
-- name    : P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:34:27.097278+00:00
-- url     : https://prove2.me/theorems/fee6969d-1ac2-5aa0-8112-452eb4708862
-- title:
--   P2 M BN is Completely Positive M Xconfig of config  eq zero 619deeaa3fd2: P2 M BN is Completely Positive M Xconfig of config  eq zero 619deeaa3fd2
-- statement:
--   If `γ = 0`, the original `M` is completely positive: enlarge, apply SC18,
--   restrict to original indices, and pass to the limit by closedness of CP.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L459-L473
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L459-L473

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2 [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) (_hγ : configγ s t ρ x = 0) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) := by sorry

alias «BN».«isCompletelyPositive_M_Xconfig_of_configγ_eq_zero» := P2M_BN_isCompletelyPositive_M_Xconfig_of_config__eq_zero_619deeaa3fd2
