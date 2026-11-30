-- Prove2me | Theorems.hex_e4.hex_e9.Thm_SphereOddDegree_isOddMap_iff
-- name    : SphereOddDegree.isOddMap_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:02.855894+00:00
-- url     : https://prove2.me/theorems/e4e94ca1-fcf8-42d4-9fa0-472da9f75764
-- title:
--   Sphere Odd Degree: is Odd Map iff
-- statement:
--   `IsOddMap f` unfolds to the pointwise oddness condition `f (-x) = - f x`.
--   This restatement is convenient for `rw`/`simp` even though it holds by `rfl`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Basic.lean#L28-L30
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Basic.lean#L28-L30

import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
set_option autoImplicit true
noncomputable section
open Metric
open SphereOddDegree

theorem SphereOddDegree.isOddMap_iff {n : ℕ} {f : C(Sphere n, Sphere n)} :
    IsOddMap f ↔ ∀ x : Sphere n, f (-x) = - f x := by sorry
