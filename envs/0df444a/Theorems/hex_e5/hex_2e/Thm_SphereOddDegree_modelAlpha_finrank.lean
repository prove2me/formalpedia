-- Prove2me | Theorems.hex_e5.hex_2e.Thm_SphereOddDegree_modelAlpha_finrank
-- name    : SphereOddDegree.modelAlpha_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:27.704235+00:00
-- url     : https://prove2.me/theorems/e52e5af1-7127-58ee-bf2b-9bf24b79f655
-- title:
--   Sphere Odd Degree: model Alpha finrank
-- statement:
--   **Total dimension.** The model ring `F₂[α]/(αⁿ⁺¹)` is a free `F₂`-module of
--   rank `n + 1`, matching `Σₖ dim_{F₂} Hᵏ(RPⁿ; F₂) = n + 1` (one class in each degree
--   `0, 1, …, n`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L116-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingModel.lean#L116-L123

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
set_option autoImplicit true
open Polynomial
open SphereOddDegree

theorem SphereOddDegree.modelAlpha_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (RPnCohomologyRingModel n) = n + 1 := by sorry
