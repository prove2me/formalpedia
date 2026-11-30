-- Prove2me | Theorems.hex_dd.hex_75.Thm_div_left_injective_u2080__p2m_b04a3545c62b
-- name    : div_left_injective_u2080__p2m_b04a3545c62b
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:03.850221+00:00
-- url     : https://prove2.me/theorems/dd751cd5-d95b-4f6d-b273-1b669b6da97d
-- title:
--   div left injective
-- statement:
--   The source theorem `div_left_injective₀` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Algebra.lean#L19-L23

import Mathlib.LinearAlgebra.Dimension.Finite

theorem div_left_injective_u2080__p2m_b04a3545c62b {G₀ : Type*} [CommGroupWithZero G₀] {c : G₀} (hc : c ≠ 0) :
    Function.Injective fun x ↦ x / c := by sorry
