-- Prove2me | Theorems.hex_e4.hex_f1.Thm_LoeffenRenaud2010_Bridges_right_liminf_along_decreasing_sequence
-- name    : LoeffenRenaud2010.Bridges.right_liminf_along_decreasing_sequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:55:22.632484+00:00
-- url     : https://prove2.me/theorems/e4f12160-188e-59f0-bc1b-7a2768f37535
-- title:
--   A right liminf is realised along a strictly decreasing sequence
-- statement:
--   Extract a strictly increasing subsequence of reciprocals from a positive sequence tending to zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_liminf_along_decreasing_sequence (g : ℝ → EReal) :
    ∃ b : ℕ → ℝ, StrictAnti b ∧ (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun n => g (b n)) atTop (𝓝 (liminf g (𝓝[>] (0 : ℝ)))) := by
  sorry
