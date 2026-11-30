-- Prove2me | Theorems.hex_f1.hex_a7.Thm_norm_pairFun_rankOne_sub_le
-- name    : norm_pairFun_rankOne_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:04.90788+00:00
-- url     : https://prove2.me/theorems/f1a75eaf-09dc-556a-b10b-2ef208accce6
-- title:
--   norm pair Fun rank One sub le: norm pair Fun rank One sub le
-- statement:
--   The norm pair Fun rank One sub le construction uses the norm pair Fun rank One sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1003-L1014
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1003-L1014

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem norm_pairFun_rankOne_sub_le {n : ℕ} {u v : Fin n → L2N} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) {ω : Fin n → ℂ} (hω : ∀ i, ‖ω i‖ ≤ 1) (a b : L2N) :
    ‖pairFun u v ω (rankOne a) - pairFun u v ω (rankOne b)‖ ≤ ‖a - b‖ * ‖a‖ + ‖b‖ * ‖a - b‖ := by sorry
