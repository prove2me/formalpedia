-- Prove2me | Theorems.hex_ef.hex_57.Thm_pairFun_apply
-- name    : pairFun_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:44:35.508076+00:00
-- url     : https://prove2.me/theorems/ef57b350-279f-40fd-b542-ef3a8f8573e5
-- title:
--   pair Fun apply: pair Fun apply
-- statement:
--   The pair Fun apply construction uses the pair Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L993-L995
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L993-L995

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

theorem pairFun_apply {n : ℕ} (u v : Fin n → L2N) (ω : Fin n → ℂ) (T : L2N →L[ℂ] L2N) :
    pairFun u v ω T = ∑ i, ω i * ⟪u i, T (v i)⟫_ℂ := by sorry
