-- Prove2me | Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
-- name    : UnitaryProducts.Paper.HasLipschitzDerivative.continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:17:28.22409+00:00
-- url     : https://prove2.me/theorems/dff03a8f-a09a-5d3e-97ef-fec9b38343d9
-- title:
--   Has Lipschitz Derivative: continuous On
-- statement:
--   The differentiability in Theorem 4.2 gives the continuity needed for evolution.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L77-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L77-L79

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.HasLipschitzDerivative.continuousOn {H Hd : ℝ → 𝕄} {L : ℝ}
    (h : HasLipschitzDerivative H Hd L) : ContinuousOn H (Icc 0 1) := by sorry
