-- Prove2me | Theorems.hex_f3.hex_29.Thm_HermitekLEAN_hermite_series_locally_uniform
-- name    : HermitekLEAN.hermite_series_locally_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:06:51.30463+00:00
-- url     : https://prove2.me/theorems/f3294ab1-283c-4610-8554-24d378344c43
-- title:
--   Hermitek LEAN: hermite series locally uniform
-- statement:
--   Hermite expansions converge locally uniformly, hence are continuous.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/Hermitek/TrueLevelBasis.lean#L3858-L3907
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PhaseRetrieval/DimdPoly/Internal/Hermitek/TrueLevelBasis.lean#L3858-L3907

module
public import Definitions.hex_63.hex_7b.Def_LeanPool_PhaseRetrieval_FourierParseval
public import Definitions.hex_6c.hex_78.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite_Definitions
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Gamma
public import Definitions.hex_8e.hex_0a.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermitek_TrueLevelBasis
set_option autoImplicit true
@[expose] public section
public section
open Complex MeasureTheory Real Finset
open scoped BigOperators Topology
noncomputable section
open HermitekLEAN

theorem HermitekLEAN.hermite_series_locally_uniform :
    ∀ {k : ℕ} {G : ℂ → ℂ},
      G ∈ Hk k →
        ∃ g : ℕ → ℂ,
          G = hermiteSeries k g ∧
            Continuous G := by sorry
