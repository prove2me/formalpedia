-- Prove2me | Theorems.hex_f4.hex_a7.Thm_GlobalTheory_JetPlaceBound_factor_norm
-- name    : GlobalTheory.JetPlaceBound.factor_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:19:33.163733+00:00
-- url     : https://prove2.me/theorems/f4a7ea8c-f6c7-5ebe-b6d0-7c7f223dcb37
-- title:
--   Jet Place Bound: factor norm
-- statement:
--   The Jet Place Bound construction uses the factor norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionRankBoundSetup.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunctionRankBoundSetup.lean#L43-L52

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
import Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionRankBoundSetup
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.JetPlaceBound

theorem GlobalTheory.JetPlaceBound.factor_norm {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.PosDef) (N : ℕ) (χ : ℂ) (hχ : ‖χ‖ = 1)
    (z l : Fin g → ℂ) :
    ‖(χ * Complex.exp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l)) ^ N‖ ^ 2 *
      Real.exp (-(Real.pi * N * (hermForm Hm (z + l) (z + l)).re)) =
      Real.exp (-(Real.pi * N * (hermForm Hm z z).re)) := by sorry
