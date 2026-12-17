-- Prove2me | Theorems.hex_e2.hex_2d.Thm_GlobalTheory_LineForm_ChernFibre_evalF_sum_C_mul
-- name    : GlobalTheory.LineForm.ChernFibre.evalF_sum_C_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:33.550529+00:00
-- url     : https://prove2.me/theorems/e22d881f-3a21-5293-8698-d3e26c5bc2b5
-- title:
--   Chern Fibre: eval F sum C mul
-- statement:
--   The Chern Fibre construction uses the eval F sum C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSumSmul.lean#L131-L138

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Definitions.hex_39.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSumSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.ChernFibre

theorem GlobalTheory.LineForm.ChernFibre.evalF_sum_C_mul {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) {ι κ : Type} (w : ι → A.Pt → Ev n)
    (S : Finset κ) (r : κ → ℝ) (P : κ → MvPolynomial ι ℝ) :
    evalF A w (∑ a ∈ S, C (r a) * P a) = ∑ a ∈ S, ((r a : ℝ) : ℂ) • evalF A w (P a) := by sorry
