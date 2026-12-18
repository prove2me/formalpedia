-- Prove2me | Theorems.hex_ec.hex_fd.Thm_P2M_GlobalTheory_FibVan_pow_succ_of_sq_zero__654a76d55376
-- name    : P2M_GlobalTheory_FibVan_pow_succ_of_sq_zero__654a76d55376
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:36:58.590778+00:00
-- url     : https://prove2.me/theorems/ecfdffeb-9d98-5a3d-a447-ef16c6c21bae
-- title:
--   P2 M Global Theory Fib Van pow succ of sq zero  654a76d55376: P2 M Global Theory Fib Van pow succ of sq zero  654a76d55376
-- statement:
--   The P2 M Global Theory Fib Van pow succ of sq zero  654a76d55376 construction uses the P2 M Global Theory Fib Van pow succ of sq zero  654a76d55376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L171-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullSecond.lean#L171-L180

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecond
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
noncomputable section
open GlobalTheory GlobalTheory.FibVan

theorem P2M_GlobalTheory_FibVan_pow_succ_of_sq_zero__654a76d55376 {R : Type} [CommRing R] (t ω : R) (n : ℕ) :
    ∃ r : R, t ^ (n + 1) = (t + ω) ^ (n + 1) - ((n : R) + 1) * (ω * (t + ω) ^ n) + ω * ω * r := by sorry

alias «GlobalTheory».«FibVan».«pow_succ_of_sq_zero'» := P2M_GlobalTheory_FibVan_pow_succ_of_sq_zero__654a76d55376
