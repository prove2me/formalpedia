-- Prove2me | Theorems.hex_e9.hex_90.Thm_GlobalTheory_LineForm_ofValues_mul_ofValues_eq_zero
-- name    : GlobalTheory.LineForm.ofValues_mul_ofValues_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:27:06.162271+00:00
-- url     : https://prove2.me/theorems/e9904622-0f4b-5a07-9ffc-d9106e8dcfe2
-- title:
--   Line Form: of Values mul of Values eq zero
-- statement:
--   The Line Form construction uses the of Values mul of Values eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameFormNormSqEq.lean#L90-L107

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormSqZero
import Definitions.hex_42.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameFormNormSqEq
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
open scoped ComplexOrder
open GlobalTheory.HermFrame Filter Topology ComplexConjugate
open GlobalTheory GlobalTheory.LineForm

theorem GlobalTheory.LineForm.ofValues_mul_ofValues_eq_zero {n : ℕ} (u u' w w' : ReciprocityTheory.L2DbarEstimates.V n → ℂ) (c : ℂ) :
    ((ofValues (fun ξ η => c * (u ξ * u' η)) : Ev n) : Alt n) *
      (((ofValues (fun ξ η => u ξ * w' η) : Ev n) : Alt n) +
        ((ofValues (fun ξ η => w ξ * u' η) : Ev n) : Alt n)) = 0 := by sorry
