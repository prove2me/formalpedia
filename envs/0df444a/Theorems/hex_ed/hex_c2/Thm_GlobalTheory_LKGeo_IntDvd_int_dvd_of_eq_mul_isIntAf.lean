-- Prove2me | Theorems.hex_ed.hex_c2.Thm_GlobalTheory_LKGeo_IntDvd_int_dvd_of_eq_mul_isIntAf
-- name    : GlobalTheory.LKGeo.IntDvd.int_dvd_of_eq_mul_isIntAf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:17.645338+00:00
-- url     : https://prove2.me/theorems/edc28da1-b5e5-5457-a36d-dcc431676fa1
-- title:
--   Int Dvd: int dvd of eq mul is Int Af
-- statement:
--   The Int Dvd construction uses the int dvd of eq mul is Int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntDvdOfEqNatMulIntegralAdeleAwayFromP.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntDvdOfEqNatMulIntegralAdeleAwayFromP.lean#L72-L79

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_d7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.IntDvd
open IsDedekindDomain HeightOneSpectrum

theorem GlobalTheory.LKGeo.IntDvd.int_dvd_of_eq_mul_isIntAf : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n → n.Coprime p → ∀ (c : ℤ) (a : AfP p),
    IsIntAf a → algebraMap ℚ (AfP p) (c : ℚ) = (n : AfP p) * a → (n : ℤ) ∣ c := by sorry
