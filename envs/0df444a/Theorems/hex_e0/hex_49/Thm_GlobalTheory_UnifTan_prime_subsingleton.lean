-- Prove2me | Theorems.hex_e0.hex_49.Thm_GlobalTheory_UnifTan_prime_subsingleton
-- name    : GlobalTheory.UnifTan.prime_subsingleton
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:35:36.686186+00:00
-- url     : https://prove2.me/theorems/e0498f8b-016b-5107-80a9-1757b00854aa
-- title:
--   Unif Tan: prime subsingleton
-- statement:
--   The Unif Tan construction uses the prime subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicUniformizationComplexBaseChange.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicUniformizationComplexBaseChange.lean#L40-L56

import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_04.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRComp
import Definitions.hex_ed.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicUniformizationComplexBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnifTan

theorem GlobalTheory.UnifTan.prime_subsingleton : Subsingleton (PrimeSpectrum (DualNumber ℂ)) := by sorry
