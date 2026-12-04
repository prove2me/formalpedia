-- Prove2me | Theorems.hex_e8.hex_1a.Thm_GlobalTheory_SchRing_subsingleton_primeSpectrum_trivSqZeroExt
-- name    : GlobalTheory.SchRing.subsingleton_primeSpectrum_trivSqZeroExt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:48:58.867397+00:00
-- url     : https://prove2.me/theorems/e81a62ff-a2d4-5c14-b3c6-ca7893f7b822
-- title:
--   Sch Ring: subsingleton prime Spectrum triv Sq Zero Ext
-- statement:
--   The Sch Ring construction uses the subsingleton prime Spectrum triv Sq Zero Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstOrderPointIffRingHomAffineOpenSections.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstOrderPointIffRingHomAffineOpenSections.lean#L19-L33

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderPointIffRingHomAffineOpenSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SchRing

theorem GlobalTheory.SchRing.subsingleton_primeSpectrum_trivSqZeroExt (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Subsingleton (PrimeSpectrum (TrivSqZeroExt k M)) := by sorry
