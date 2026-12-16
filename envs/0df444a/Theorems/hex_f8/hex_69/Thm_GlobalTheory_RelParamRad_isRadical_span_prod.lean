-- Prove2me | Theorems.hex_f8.hex_69.Thm_GlobalTheory_RelParamRad_isRadical_span_prod
-- name    : GlobalTheory.RelParamRad.isRadical_span_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:36.86821+00:00
-- url     : https://prove2.me/theorems/f86969ea-36a4-55c2-97cf-8ffe487eec25
-- title:
--   Rel Param Rad: is Radical span prod
-- statement:
--   The Rel Param Rad construction uses the is Radical span prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRadicalSpanProdRelativeRegularParameters.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRadicalSpanProdRelativeRegularParameters.lean#L30-L38

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a6.hex_ee.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__EqZeroIffSubsingleton_b2bcc44c826ba9bb
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRadicalSpanProdRelativeRegularParameters
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.RelParamRad

theorem GlobalTheory.RelParamRad.isRadical_span_prod : ∀ (o R : Type) [CommRing o] [CommRing R] [IsRegularLocalRing R] [IsDomain R] (b : o →+* R)
    (m : ℕ) (t : Fin m → R), IsRelParam b t → (Ideal.span {∏ k, t k}).IsRadical := by sorry
