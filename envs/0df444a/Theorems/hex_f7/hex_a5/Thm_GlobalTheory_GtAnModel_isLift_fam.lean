-- Prove2me | Theorems.hex_f7.hex_a5.Thm_GlobalTheory_GtAnModel_isLift_fam
-- name    : GlobalTheory.GtAnModel.isLift_fam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:01:39.871157+00:00
-- url     : https://prove2.me/theorems/f7a58fdd-f82f-4444-aa59-3fed3eb1dd23
-- title:
--   Gt An Model: is Lift fam
-- statement:
--   The Gt An Model construction uses the is Lift fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/AnalyticTorusPointBaseEqHolUnifEx.lean#L169-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/AnalyticTorusPointBaseEqHolUnifEx.lean#L169-L180

import Mathlib
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_AnalyticTorusPointBaseEqHolUnifEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtAnModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPts GlobalTheory.ToricData GlobalTheory.ToricDict GlobalTheory.HostModel Out.Inh Out.InhTate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
  {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  [Algebra (FractionRing ℂ) ℂ] {b : O →+* ℂ} {a : ArcIn D l β ℂ b} (Λ : GtAn a)
open FrameValue

theorem GlobalTheory.GtAnModel.isLift_fam (z : Fin Λ.A.gB → ℂ) (α : Λ.A.X) :
    IsLift Λ.u (a.D₀.famφB (Λ.ε α)) (Λ.u.ex z).left ![z, z + Λ.A.ct α, Λ.A.ct α, 0] := by sorry
