-- Prove2me | Theorems.hex_f6.hex_98.Thm_PositivityTheory_HtPt_Ci_exists_chart_hom
-- name    : PositivityTheory.HtPt.Ci.exists_chart_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:21.329483+00:00
-- url     : https://prove2.me/theorems/f698d9fe-1407-56ec-9646-48baa4599ff7
-- title:
--   Ci: exists chart hom
-- statement:
--   The Ci construction uses the exists chart hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiCurveIn.lean#L86-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiCurveIn.lean#L86-L105

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]

theorem PositivityTheory.HtPt.Ci.exists_chart_hom {Ω K : Type} [Field Ω] [Field K] {y : (Σ k, J k) → Ω} {w : (Σ k, J k) → K}
    (h : mCoordIdeal y ≤ mCoordIdeal w) (c : (k : B) → J k) (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    ∃ ψ : Algebra.adjoin ℤ (Set.range fun j => segre y j / segre y c) →+* K,
      ∀ k j, ∃ hm, ψ ⟨y ⟨k, j⟩ / y ⟨k, c k⟩, hm⟩ = w ⟨k, j⟩ / w ⟨k, c k⟩ := by sorry
