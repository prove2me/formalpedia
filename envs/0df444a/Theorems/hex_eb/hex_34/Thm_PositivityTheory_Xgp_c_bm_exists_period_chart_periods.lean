-- Prove2me | Theorems.hex_eb.hex_34.Thm_PositivityTheory_Xgp_c_bm_exists_period_chart_periods
-- name    : PositivityTheory.Xgp.c_bm_exists_period.chart_periods
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:18:45.597635+00:00
-- url     : https://prove2.me/theorems/eb348eb5-ea20-5d9c-bab5-e6a47a6b6750
-- title:
--   c bm exists period: chart periods
-- statement:
--   The c bm exists period construction uses the chart periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ChartPeriods.lean#L39-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ChartPeriods.lean#L39-L120

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_6c.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenDet
import Definitions.hex_37.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBound
import Definitions.hex_14.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHodgeMatrix
import Definitions.hex_ef.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryDiscMapEmbeddingFixed
import Definitions.hex_24.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeTangentCoordinates
import Definitions.hex_93.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocallyStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_99.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ChartPeriods
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open scoped Matrix ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem PositivityTheory.Xgp.c_bm_exists_period.chart_periods {Xo : Moduli D l} {σ : KA l →+* ℂ} {n : ℕ} (C : BdryChart Xo σ n 0) {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) {A : Type} (x : A → Fin C.g → C.R) :
    ∃ (i : Fin FU.n) (B : Set (Fin n → ℂ)) (P : (Fin n → ℂ) → ((FU.Di i).La →+ (Fin g → ℂ)))
      (W : A → (Fin n → ℂ) → Fin g → ℂ) (G : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ),
      IsOpen B ∧ 0 ∈ B ∧ B ⊆ Metric.ball 0 1 ∧ IsHolPeriods (FU.Di i) ty B P ∧
      (∀ a, DifferentiableOn ℂ (W a) B) ∧ ∀ u ∈ B, FU.u i (P u) = C.pt u ≫ C.k ∧
        ((G u).IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm (G u) z z).re) ∧
          ∀ x y, (hermForm (G u) (P u x) (P u y)).im = (FU.Di i).EF x y) ∧
        (∃ Hm, C.IsRiem u Hm ∧ ∀ a b, hermForm Hm (fun e => C.ψ u (x a e)) (fun e => C.ψ u (x b e)) =
          hermForm (G u) (W a u) (W b u)) ∧
        ∀ a (t : 𝓞 E) (cc : ℂ), (spMap (dualMap (C.ψ u)) ≫ (C.M.pt (x a)).left) ≫ (C.t.act.act t).left =
          spMap (Tor.epsMul cc) ≫ spMap (dualMap (C.ψ u)) ≫ (C.M.pt (x a)).left →
          ∀ j, ty j (t : E) * W a u j = cc * W a u j := by sorry
