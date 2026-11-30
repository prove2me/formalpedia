-- Prove2me | Theorems.hex_e9.hex_cf.Thm_MultiProjectiveCoordinates_Val_V_rep
-- name    : MultiProjectiveCoordinates.Val.V.rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:14.339605+00:00
-- url     : https://prove2.me/theorems/e9cfd8e9-3f00-5bd5-bee3-a03609b8955b
-- title:
--   V: rep
-- statement:
--   The V construction uses the rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/MhbNeg.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/MhbNeg.lean#L59-L67

import Mathlib
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_30.hex_54.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_MhbNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MultiProjectiveCoordinates MultiProjectiveCoordinates.Val
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Small
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {𝕜 : Type} [Field 𝕜]
variable {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → 𝕜}

theorem MultiProjectiveCoordinates.Val.V.rep (hz : ∀ f ∈ mCoordIdeal y, aeval z f = 0) {s : Ω} {w : 𝕜} (hv : V y z s w) {d : K → ℕ}
    {g h : MRing ι} (hg : IsMultiHomog g d) (hh : IsMultiHomog h d) (e : aeval y g = s * aeval y h) :
    aeval z g = w * aeval z h := by sorry
