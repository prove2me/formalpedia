-- Prove2me | Theorems.hex_fc.hex_85.Thm_GlobalTheory_MatrixGauge_small_sum_scalar
-- name    : GlobalTheory.MatrixGauge.small_sum_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:46:23.535438+00:00
-- url     : https://prove2.me/theorems/fc85b480-3b82-5fa4-81f7-52d66afb4de2
-- title:
--   Matrix Gauge: small sum scalar
-- statement:
--   The Matrix Gauge construction uses the small sum scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnitMatrixGauge.lean#L263-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnitMatrixGauge.lean#L263-L279

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
open GlobalTheory GlobalTheory.MatrixGauge
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {B : FB R d O} {h : PS k 2 d} {m : ℕ}

theorem GlobalTheory.MatrixGauge.small_sum_scalar (hh : B.IsCanonGauge k h) {ι : Type} (s : Finset ι) (c : ι → O) {P Q : Pt k m d}
    (hP : IsBase R P) (hQ : IsBase R Q) :
    Small R (∑ i ∈ s, ev ![P, comp1 (B.actK k (c i)) Q] h - ev ![P, comp1 (B.actK k (∑ i ∈ s, c i)) Q] h) := by sorry
