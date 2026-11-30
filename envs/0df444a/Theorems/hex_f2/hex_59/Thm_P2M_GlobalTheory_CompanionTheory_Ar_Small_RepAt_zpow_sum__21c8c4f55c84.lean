-- Prove2me | Theorems.hex_f2.hex_59.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Small_RepAt_zpow_sum__21c8c4f55c84
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Small_RepAt_zpow_sum__21c8c4f55c84
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:04.918667+00:00
-- url     : https://prove2.me/theorems/f2597fcf-01af-533d-b365-74dd28b16501
-- title:
--   P2 M Global Theory Companion Theory Ar Small Rep At zpow sum  21c8c4f55c84: P2 M Global Theory Companion Theory Ar Small Rep At zpow sum  21c8c4f55c84
-- statement:
--   The P2 M Global Theory Companion Theory Ar Small Rep At zpow sum  21c8c4f55c84 construction uses the P2 M Global Theory Companion Theory Ar Small Rep At zpow sum  21c8c4f55c84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean#L250-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean#L250-L255

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_50.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentres
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_fe.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordField
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Definitions.hex_e1.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.RepAt

theorem P2M_GlobalTheory_CompanionTheory_Ar_Small_RepAt_zpow_sum__21c8c4f55c84 {F σ : Type} [Field F] {u : F} (hu : u ≠ 0) (s : Finset σ) (f : σ → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Small».«RepAt».«zpow_sum₀» := P2M_GlobalTheory_CompanionTheory_Ar_Small_RepAt_zpow_sum__21c8c4f55c84
