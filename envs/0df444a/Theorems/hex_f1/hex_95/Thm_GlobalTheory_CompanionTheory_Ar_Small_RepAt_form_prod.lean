-- Prove2me | Theorems.hex_f1.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Small_RepAt_form_prod
-- name    : GlobalTheory.CompanionTheory.Ar.Small.RepAt.form_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:30:13.308161+00:00
-- url     : https://prove2.me/theorems/f1956153-8dc5-5071-9e9d-5dfb19ebc9fb
-- title:
--   Rep At: form prod
-- statement:
--   The Rep At construction uses the form prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean#L101-L108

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
open GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Small.RepAt.form_prod {σ : Type} (s : Finset σ) (f : σ → MRing J) (a : σ → K → ℕ)
    (h : ∀ x ∈ s, IsMultiHomog (f x) (a x)) : IsMultiHomog (∏ x ∈ s, f x) (∑ x ∈ s, a x) := by sorry
