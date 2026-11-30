-- Prove2me | Theorems.hex_f3.hex_cb.Thm_RootFieldNumerics_RF_Smooth_exists_finset
-- name    : RootFieldNumerics.RF.Smooth.exists_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:48:33.860021+00:00
-- url     : https://prove2.me/theorems/f3cbbcd1-2be0-43d7-b366-e325b578c3cd
-- title:
--   Smooth: exists finset
-- statement:
--   The Smooth construction uses the exists finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsUnitMetric.lean#L102-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsUnitMetric.lean#L102-L117

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem RootFieldNumerics.RF.Smooth.exists_finset {T : Type} (z : T → (Σ k, J k) → ℂ) (f : T → MRing J) (h : ∀ t, evC (z t) (f t) ≠ 0) :
    ∃ s : Finset T, ∀ t, ∃ t' ∈ s, evC (z t) (f t') ≠ 0 := by sorry
