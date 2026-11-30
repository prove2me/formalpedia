-- Prove2me | Theorems.hex_fa.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Fake_relIndex_span_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Fake.relIndex_span_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:48.1383+00:00
-- url     : https://prove2.me/theorems/fa316125-7567-5b00-9675-f85649610176
-- title:
--   Fake: rel Index span le
-- statement:
--   The Fake construction uses the rel Index span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsCuspDataForTorusInvariant.lean#L41-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsCuspDataForTorusInvariant.lean#L41-L77

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_69.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Fake

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Fake.relIndex_span_le {I : Submodule ℤ (Fin 2 → ℤ)} (hI : IsIsoSub sympForm I) {v : Fin 2 → ℤ}
    (hvI : v ∈ I) (hv : v ≠ 0) :
    (Submodule.span ℤ {v}).toAddSubgroup.relIndex I.toAddSubgroup ≠ 0 ∧
      (Submodule.span ℤ {v}).toAddSubgroup.relIndex I.toAddSubgroup ≤ sqLen v := by sorry
