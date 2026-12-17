-- Prove2me | Theorems.hex_ee.hex_66.Thm_GlobalTheory_T_exists_star_subdivision
-- name    : GlobalTheory.T.exists_star_subdivision
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:42:30.241228+00:00
-- url     : https://prove2.me/theorems/ee66b653-2038-53d2-b189-11ba9918c848
-- title:
--   T: exists star subdivision
-- statement:
--   The T construction uses the exists star subdivision property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsStarSubdivisionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsStarSubdivisionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_00.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivision
import Definitions.hex_aa.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivisionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.T.exists_star_subdivision : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ w : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → IsTwG w0 w → IsCentreSet bar q ψ w → ∃ ψ' : InvFun O, IsPolyFan bar q ψ' ∧ IsTwG w0 ψ' ∧ Subordinate bar q ψ' ψ ∧ IsStarOf bar q ψ w ψ' := by sorry
