-- Prove2me | Theorems.hex_e6.hex_db.Thm_GlobalTheory_CompanionTheory_Gaga_holomorphicSections_algebraic_of_isProper
-- name    : GlobalTheory.CompanionTheory.Gaga.holomorphicSections_algebraic_of_isProper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:25:06.773682+00:00
-- url     : https://prove2.me/theorems/e6db71b3-8dca-5a10-b288-04d7fa3e72f2
-- title:
--   Gaga: holomorphic Sections algebraic of is Proper
-- statement:
--   The Gaga construction uses the holomorphic Sections algebraic of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticSectionIsAlgebraic.lean#L12-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticSectionIsAlgebraic.lean#L12-L47

import Mathlib
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_b8.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HolomorphicSectionModerateGrowthStatement
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticSectionIsAlgebraic
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gaga

theorem GlobalTheory.CompanionTheory.Gaga.holomorphicSections_algebraic_of_isProper : ∀ (Y : Scheme.{0}) (p : Y ⟶ Sp ℂ) (D : ℕ), SmoothOfRelativeDimension D p → IsProper p → ∀ (R : AnRead p (RingHom.id ℂ) D) (B : LB Y), B.IsLB → ∀ s ∈ R.holSec B, ∃ t : B.Sec, secVal p (RingHom.id ℂ) t = s := by sorry
