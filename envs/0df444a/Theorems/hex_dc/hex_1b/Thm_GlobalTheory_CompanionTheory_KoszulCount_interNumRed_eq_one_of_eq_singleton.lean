-- Prove2me | Theorems.hex_dc.hex_1b.Thm_GlobalTheory_CompanionTheory_KoszulCount_interNumRed_eq_one_of_eq_singleton
-- name    : GlobalTheory.CompanionTheory.KoszulCount.interNumRed_eq_one_of_eq_singleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:15:50.007225+00:00
-- url     : https://prove2.me/theorems/dc1bbc2a-97f7-5b58-a413-a6e9b142bad8
-- title:
--   Koszul Count: inter Num Red eq one of eq singleton
-- statement:
--   The Koszul Count construction uses the inter Num Red eq one of eq singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerCharZeroDimSupport.lean#L22-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerCharZeroDimSupport.lean#L22-L81

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
import Definitions.hex_1c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_InterNumEqSumLengthMulInterNumRed
import Definitions.hex_30.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodStalks
import Definitions.hex_81.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerCharZeroDimSupport
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.QCoh
open IsLocalRing
open GlobalTheory.CompanionTheory.KoszulCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KoszulCount

theorem GlobalTheory.CompanionTheory.KoszulCount.interNumRed_eq_one_of_eq_singleton {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [Algebra K Γ(X, ⊤)] (hp : IsProjOver (strHom K X)) (Z : Closeds X) {w : X}
    (hZ : (Z : Set X) = {w}) (P : Fin 0 → LB X) : interNumRed K Z P = 1 := by sorry
