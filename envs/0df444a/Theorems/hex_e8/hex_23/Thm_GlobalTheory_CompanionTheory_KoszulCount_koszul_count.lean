-- Prove2me | Theorems.hex_e8.hex_23.Thm_GlobalTheory_CompanionTheory_KoszulCount_koszul_count
-- name    : GlobalTheory.CompanionTheory.KoszulCount.koszul_count
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:47:39.755023+00:00
-- url     : https://prove2.me/theorems/e823836d-9036-513f-a7a3-bf7c301a278e
-- title:
--   Koszul Count: koszul count
-- statement:
--   The Koszul Count construction uses the koszul count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeZeroCountEqIntersection.lean#L105-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeZeroCountEqIntersection.lean#L105-L137

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
import Definitions.hex_1c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_InterNumEqSumLengthMulInterNumRed
import Definitions.hex_a6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyConnectedOfSurjective
import Definitions.hex_30.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodStalks
import Definitions.hex_e3.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AePolynomialNonvanishingStatement
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericSectionsCotangentIndepStatement
import Definitions.hex_50.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeaklyRegularOfCotangentIndepStatement
import Definitions.hex_05.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VarietyStalkRegularDimStatement
import Definitions.hex_e9.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneCutGoodStalksStatement
import Definitions.hex_34.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerCharZeroDimSupportStatement
import Definitions.hex_bc.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedPointsCountComplexStatement
import Definitions.hex_cc.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeZeroCountEqIntersection
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.CompanionTheory.KoszulCount.koszul_count : ∀ (Y : Var ℂ) (Δ : Y.Dv) (L : LB Y.X) (r : L.ι → Y.Fnˣ) (hL : L.IsLB) (n : ℕ) (b : Fin n → L.Sec) (hb : ⨆ j, nonzeroLocus (b j) = ⊤), Presents Δ L r → ∀ᵐ C ∂(volume : Measure (Fin Y.dim → Fin n → ℂ)), ((({y : CxPts Y.str (RingHom.id ℂ) | ∀ (k : Fin Y.dim) (i : L.ι), y ∈ ptsIn Y.str (RingHom.id ℂ) (L.U i) → ∑ j, C k j * secVal Y.str (RingHom.id ℂ) (b j) i y = 0}).ncard : ℕ) : ℤ) = Y.inter fun _ => Δ := by sorry
