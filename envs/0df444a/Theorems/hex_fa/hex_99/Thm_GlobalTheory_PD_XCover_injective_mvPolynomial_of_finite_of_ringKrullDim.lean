-- Prove2me | Theorems.hex_fa.hex_99.Thm_GlobalTheory_PD_XCover_injective_mvPolynomial_of_finite_of_ringKrullDim
-- name    : GlobalTheory.PD.XCover.injective_mvPolynomial_of_finite_of_ringKrullDim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:06:40.766987+00:00
-- url     : https://prove2.me/theorems/fa991d5b-a2b1-54e0-9eed-1ef43eed02c3
-- title:
--   XCover: injective mv Polynomial of finite of ring Krull Dim
-- statement:
--   The XCover construction uses the injective mv Polynomial of finite of ring Krull Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraicIndependentPulledBackProjCoordinateRati.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraicIndependentPulledBackProjCoordinateRati.lean#L17-L42

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_c8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicIndependentPulledBackProjCoordinateRati
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.PD.XCover.injective_mvPolynomial_of_finite_of_ringKrullDim {k B : Type} [Field k] [CommRing B] {d : ℕ}
    (ψ : MvPolynomial (Fin d) k →+* B) (hψ : ψ.Finite) (hB : ringKrullDim B = d) :
    Function.Injective ψ := by sorry
