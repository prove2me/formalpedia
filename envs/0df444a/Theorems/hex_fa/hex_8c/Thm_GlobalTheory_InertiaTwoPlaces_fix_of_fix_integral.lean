-- Prove2me | Theorems.hex_fa.hex_8c.Thm_GlobalTheory_InertiaTwoPlaces_fix_of_fix_integral
-- name    : GlobalTheory.InertiaTwoPlaces.fix_of_fix_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:27.435274+00:00
-- url     : https://prove2.me/theorems/fa8c6d9c-3e19-5f65-a004-5ead7ca3d4c5
-- title:
--   Inertia Two Places: fix of fix integral
-- statement:
--   The Inertia Two Places construction uses the fix of fix integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaTwoPlacesOverSamePrimeTrivialMeet.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaTwoPlacesOverSamePrimeTrivialMeet.lean#L17-L25

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFactStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerDeepAtOnePlaceUnitAtOtherStatement
import Definitions.hex_27.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaFixedIntegralOfSeparatingElementStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaFixedRootsPerturbedPolynomialStatement
import Definitions.hex_44.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaTwoPlacesOverSamePrimeTrivialMeet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.InertiaTwoPlaces
open Polynomial

theorem GlobalTheory.InertiaTwoPlaces.fix_of_fix_integral {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (σ : G E Ω) (h : ∀ b : Ω, IsIntegral ℤ b → σ b = b) : σ = 1 := by sorry
