-- Prove2me | Theorems.hex_dc.hex_15.Thm_GlobalTheory_CompanionTheory_SphericalVector_spherical_vector_hecke_relation
-- name    : GlobalTheory.CompanionTheory.SphericalVector.spherical_vector_hecke_relation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:19.27725+00:00
-- url     : https://prove2.me/theorems/dc151cee-fbb5-532d-84ea-504400f7cc16
-- title:
--   Spherical Vector: spherical vector hecke relation
-- statement:
--   The Spherical Vector construction uses the spherical vector hecke relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L99-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L99-L184

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_2a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open scoped Classical

theorem GlobalTheory.CompanionTheory.SphericalVector.spherical_vector_hecke_relation {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) (r : Fin 2 → F) :
    ∑ b ∈ B, (ind0 (r ᵥ* ((upm ϖ b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) : ℂ) +
        ind0 (r ᵥ* ((dg2 1 ϖ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
      (B.card : ℂ) * ind0 r + ind0 (r ᵥ* ((dg2 ϖ ϖ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by sorry
