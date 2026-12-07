-- Prove2me | Theorems.hex_e5.hex_6f.Thm_GlobalTheory_CompanionTheory_CuspGAK_cusp_of_constantTerms
-- name    : GlobalTheory.CompanionTheory.CuspGAK.cusp_of_constantTerms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:49.297075+00:00
-- url     : https://prove2.me/theorems/e56f8c0a-06ef-5ed7-98c1-c0b0230579cd
-- title:
--   Cusp GAK: cusp of constant Terms
-- statement:
--   The Cusp GAK construction uses the cusp of constant Terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L101-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondPositionBijective.lean#L101-L132

import Mathlib
import Definitions.hex_16.hex_37.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdFormOf
import Definitions.hex_26.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondPositionBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGAK
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.CuspGAK.cusp_of_constantTerms (f : AdelicGLn.AdelicGL K 3 → ℂ) (hinv : IsLeftInvariant f)
    (hY : ∀ g, ∫ y in vecDomain K (Fin 2), f (uni 0 (y 0) (y 1) * g) ∂vecMeasure K (Fin 2) = 0)
    (hY' : ∀ g, ∫ y in vecDomain K (Fin 2), f (lowR (y 0) * uni 0 0 (y 1) * g)
      ∂vecMeasure K (Fin 2) = 0) :
    IsCuspidal f := by sorry
