-- Prove2me | Theorems.hex_ed.hex_55.Thm_GlobalTheory_T_lintegral_det_second_vector_finite
-- name    : GlobalTheory.T.lintegral_det_second_vector_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:14.871486+00:00
-- url     : https://prove2.me/theorems/ed554f4f-b323-5583-9ef5-f44bb11ce6d4
-- title:
--   T: lintegral det second vector finite
-- statement:
--   The T construction uses the lintegral det second vector finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralDetSecondVectorFiniteStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralDetSecondVectorFiniteStatement.lean#L10-L13

import Mathlib
import Definitions.hex_9f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFinite
import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_cb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_det_second_vector_finite : ForS fun F _ _ _ _ _ _ ψ => ∀ R c t : ℝ, 1 < c → 0 ≤ t → t < c →
  ∫⁻ g, Set.indicator {g : GL (Fin 2) F | ∀ i j, (modulus (g.val i j) : ℝ) ≤ R}
    (fun g => ENNReal.ofReal ((modulus (g.val).det : ℝ) ^ c * mx (e2r g) ^ (-t))) g ∂LFS.hG ψ < ⊤ := by sorry
