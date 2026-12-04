-- Prove2me | Theorems.hex_e7.hex_2f.Thm_GlobalTheory_CompanionTheory_RswNoFrame_baseConj_baseConj
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.baseConj_baseConj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:31:42.956353+00:00
-- url     : https://prove2.me/theorems/e72fbc77-97c4-5fe4-af5e-19b8f72902d7
-- title:
--   Rsw No Frame: base Conj base Conj
-- statement:
--   The Rsw No Frame construction uses the base Conj base Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L281-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L281-L288

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (A : Type*) [CommRing A] [Algebra F A]

theorem GlobalTheory.CompanionTheory.RswNoFrame.baseConj_baseConj (hs : ∀ x, σ (σ x) = x) (x : A ⊗[F] E) :
    (GlobalTheory.HermGlobal.baseConj σ A).toRingHom ((GlobalTheory.HermGlobal.baseConj σ A).toRingHom x) = x := by sorry
