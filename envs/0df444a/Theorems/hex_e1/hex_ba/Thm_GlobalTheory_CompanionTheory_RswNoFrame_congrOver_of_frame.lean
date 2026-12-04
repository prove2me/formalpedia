-- Prove2me | Theorems.hex_e1.hex_ba.Thm_GlobalTheory_CompanionTheory_RswNoFrame_congrOver_of_frame
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.congrOver_of_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:31:50.699993+00:00
-- url     : https://prove2.me/theorems/e1ba2dcb-5861-597d-a821-eddafcd68553
-- title:
--   Rsw No Frame: congr Over of frame
-- statement:
--   The Rsw No Frame construction uses the congr Over of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L242-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L242-L279

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.CompanionTheory.RswNoFrame.congrOver_of_frame {N r t : ℕ} (hs : ∀ x, σ (σ x) = x) (ε : (Fin t ⊕ Fin t) ⊕ Fin r ≃ Fin N)
    {G : Matrix (Fin N) (Fin N) E} {b : Matrix (Fin r) (Fin r) E} (hbd : b.det ≠ 0)
    {T : Matrix (Fin N) ((Fin t ⊕ Fin t) ⊕ Fin r) (A ⊗[F] E)}
    (hT : st (GlobalTheory.HermGlobal.baseConj σ A).toRingHom T * G.map (fun x => (1 : A) ⊗ₜ[F] x) * T =
      (hsum t b).map (fun x => (1 : A) ⊗ₜ[F] x)) :
    GlobalTheory.HermGlobal.CongrOver σ A G (hhat ε b) := by sorry
