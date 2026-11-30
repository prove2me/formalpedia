-- Prove2me | Theorems.hex_de.hex_fc.Thm_GlobalTheory_T_ker_affineHilbertTensor_pullback_eq_map
-- name    : GlobalTheory.T.ker_affineHilbertTensor_pullback_eq_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:48.552128+00:00
-- url     : https://prove2.me/theorems/defc345d-f14c-5ef5-b6c9-9de679584c46
-- title:
--   T: ker affine Hilbert Tensor pullback eq map
-- statement:
--   The T construction uses the ker affine Hilbert Tensor pullback eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorPullbackEqMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorPullbackEqMapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_80.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMap
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_b6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ker_affineHilbertTensor_pullback_eq_map : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (J : Ideal (C ⊗[A] B)) (Z : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of C)) (U : Z.affineOpens), letI := (GlobalTheory.HilbAff.secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra; ∃ φ : C →ₐ[A] Γ(Z, U), φ.toRingHom = GlobalTheory.HilbAff.secAlg C h U ∧ RingHom.ker (GlobalTheory.HilbAff.kappa A B (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) ((GlobalTheory.HilbAff.xI A B C J).comap (GlobalTheory.HilbAff.bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h)) U) = J.map (Algebra.TensorProduct.map φ (AlgHom.id A B)) := by sorry
