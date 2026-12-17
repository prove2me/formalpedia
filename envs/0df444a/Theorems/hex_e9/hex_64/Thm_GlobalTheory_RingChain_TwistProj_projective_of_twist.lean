-- Prove2me | Theorems.hex_e9.hex_64.Thm_GlobalTheory_RingChain_TwistProj_projective_of_twist
-- name    : GlobalTheory.RingChain.TwistProj.projective_of_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:35.19526+00:00
-- url     : https://prove2.me/theorems/e96467b9-114f-55be-aa95-1f9e752e5acc
-- title:
--   Twist Proj: projective of twist
-- statement:
--   The Twist Proj construction uses the projective of twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLiftOfReduction.lean#L50-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLiftOfReduction.lean#L50-L91

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_f5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.TwistProj

theorem GlobalTheory.RingChain.TwistProj.projective_of_twist : ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] (a : A) (g : R), algebraMap A R a = g → ModIso R a → ∀ (s : R →+* R ⧸ Ideal.span {g}) (M M' P : Type) [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module R M'] [AddCommGroup P] [Module R P] [Module.Projective R P] (Φ : M →ₛₗ[algebraMap A R] M'), Function.Bijective Φ → ∀ (lam : P →+ M') (e : (ModuleCat.extendScalars s).obj (ModuleCat.of R P) ≃+ M'), (∀ (r : R) (y : P), e ((Ideal.Quotient.mk _ r : R ⧸ Ideal.span {g}) ⊗ₜ[R, s] y) = r • lam y) → Module.Projective (A ⧸ Ideal.span {a}) ((A ⧸ Ideal.span {a}) ⊗[A] M) := by sorry
