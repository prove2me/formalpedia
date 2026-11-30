-- Prove2me | Theorems.hex_f7.hex_b4.Thm_UpperTheory_twistedConj_of_charpoly_mul_galConj_eq_of_separable
-- name    : UpperTheory.twistedConj_of_charpoly_mul_galConj_eq_of_separable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:07.789823+00:00
-- url     : https://prove2.me/theorems/f7b4c83c-bd33-5c29-bade-d1fbe28585c1
-- title:
--   Upper Theory: twisted Conj of charpoly mul gal Conj eq of separable
-- statement:
--   The Upper Theory construction uses the twisted Conj of charpoly mul gal Conj eq of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/TwistedConjOfCharpolyMulGalConjEqOfSeparable.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/TwistedConjOfCharpolyMulGalConjEqOfSeparable.lean#L39-L57

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_4b.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ModelEx
import Definitions.hex_64.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ReflectCpInv
import Definitions.hex_e9.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TBase
import Definitions.hex_0b.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_TClass
import Definitions.hex_72.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ThInvVal
import Definitions.hex_dd.hex_00.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_TwistedConjOfCharpolyMulGalConjEqOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open scoped TensorProduct

theorem UpperTheory.twistedConj_of_charpoly_mul_galConj_eq_of_separable :
    ∀ (k R : Type) [CommRing k] [IsLocalRing k] [CommRing R] [Algebra k R] (c : R ≃ₐ[k] R), UpperTheory.ConvolutionTheory.D.IsGal c 2 →
        (∀ (A : Type) [CommRing A] [Algebra k A] (n : ℕ) (_ : Module.Basis (Fin n) k A) (x : Aˣ), UpperTheory.ConvolutionTheory.D.NormIn c x) →
        ∀ (n : ℕ) (d d' : GL (Fin n) R), (UpperTheory.ConvolutionTheory.D.cp (d * UpperTheory.ConvolutionTheory.D.th c d)).Separable →
          UpperTheory.ConvolutionTheory.D.cp (d' * UpperTheory.ConvolutionTheory.D.th c d') = UpperTheory.ConvolutionTheory.D.cp (d * UpperTheory.ConvolutionTheory.D.th c d) →
          ∃ t, d' = UpperTheory.ConvolutionTheory.D.thConj c t d := by sorry
