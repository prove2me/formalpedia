-- Prove2me | Theorems.hex_e6.hex_4e.Thm_UpperTheory_casimir_eq_of_orthonormal_bases
-- name    : UpperTheory.casimir_eq_of_orthonormal_bases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:18.676818+00:00
-- url     : https://prove2.me/theorems/e64e95b0-609d-58c9-a819-16016a60ba06
-- title:
--   Upper Theory: casimir eq of orthonormal bases
-- statement:
--   The Upper Theory construction uses the casimir eq of orthonormal bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CasimirEqOfOrthonormalBases.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CasimirEqOfOrthonormalBases.lean#L6-L36

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_c6.hex_0a.Def_Development_AutomorphicArithmetic_TwistedTraces_CasimirEqOfOrthonormalBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.casimir_eq_of_orthonormal_bases :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (B : LinearMap.BilinForm ℝ L) (ι ι' : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι ℝ L) (ε : ι → ℝ) (b' : Module.Basis ι' ℝ L) (ε' : ι' → ℝ), (∀ X Y, B X Y = B Y X) → (∀ i, ε i * ε i = 1) → (∀ i j, B (b i) (b j) = if i = j then ε i else 0) → (∀ i, ε' i * ε' i = 1) → (∀ i j, B (b' i) (b' j) = if i = j then ε' i else 0) → casimir b ε = casimir b' ε' := by sorry
