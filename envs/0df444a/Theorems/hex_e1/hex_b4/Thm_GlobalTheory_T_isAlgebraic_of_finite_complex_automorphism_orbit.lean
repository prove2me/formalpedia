-- Prove2me | Theorems.hex_e1.hex_b4.Thm_GlobalTheory_T_isAlgebraic_of_finite_complex_automorphism_orbit
-- name    : GlobalTheory.T.isAlgebraic_of_finite_complex_automorphism_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:18.013445+00:00
-- url     : https://prove2.me/theorems/e1b4a63f-1e05-46ce-a806-b9ce15b96ea6
-- title:
--   T: is Algebraic of finite complex automorphism orbit
-- statement:
--   The T construction uses the is Algebraic of finite complex automorphism orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgebraicOfFiniteComplexAutomorphismOrbitStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgebraicOfFiniteComplexAutomorphismOrbitStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfFiniteComplexAutomorphismOrbit
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfFiniteComplexAutomorphismOrbitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAlgebraic_of_finite_complex_automorphism_orbit : ∀ (E : Subfield ℂ) (x : ℂ), (Set.range fun g : ℂ ≃ₐ[E] ℂ => g x).Finite → IsAlgebraic E x := by sorry
