-- Prove2me | Theorems.hex_f0.hex_b1.Thm_GlobalTheory_norm_isHomogeneous_poly_coords
-- name    : GlobalTheory.norm_isHomogeneous_poly_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:26.879222+00:00
-- url     : https://prove2.me/theorems/f0b138b9-1a2d-4d4a-bd6d-5fd2eefe41f9
-- title:
--   Global Theory: norm is Homogeneous poly coords
-- statement:
--   The Global Theory construction uses the norm is Homogeneous poly coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraNormEqHomogeneousPolynomialInCoordinates.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraNormEqHomogeneousPolynomialInCoordinates.lean#L7-L18

import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Imports
import Definitions.hex_f8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.norm_isHomogeneous_poly_coords :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      ∃ f : MvPolynomial (Fin (Module.finrank K L)) K, f.IsHomogeneous (Module.finrank K L) ∧
        ∀ x : L, Algebra.norm K x =
          MvPolynomial.eval (fun i => (Module.finBasis K L).repr x i) f := by sorry
