-- Prove2me | Theorems.hex_f5.hex_ab.Thm_GlobalTheory_exists_smul_isIntegral_of_isIntegral_one_tmul
-- name    : GlobalTheory.exists_smul_isIntegral_of_isIntegral_one_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:27:53.686749+00:00
-- url     : https://prove2.me/theorems/f5abdded-dcad-4bdd-b8cd-ced2268a680a
-- title:
--   Global Theory: exists smul is Integral of is Integral one tmul
-- statement:
--   The Global Theory construction uses the exists smul is Integral of is Integral one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSpreadsOutFromLocalizationAtPrime.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSpreadsOutFromLocalizationAtPrime.lean#L9-L23

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpreadsOutFromLocalizationAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.exists_smul_isIntegral_of_isIntegral_one_tmul {R : Type} [CommRing R] (M : Submonoid R)
    (Rm : Type) [CommRing Rm] [Algebra R Rm] [IsLocalization M Rm]
    {B : Type} [CommRing B] [Algebra R B] (b : B)
    (hb : IsIntegral Rm ((1 : Rm) ⊗ₜ[R] b)) : ∃ s ∈ M, IsIntegral R (s • b) := by sorry
