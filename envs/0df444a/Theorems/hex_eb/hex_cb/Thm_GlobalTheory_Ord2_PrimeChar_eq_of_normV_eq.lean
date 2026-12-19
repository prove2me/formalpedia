-- Prove2me | Theorems.hex_eb.hex_cb.Thm_GlobalTheory_Ord2_PrimeChar_eq_of_normV_eq
-- name    : GlobalTheory.Ord2.PrimeChar.eq_of_normV_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:32:06.294904+00:00
-- url     : https://prove2.me/theorems/ebcbdfe8-88f6-5795-898d-3929953d9d2d
-- title:
--   Prime Char: eq of norm V eq
-- statement:
--   The Prime Char construction uses the eq of norm V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharacterPrimeConductorDegreePrimePow.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharacterPrimeConductorDegreePrimePow.lean#L37-L51

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_01.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_DecActRoots
import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_ce.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterPrimeConductorDegreePrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.PrimeChar

theorem GlobalTheory.Ord2.PrimeChar.eq_of_normV_eq {v w : Pl} (h : normV v = normV w) : v = w := by sorry
