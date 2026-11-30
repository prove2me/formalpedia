-- Prove2me | Theorems.hex_f8.hex_5f.Thm_GlobalTheory_IndexTwoPatch_eq_one_or_eq_of_ker
-- name    : GlobalTheory.IndexTwoPatch.eq_one_or_eq_of_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:27:45.920196+00:00
-- url     : https://prove2.me/theorems/f85fc6d3-ef9e-5aa4-a1cb-64f1aea90ad9
-- title:
--   Index Two Patch: eq one or eq of ker
-- statement:
--   The Index Two Patch construction uses the eq one or eq of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/EqOneOrEqOfKer.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/EqOneOrEqOfKer.lean#L15-L41

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_c2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariantStatement
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuadraticCharactersInAdjointStatement
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant
import Definitions.hex_1b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEqStatement
import Definitions.hex_5f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwistStatement
import Definitions.hex_f1.hex_a1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_IntertwinerZeroOfCharacterTwist
import Definitions.hex_3e.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_IntertwinerZeroOfQuadraticTwists
import Definitions.hex_b2.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_EqOneOrEqOfKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IndexTwoPatch

theorem GlobalTheory.IndexTwoPatch.eq_one_or_eq_of_ker {Γ : Type} [Group Γ] (η₀ η : Γ →* ℤˣ) (h : ∀ s, η₀ s = 1 → η s = 1) :
    η = 1 ∨ η = η₀ := by sorry
