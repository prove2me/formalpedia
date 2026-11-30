-- Prove2me | Theorems.hex_ef.hex_01.Thm_GlobalTheory_ConsCompare_isLocalRing_span_image
-- name    : GlobalTheory.ConsCompare.isLocalRing_span_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:10.093374+00:00
-- url     : https://prove2.me/theorems/ef01c8ca-5717-5ffb-a3c6-29160eafa1ec
-- title:
--   Cons Compare: is Local Ring span image
-- statement:
--   The Cons Compare construction uses the is Local Ring span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L86-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L86-L129

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare

theorem GlobalTheory.ConsCompare.isLocalRing_span_image : ∀ (O B X : Type) [CommRing O] [IsLocalRing O] [CommRing B] [IsLocalRing B] [Algebra O B] [IsLocalHom (algebraMap O B)] [Finite X] [Nonempty X] (T : Subalgebra O (X → O)) (T₁ : Subalgebra B (X → B)), IsLocalRing T → Subalgebra.toSubmodule T₁ = Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) '' (T : Set (X → O))) → IsLocalRing T₁ := by sorry
