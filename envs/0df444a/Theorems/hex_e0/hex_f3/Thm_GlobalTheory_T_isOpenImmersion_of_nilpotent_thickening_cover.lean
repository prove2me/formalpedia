-- Prove2me | Theorems.hex_e0.hex_f3.Thm_GlobalTheory_T_isOpenImmersion_of_nilpotent_thickening_cover
-- name    : GlobalTheory.T.isOpenImmersion_of_nilpotent_thickening_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:07:21.243046+00:00
-- url     : https://prove2.me/theorems/e0f32c48-6105-57a7-b0f8-9e532ed8db89
-- title:
--   T: is Open Immersion of nilpotent thickening cover
-- statement:
--   The T construction uses the is Open Immersion of nilpotent thickening cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecMapOfThickeningStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecMapOfThickeningStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecMapOfThickening
import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecMapOfThickeningStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isOpenImmersion_of_nilpotent_thickening_cover : ∀ (B₀ : Scheme.{0}) (𝒰 : Set B₀.Opens), (∀ U ∈ 𝒰, IsAffineOpen U) → ∀ (𝒜 : B₀.Opensᵒᵖ ⥤ CommRingCat.{0}) (π : 𝒜 ⟶ B₀.presheaf), (∀ U ∈ 𝒰, Function.Surjective (π.app (op U)).hom ∧ IsNilpotent (RingHom.ker (π.app (op U)).hom)) → (∀ U ∈ 𝒰, ∀ a : 𝒜.obj (op U), letI := (𝒜.map (homOfLE (B₀.basicOpen_le ((π.app (op U)).hom a))).op).hom.toAlgebra; IsLocalization.Away a (𝒜.obj (op (B₀.basicOpen ((π.app (op U)).hom a))))) → ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ h : U ≤ V, IsOpenImmersion (Spec.map (𝒜.map (homOfLE h).op)) := by sorry
