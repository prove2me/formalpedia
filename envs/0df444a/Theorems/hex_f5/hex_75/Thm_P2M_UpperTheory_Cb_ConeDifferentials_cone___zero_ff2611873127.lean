-- Prove2me | Theorems.hex_f5.hex_75.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:44.791973+00:00
-- url     : https://prove2.me/theorems/f575a1a3-d011-56f9-a318-2c2bc4ba67e1
-- title:
--   P2 M Upper Theory Cb Cone Differentials cone   zero ff2611873127: P2 M Upper Theory Cb Cone Differentials cone   zero ff2611873127
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials cone   zero ff2611873127 construction uses the P2 M Upper Theory Cb Cone Differentials cone   zero ff2611873127 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L64-L66

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)

theorem P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127 {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) n T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) : ((hoc Z).δ 0).app T (cone Z x e φ) = x := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«cone_δ_zero» := P2M_UpperTheory_Cb_ConeDifferentials_cone___zero_ff2611873127
