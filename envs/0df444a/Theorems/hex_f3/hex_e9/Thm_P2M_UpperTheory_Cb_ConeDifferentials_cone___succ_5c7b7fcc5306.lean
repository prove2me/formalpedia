-- Prove2me | Theorems.hex_f3.hex_e9.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___succ_5c7b7fcc5306
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_cone___succ_5c7b7fcc5306
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:01.109314+00:00
-- url     : https://prove2.me/theorems/f3e95206-b37a-56ed-872c-ebbdac2e6bfc
-- title:
--   P2 M Upper Theory Cb Cone Differentials cone   succ 5c7b7fcc5306: P2 M Upper Theory Cb Cone Differentials cone   succ 5c7b7fcc5306
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials cone   succ 5c7b7fcc5306 construction uses the P2 M Upper Theory Cb Cone Differentials cone   succ 5c7b7fcc5306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L68-L77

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

theorem P2M_UpperTheory_Cb_ConeDifferentials_cone___succ_5c7b7fcc5306 {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) (n+1) T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) (i : Fin (n+2)) (φ' : e ⟶ (ch Z (((hoc Z).δ i).app T x)).obj 0) :
    ((hoc Z).δ i.succ).app T (cone Z x e φ) = cone Z (((hoc Z).δ i).app T x) e φ' := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«cone_δ_succ» := P2M_UpperTheory_Cb_ConeDifferentials_cone___succ_5c7b7fcc5306
