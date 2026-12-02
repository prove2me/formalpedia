-- Prove2me | Theorems.hex_f5.hex_28.Thm_GlobalTheory_CechOne_cechPt_face
-- name    : GlobalTheory.CechOne.cechPt_face
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T14:54:52.389469+00:00
-- url     : https://prove2.me/theorems/f528e6c0-07e9-597c-b387-9ece9babefe8
-- title:
--   Cech One: cech Pt face
-- statement:
--   The Cech One construction uses the cech Pt face property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L119-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingSumThreeTerms.lean#L119-L129

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.CechOne.cechPt_face {Y X : Scheme.{0}} (f : Y ⟶ X) (k : ℕ) {Z : Scheme.{0}} (x : Z ⟶ X)
    (y : Fin (k + 2) → (Z ⟶ Y)) (h : ∀ i, y i ≫ f = x) (i : Fin (k + 2)) :
    ((cech f).δ i).app (op Z) (cechPt f (k + 1) x y h) = cechPt f k x (fun j => y (i.succAbove j)) (fun j => h _) := by sorry
