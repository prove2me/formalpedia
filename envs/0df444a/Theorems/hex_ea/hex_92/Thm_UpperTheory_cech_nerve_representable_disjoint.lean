-- Prove2me | Theorems.hex_ea.hex_92.Thm_UpperTheory_cech_nerve_representable_disjoint
-- name    : UpperTheory.cech_nerve_representable_disjoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:56.602745+00:00
-- url     : https://prove2.me/theorems/ea928b47-ea24-58d1-b686-4cba24485210
-- title:
--   Upper Theory: cech nerve representable disjoint
-- statement:
--   The Upper Theory construction uses the cech nerve representable disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNerveRepresentableDisjoint.lean#L99-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNerveRepresentableDisjoint.lean#L99-L123

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_ed.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechNerveRepresentableDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut

theorem UpperTheory.cech_nerve_representable_disjoint :
    ∀ {V Y : Scheme.{0}} (f : V ⟶ Y), (∃ (ι : Type) (O : ι → Scheme.{0}) (j : ∀ a, O a ⟶ V), (∀ a, IsOpenImmersion (j a)) ∧ (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) ∧ (∀ y : V, ∃ a, y ∈ Set.range (j a)) ∧ ∀ a, IsOpenImmersion (j a ≫ f)) → ∀ p : ℕ, ∃ (Z : Scheme.{0}) (g : Z ⟶ Y) (e : yoneda.obj Z ≅ (cech f).obj (op (SimplexCategory.mk p))),
      e.hom ≫ (cechAug f).app (op (SimplexCategory.mk p)) = yoneda.map g ∧ (∃ (ι : Type) (O : ι → Scheme.{0}) (j : ∀ a, O a ⟶ Z), (∀ a, IsOpenImmersion (j a)) ∧ (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) ∧ (∀ y : Z, ∃ a, y ∈ Set.range (j a)) ∧ ∀ a, IsOpenImmersion (j a ≫ g)) := by sorry
