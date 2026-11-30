-- Prove2me | Theorems.hex_e6.hex_1c.Thm_GlobalTheory_Et_Small_lan_preservesFiniteLimits
-- name    : GlobalTheory.Et.Small.lan_preservesFiniteLimits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:48:34.246283+00:00
-- url     : https://prove2.me/theorems/e61c76ca-23a4-5bba-a56f-a897d99dfcdb
-- title:
--   Small: lan preserves Finite Limits
-- statement:
--   The Small construction uses the lan preserves Finite Limits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L85-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L85-L112

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.Et.Small.lan_preservesFiniteLimits {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (E : Type u₃) [Category.{v₃} E] [HasFiniteLimits E] (F : C ⥤ D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E]
    (h : ∀ X : D, HasExactColimitsOfShape (CostructuredArrow F X) E) :
    PreservesFiniteLimits (F.lan : (C ⥤ E) ⥤ D ⥤ E) := by sorry
