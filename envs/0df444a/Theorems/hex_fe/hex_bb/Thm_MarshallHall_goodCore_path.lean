-- Prove2me | Theorems.hex_fe.hex_bb.Thm_MarshallHall_goodCore_path
-- name    : MarshallHall.goodCore_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:29.774448+00:00
-- url     : https://prove2.me/theorems/febb3323-13e8-5898-8d1b-4274d19dc8a6
-- title:
--   Marshall Hall: good Core path
-- statement:
--   The Marshall Hall construction uses the good Core path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L250-L426
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L250-L426

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.goodCore_path
    (H : Subgroup (FreeGroup α))
    (A : Set (LeftCosetQuotient H)) (base : A)
    [MulAction (FreeGroup α) A]
    (word_action : ∀ (w : List (α × Bool)), coreCondition A w →
      ((FreeGroup.mk w : FreeGroup α) • base : A).1 =
        (Quotient.mk'' (wordValue w) : LeftCosetQuotient H))
    (w : List (α × Bool)) (hw : coreCondition A w) :
    let O : Set A := MulAction.orbit (FreeGroup α) base
    let baseO : O := ⟨base, MulAction.mem_orbit_self base⟩
    let V := ActionCategory (FreeGroup α) O
    letI : IsFreeGroupoid V := freeActionGroupoidIsFree α O
    let P := goodSymmetricSubquiver H (fun z : O => (z.1 : A).1)
    let r : P := ActionCategory.objEquiv (FreeGroup α) O baseO
    ∃ p : @Path (WideSubquiver.toType
        (Symmetrify (IsFreeGroupoid.Generators V)) P) P.quiver r
        (ActionCategory.objEquiv (FreeGroup α) O
          ((FreeGroup.mk w : FreeGroup α) • baseO)),
      (symPathHom (G := V)
        (a := (show Symmetrify (IsFreeGroupoid.Generators V) from
          (show V from r)))
        (forgetSubquiverPath p)).val = FreeGroup.mk w := by sorry
