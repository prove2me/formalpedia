-- Prove2me | Theorems.hex_e0.hex_14.Thm_MarshallHall_forgetSubquiverPath_nil
-- name    : MarshallHall.forgetSubquiverPath_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:32.969153+00:00
-- url     : https://prove2.me/theorems/e0145ec3-a7ff-5897-8657-2079b43ed0b8
-- title:
--   Marshall Hall: forget Subquiver Path nil
-- statement:
--   The Marshall Hall construction uses the forget Subquiver Path nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L54-L56
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L54-L56

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm

theorem MarshallHall.forgetSubquiverPath_nil {V : Type u} [Quiver V]
    {P : WideSubquiver V} {a : P} :
    forgetSubquiverPath (Path.nil : @Path P P.quiver a a) = Path.nil := by sorry

attribute [defeq] MarshallHall.forgetSubquiverPath_nil
