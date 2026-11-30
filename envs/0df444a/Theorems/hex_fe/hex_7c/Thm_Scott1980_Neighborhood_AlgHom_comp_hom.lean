-- Prove2me | Theorems.hex_fe.hex_7c.Thm_Scott1980_Neighborhood_AlgHom_comp_hom
-- name    : Scott1980.Neighborhood.AlgHom.comp_hom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:45:47.817374+00:00
-- url     : https://prove2.me/theorems/fe7cb684-9ac5-5cd0-a7b5-0129a51220cd
-- title:
--   Alg Hom: comp hom
-- statement:
--   The Alg Hom construction uses the comp hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition63.lean#L171-L172
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition63.lean#L171-L172

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v w
variable {Obj : Type u} [Category Obj]
variable {T : Endofunctor Obj}
open Scott1980.Neighborhood.AlgHom

theorem Scott1980.Neighborhood.AlgHom.comp_hom {A B C : TAlgebra T} (β : AlgHom B C) (α : AlgHom A B) :
    (β.comp α).hom = β.hom ⊚ α.hom := by sorry

attribute [defeq] Scott1980.Neighborhood.AlgHom.comp_hom
