-- Prove2me | Theorems.hex_dc.hex_b6.Thm_GlobalTheory_UPel_HT_ObjMapComp_objMap_comp
-- name    : GlobalTheory.UPel.HT.ObjMapComp.objMap_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:40.181123+00:00
-- url     : https://prove2.me/theorems/dcb68be8-629c-571a-8df0-4510962615cc
-- title:
--   Obj Map Comp: obj Map comp
-- statement:
--   The Obj Map Comp construction uses the obj Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ObjMapCompBis.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ObjMapCompBis.lean#L32-L37

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_45.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ObjMapComp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {S S' S'' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R} {s'' : S'' ⟶ Sp R}
  {o : Obj b N s} {o' : Obj b N s'} {o'' : Obj b N s''} {f : S' ⟶ S} {g : S'' ⟶ S'}

theorem GlobalTheory.UPel.HT.ObjMapComp.objMap_comp : ∀ {p : ℕ} [Fact p.Prime] {D : GlobalTheory.UPel.HT.Datum p} {R : Type} [CommRing R]
    {b : GlobalTheory.UPel.HT.Base D R} {N : ℕ} {S S' S'' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R} {s'' : S'' ⟶ Sp R}
    (o : GlobalTheory.UPel.HT.Obj b N s) (o' : GlobalTheory.UPel.HT.Obj b N s') (o'' : GlobalTheory.UPel.HT.Obj b N s'') (f : S' ⟶ S)
    (g : S'' ⟶ S'), GlobalTheory.UPel.HT.ObjMap o'' o' g → GlobalTheory.UPel.HT.ObjMap o' o f →
      Nonempty (GlobalTheory.UPel.HT.ObjMap o'' o (g ≫ f)) := by sorry
