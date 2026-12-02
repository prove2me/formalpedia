-- Prove2me | Theorems.hex_f0.hex_62.Thm_MarshallHall_GeneralGrushko_exists_nonloop_incident_of_symm_path
-- name    : MarshallHall.GeneralGrushko.exists_nonloop_incident_of_symm_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:28:56.652882+00:00
-- url     : https://prove2.me/theorems/f0623d4a-2ba7-5719-b1f2-2541487cb277
-- title:
--   General Grushko: exists nonloop incident of symm path
-- statement:
--   The General Grushko construction uses the exists nonloop incident of symm path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnsafe.lean#L64-L100
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnsafe.lean#L64-L100

import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.exists_nonloop_incident_of_symm_path
    {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b)
    (hab : (show V from a) ≠ (show V from b)) :
    ∃ e : AllArrow (V := V),
      (allArrowSource e = (show V from b) ∨
        allArrowTarget e = (show V from b)) ∧
      allArrowSource e ≠ allArrowTarget e := by sorry
