-- Prove2me | Theorems.hex_e3.hex_3c.Thm_DirectedMap_Dihomotopic_equivalence
-- name    : DirectedMap.Dihomotopic.equivalence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:25:53.227452+00:00
-- url     : https://prove2.me/theorems/e33c145f-12e5-52af-a8b7-e3ba38e897db
-- title:
--   Dihomotopic: equivalence
-- statement:
--   The Dihomotopic construction uses the equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L447-L447
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_homotopy.lean#L447-L447

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.Dihomotopic

theorem DirectedMap.Dihomotopic.equivalence : Equivalence (@Dihomotopic X Y _ _) := by sorry
