-- Prove2me | Theorems.hex_de.hex_73.Thm_Scott1980_Neighborhood_smashRetraction_eq_retractionOfSubsystem
-- name    : Scott1980.Neighborhood.smashRetraction_eq_retractionOfSubsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:24:05.752507+00:00
-- url     : https://prove2.me/theorems/de7345b3-76dd-5c0e-b8f5-afbddc9f1aca
-- title:
--   Neighborhood: smash Retraction eq retraction Of Subsystem
-- statement:
--   **Scott's `smash` combinator equals Proposition 8.2's canonical subsystem retraction.** Both
--   sides agree with `smashRetraction_mem_iff`'s closed form: the `Z = master` branch matches (both
--   sides always admit the master witness `Y = (smash D E).master`), and the "genuine pair" branch
--   matches by `exists_smash_witness` (`←`) and a direct case split on `(smash D E).mem Y` (`→`, using
--   that `Y ⊆ (prod D E).master` sandwiches `Z = master` when `Y` is itself the master, and that
--   `z.fst.mem`/`z.snd.mem` of a proper `Y`'s factors forces both coordinates non-`⊥`, `mem_bot`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L286-L305
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L286-L305

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.smashRetraction_eq_retractionOfSubsystem :
    smashRetraction (D := D) (E := E) = Subsystem.retractionOfSubsystem smash_subsystem_prod := by sorry
