-- Prove2me | Theorems.hex_dc.hex_29.Thm_Scott1980_Neighborhood_Proposition77_dsharp_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.Proposition77.dsharp_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:25.509713+00:00
-- url     : https://prove2.me/theorems/dc290475-3f0e-50b3-a57f-fdd31502cbe6
-- title:
--   Proposition77: dsharp is Effectively Given
-- statement:
--   **Proposition 7.7 (Scott 1981, PRG-19).** If `D` is effectively given, so is `D^§`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition77.lean#L916-L919
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition77.lean#L916-L919

import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (fcons feq finter : ℕ → ℕ)

theorem Scott1980.Neighborhood.Proposition77.dsharp_isEffectivelyGiven (P : ComputablePresentation D)
    (hD : ∀ X, D.mem X → X.Nonempty) :
    (Dsharp D hD).IsEffectivelyGiven := by sorry
