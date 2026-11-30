-- Prove2me | Theorems.hex_fc.hex_4e.Thm_Scott1980_Neighborhood_Exercise627_ext_of_principal
-- name    : Scott1980.Neighborhood.Exercise627.ext_of_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:06.767159+00:00
-- url     : https://prove2.me/theorems/fc4e85fb-cb93-5385-b91e-97f8b54fabf9
-- title:
--   Exercise627: ext of principal
-- statement:
--   Choice-free extensionality from agreement on principal inputs. Unlike `ext_of_toElementMap`
--   (which splits on the undecidable `V₀.mem X`), both sides of the relation carry domain membership via
--   `rel_dom`, so no case analysis — and hence no `Classical.choice` — is needed.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L483-L495
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L483-L495

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Exercise627.ext_of_principal {γ δ : Type*} {W₀ : NeighborhoodSystem γ} {W₁ : NeighborhoodSystem δ}
    {f g : ApproximableMap W₀ W₁}
    (h : ∀ (X : Set γ) (hX : W₀.mem X),
      f.toElementMap (W₀.principal hX) = g.toElementMap (W₀.principal hX)) : f = g := by sorry
