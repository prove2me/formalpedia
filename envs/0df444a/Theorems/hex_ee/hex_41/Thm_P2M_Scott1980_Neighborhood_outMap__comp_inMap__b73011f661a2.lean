-- Prove2me | Theorems.hex_ee.hex_41.Thm_P2M_Scott1980_Neighborhood_outMap__comp_inMap__b73011f661a2
-- name    : P2M_Scott1980_Neighborhood_outMap__comp_inMap__b73011f661a2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:24.726631+00:00
-- url     : https://prove2.me/theorems/ee412833-e1c5-5bec-8544-44a92c371531
-- title:
--   P2 M Scott1980 Neighborhood out Map  comp in Map  b73011f661a2: P2 M Scott1980 Neighborhood out Map  comp in Map  b73011f661a2
-- statement:
--   **`out₁ ∘ in₀ = const ⊥`.** A left-injected element carries no right-hand information.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L178-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L178-L193

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_outMap__comp_inMap__b73011f661a2 :
    (outMap₁ (V₀ := V₀) (V₁ := V₁) (h₀ := h₀) (h₁ := h₁)).comp
        (inMap₀ (h₀ := h₀) (h₁ := h₁)) = constMap V₀ V₁.bot := by sorry

alias «Scott1980».«Neighborhood».«outMap₁_comp_inMap₀» := P2M_Scott1980_Neighborhood_outMap__comp_inMap__b73011f661a2
