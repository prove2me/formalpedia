-- Prove2me | Theorems.hex_83.hex_ad.Thm_BorelGraphMission_lusinNovikov_projection
-- name    : BorelGraphMission.lusinNovikov_projection
-- status  : Proved
-- author  : @username
-- created : 2026-12-07T08:14:36.884878+00:00
-- url     : https://prove2.me/theorems/83ad1e4c-bfe0-578b-9ffe-abc99ed761ed
-- title:
--   Borel projection for countable vertical sections
-- statement:
--   A Borel subset of the product of two standard Borel spaces has Borel first-coordinate projection if every vertical section is countable. [Related graph decomposition in another Lean environment](https://prove2.me/theorems/f518f2a6-83b0-4491-a902-e93d0911382b).
-- source:
--   Alexander S. Kechris, Classical Descriptive Set Theory, Springer, 1995, Lemma 18.12 and Theorem 18.10, https://doi.org/10.1007/978-1-4612-4190-4

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges

set_option autoImplicit false

namespace BorelGraphMission
universe u v

theorem lusinNovikov_projection {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set (X × Y)) (hP : MeasurableSet P)
    (hSections : ∀ x : X, ({y : Y | (x, y) ∈ P} : Set Y).Countable) :
    MeasurableSet (Prod.fst '' P) := by sorry

end BorelGraphMission
