-- Prove2me | Theorems.hex_fb.hex_84.Thm_NRR_FoxNeuwirth_signedIncidence_of_facet
-- name    : NRR.FoxNeuwirth.signedIncidence_of_facet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:31.571612+00:00
-- url     : https://prove2.me/theorems/fb84be7f-0ee2-5a9c-8696-34d5f5a1acc5
-- title:
--   Fox Neuwirth: signed Incidence of facet
-- statement:
--   The Fox Neuwirth construction uses the signed Incidence of facet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L57-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L57-L60

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.signedIncidence_of_facet
    {a b : BarredPermutation p} (h : a.IsFacet b) :
    signedIncidence a b = a.orientationSign * b.orientationSign := by sorry
