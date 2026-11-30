-- Prove2me | Theorems.hex_fb.hex_c7.Thm_NRR_FoxNeuwirth_signedIncidence_relabel
-- name    : NRR.FoxNeuwirth.signedIncidence_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:13:43.679303+00:00
-- url     : https://prove2.me/theorems/fbc728ab-6c19-5601-82c2-6d1ebc2495c8
-- title:
--   Fox Neuwirth: signed Incidence relabel
-- statement:
--   Signed incidences are covariant under a change of cell orientations.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L92-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L92-L113

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.signedIncidence_relabel
    (sigma : Equiv.Perm (Fin p)) (a b : BarredPermutation p) :
    signedIncidence (a.relabel sigma) (b.relabel sigma) =
      a.orientationTransport sigma * b.orientationTransport sigma *
        signedIncidence a b := by sorry
