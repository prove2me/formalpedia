-- Prove2me | Theorems.hex_f2.hex_05.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_restrict_id
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.restrict_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:38.027262+00:00
-- url     : https://prove2.me/theorems/f2050cf5-3a60-5daf-8cfc-5fe07a12e97a
-- title:
--   Simplex: restrict id
-- statement:
--   The Simplex construction uses the restrict id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L320-L324
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L320-L324

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.restrict_id (s : Simplex p d) :
    s.restrict (FaceMap.id d) = s := by sorry
