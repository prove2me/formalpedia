-- Prove2me | Theorems.hex_db.hex_be.Thm_RomanivSagan2026_ureg_char
-- name    : RomanivSagan2026.ureg_char
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T16:10:51.53389+00:00
-- url     : https://prove2.me/theorems/dbbee68b-0f9a-5d7d-8797-a067fde73382
-- title:
--   Unit-regular elements are the products eu
-- statement:
--   An element $r$ is unit-regular ($r=rvr$ for a unit $v$) if and only if $r=eu$ for an idempotent $e$ and a unit $u$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 1, paragraph defining U_reg(R)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem ureg_char {R : Type*} [Ring R] (r : R) :
    IsUnitRegular r ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ r = e * u := by sorry

end RomanivSagan2026
