-- Prove2me | Theorems.hex_e5.hex_07.Thm_ColomboGeneralK2_Odd_isOpen_centralSimplex
-- name    : ColomboGeneralK2.Odd.isOpen_centralSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:47.589276+00:00
-- url     : https://prove2.me/theorems/e5077b2d-7430-5eba-9868-64b3484fad93
-- title:
--   Odd: is Open central Simplex
-- statement:
--   The central simplex is open in the finite real product topology.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L21-L54
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L21-L54

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.isOpen_centralSimplex {m : Nat} (x : Fin (2 * m) → Real) :
    IsOpen (centralSimplex x) := by sorry
