-- Prove2me | Theorems.hex_e6.hex_71.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det
-- name    : ColomboGeneralK2.groupedSelectedPairMatrix_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:04.170616+00:00
-- url     : https://prove2.me/theorems/e671f5d9-0ce8-4afd-b555-6c63c15bd1f3
-- title:
--   Colombo General K2: grouped Selected Pair Matrix det
-- statement:
--   Grouping the columns contributes exactly the de Bruijn shuffle sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L193-L199
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L193-L199

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.groupedSelectedPairMatrix_det {R I : Type*} [CommRing R] {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    (groupedSelectedPairMatrix Z pairs).det =
      (-1 : R) ^ (m.choose 2) * (selectedPairMatrix Z pairs).det := by sorry
