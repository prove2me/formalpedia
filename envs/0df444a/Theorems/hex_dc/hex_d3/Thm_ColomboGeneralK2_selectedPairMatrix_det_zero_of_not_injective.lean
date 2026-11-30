-- Prove2me | Theorems.hex_dc.hex_d3.Thm_ColomboGeneralK2_selectedPairMatrix_det_zero_of_not_injective
-- name    : ColomboGeneralK2.selectedPairMatrix_det_zero_of_not_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:55.052879+00:00
-- url     : https://prove2.me/theorems/dcd3439e-da8c-51e1-a1ee-308da6c179c9
-- title:
--   Colombo General K2: selected Pair Matrix det zero of not injective
-- statement:
--   A repeated label gives two identical left columns, hence zero determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L21-L35
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L21-L35

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.selectedPairMatrix_det_zero_of_not_injective {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (x : Fin m → Fin s)
    (hx : ¬ Function.Injective x) :
    (selectedPairMatrix Z (List.Vector.ofFn x)).det = 0 := by sorry
