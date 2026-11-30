-- Prove2me | Theorems.hex_e3.hex_d5.Thm_ColomboGeneralK2_tuple_weight_comp_perm
-- name    : ColomboGeneralK2.tuple_weight_comp_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:56.083937+00:00
-- url     : https://prove2.me/theorems/e3d526b7-dac4-5020-8b40-8bb02d73ffd3
-- title:
--   Colombo General K2: tuple weight comp perm
-- statement:
--   The weight product is unchanged by a permutation of tuple positions.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L60-L64
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L60-L64

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.tuple_weight_comp_perm {m s : Nat} (w : Fin s → R)
    (x : Fin m → Fin s) (σ : Equiv.Perm (Fin m)) :
    (∏ q, w (x (σ q))) = ∏ q, w (x q) := by sorry
