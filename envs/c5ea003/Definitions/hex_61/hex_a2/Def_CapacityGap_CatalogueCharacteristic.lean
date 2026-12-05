-- Prove2me | Definitions.hex_61.hex_a2.Def_CapacityGap_CatalogueCharacteristic
-- name    : CapacityGap_CatalogueCharacteristic
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:26.734285+00:00
-- url     : https://prove2.me/theorems/61a22cb5-5021-508d-84e7-11898fbba43c
-- title:
--   Catalogue Characteristic (CapacityGap)
-- statement:
--   Catalogue Characteristic in the catalogue channel construction.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueCharacteristic.lean

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace Nonadditivity.DeterministicCatalogue

theorem odd_characteristic {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p : ℝ)) :
    (2 : ZMod p) ≠ 0 := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  have large : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
  exact fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) large)
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using eq))

end Nonadditivity.DeterministicCatalogue


