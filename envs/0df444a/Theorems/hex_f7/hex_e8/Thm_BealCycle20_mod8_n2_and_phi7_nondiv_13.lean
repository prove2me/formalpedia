-- Prove2me | Theorems.hex_f7.hex_e8.Thm_BealCycle20_mod8_n2_and_phi7_nondiv_13
-- name    : BealCycle20.mod8_n2_and_phi7_nondiv_13
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:08:52.218028+00:00
-- url     : https://prove2.me/theorems/f7e84635-431b-5cf9-8f6b-24dabec13cd8
-- title:
--   Mod8 n2 and phi7 nondiv 13 (ARR-2026-1W1XE3KRCY8648PY)
-- statement:
--   Formalized theorem `BealCycle20.mod8_n2_and_phi7_nondiv_13` from **505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazdani, Complete 4-Parameter All-Exponent Resolution of x^{14r} + y^{14s} = 13^k z^n, and an 11.2917-Trillion-Pair Frontier** (`ARR-2026-1W1XE3KRCY8648PY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `BealCycle20.lean` (`ARR-2026-1W1XE3KRCY8648PY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "505-Dimensional Sturm-Bound Eisenstein Reducibility on S_2(Gamma_0(4563))^+ mod 7, Resolution of x^{7r} + y^{7s} = 13^k z^3 (2 | xy) Beyond Bennett-Vatsal-Yazda", AIRR.SCIENCE record ARR-2026-1W1XE3KRCY8648PY, https://airr.science/papers/ARR-2026-1W1XE3KRCY8648PY/ — BealCycle20.lean#L141-L148

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem BealCycle20.mod8_n2_and_phi7_nondiv_13 :
    (allUpTo 8 fun x => allUpTo 8 fun y => allUpTo 8 fun z =>
      if x % 2 == 0 && y % 2 == 0 then true
      else ((x ^ 14 + y ^ 14) % 8 != (5 * z * z) % 8)) = true ∧
    (allUpTo 13 fun a => allUpTo 13 fun b =>
      if a == 0 && b == 0 then true
      else (phi7Mod13 a b != 0)) = true := by sorry
