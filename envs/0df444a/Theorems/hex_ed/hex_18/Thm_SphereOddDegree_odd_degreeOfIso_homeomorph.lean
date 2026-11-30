-- Prove2me | Theorems.hex_ed.hex_18.Thm_SphereOddDegree_odd_degreeOfIso_homeomorph
-- name    : SphereOddDegree.odd_degreeOfIso_homeomorph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:31:27.136069+00:00
-- url     : https://prove2.me/theorems/ed18598b-88fe-5701-b6a3-eb79231ad7e6
-- title:
--   Sphere Odd Degree: odd degree Of Iso homeomorph
-- statement:
--   **Parity wrapper.** The degree of a self-homeomorphism is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L142-L145
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L142-L145

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.odd_degreeOfIso_homeomorph {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    Odd (degreeOfIso e (h : C(Sphere n, Sphere n))) := by sorry
