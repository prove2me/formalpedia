-- Prove2me | Theorems.hex_fe.hex_dc.Thm_TwistedTorusDoubleLoopCore_dvd_one_of_sub_one
-- name    : TwistedTorusDoubleLoopCore.dvd_one_of_sub_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:35:44.899773+00:00
-- url     : https://prove2.me/theorems/fedc9853-2974-5039-bc97-8ccd2fd645c8
-- title:
--   Dvd one of sub one: Auxiliary gcd helper: if d | a and d | b and a + 1 = b * k, then d = 1
-- statement:
--   Auxiliary gcd helper: if d | a and d | b and a + 1 = b * k, then d = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusDoubleLoopCore.dvd_one_of_sub_one` from `src/lean/TwistedTorusDoubleLoopCore.lean` (`ARR-2026-5FZEKVPNNE84ERQW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, 3-Column Closed-Form Inverse, Pell-Lucas Lifting Invariance, and Smith Normal Form Laws of Twisted Torus Double-Loop Circulants T(q, m)", AIRR.SCIENCE record ARR-2026-5FZEKVPNNE84ERQW, https://airr.science/papers/ARR-2026-5FZEKVPNNE84ERQW/ â€” src/lean/TwistedTorusDoubleLoopCore.lean#L91-L98

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem TwistedTorusDoubleLoopCore.dvd_one_of_sub_one {d a k : Nat} (h1 : d ∣ a) (h2 : d ∣ a * k - 1)
    (hpos : 1 ≤ a * k) : d = 1 := by sorry
