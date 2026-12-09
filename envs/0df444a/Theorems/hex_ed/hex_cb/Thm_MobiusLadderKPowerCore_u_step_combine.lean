-- Prove2me | Theorems.hex_ed.hex_cb.Thm_MobiusLadderKPowerCore_u_step_combine
-- name    : MobiusLadderKPowerCore.u_step_combine
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:22:46.849942+00:00
-- url     : https://prove2.me/theorems/edcbf47f-7b33-5eeb-86fb-4f5a433a8c92
-- title:
--   U step combine (ARR-2026-3FRAF1JZN79X0TCH)
-- statement:
--   Formalized theorem `MobiusLadderKPowerCore.u_step_combine` from **Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Power Mobius Ladders M_{2n}^{(k)}** (`ARR-2026-3FRAF1JZN79X0TCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MobiusLadderKPowerCore.lean` (`ARR-2026-3FRAF1JZN79X0TCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean#L169-L182

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem MobiusLadderKPowerCore.u_step_combine (s h p : Int) :
    -6 * (s * (h + 2 * p) * (h + p)) - -s * h * p
    = -s * (3 * h + 4 * p) * (2 * h + 3 * p) := by sorry
