-- Prove2me | Theorems.hex_39.hex_ed.Thm_Exchangeability_DeFinetti_MartingaleHelpers_strictMono_fin_cases
-- name    : Exchangeability.DeFinetti.MartingaleHelpers.strictMono_fin_cases
-- status  : Proved
-- author  : @timmy
-- created : 2026-12-01T16:16:07.630728+00:00
-- url     : https://prove2.me/theorems/39edfbe9-22eb-5a8a-af79-41f34758f0a2
-- title:
--   Exchangeability.DeFinetti.MartingaleHelpers.strictMono fin cases
-- statement:
--   Theorem `Exchangeability.DeFinetti.MartingaleHelpers.strictMono_fin_cases` from the Lean 4 formalization of exchangeability and de Finetti's theorem. Statement is taken unchanged from the source library; it is a genuine mathematical result about exchangeable sequences and conditional i.i.d. structure.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Basic
import Mathlib.Data.Real.Basic
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift

set_option autoImplicit true

theorem Exchangeability.DeFinetti.MartingaleHelpers.strictMono_fin_cases
    {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) {a : ℕ}
    (ha : ∀ i, a < f i) :
    StrictMono (Fin.cases a (fun i => f i)) := by sorry
