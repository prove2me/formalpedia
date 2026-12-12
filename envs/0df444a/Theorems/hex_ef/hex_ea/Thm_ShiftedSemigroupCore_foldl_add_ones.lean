-- Prove2me | Theorems.hex_ef.hex_ea.Thm_ShiftedSemigroupCore_foldl_add_ones
-- name    : ShiftedSemigroupCore.foldl_add_ones
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:50:44.578388+00:00
-- url     : https://prove2.me/theorems/efeaba4a-ae5c-5fb3-b09c-9b55bf913a88
-- title:
--   Foldl add ones: Helper: adding `1` to every digit adds `geomSpan d m`
-- statement:
--   Helper: adding `1` to every digit adds `geomSpan d m`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.foldl_add_ones` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L584-L595

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.foldl_add_ones (d : Nat) (c : Nat → Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc j => acc + (c j + 1) * d ^ j) 0 =
    (List.range m).foldl (fun acc j => acc + c j * d ^ j) 0 + geomSpan d m := by sorry
