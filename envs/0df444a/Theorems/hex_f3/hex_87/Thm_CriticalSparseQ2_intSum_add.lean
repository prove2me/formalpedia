-- Prove2me | Theorems.hex_f3.hex_87.Thm_CriticalSparseQ2_intSum_add
-- name    : CriticalSparseQ2.intSum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:26:25.886915+00:00
-- url     : https://prove2.me/theorems/f387aa60-d864-56b2-9d45-6a7dbb558710
-- title:
--   Int Sum add (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.intSum_add` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L40-L46

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.intSum_add : ∀ (m : Nat) (f g : Nat → Int),
    intSum m (fun k => f k + g k) = intSum m f + intSum m g := by sorry
