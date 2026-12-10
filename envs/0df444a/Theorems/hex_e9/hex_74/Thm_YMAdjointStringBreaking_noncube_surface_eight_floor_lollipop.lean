-- Prove2me | Theorems.hex_e9.hex_74.Thm_YMAdjointStringBreaking_noncube_surface_eight_floor_lollipop
-- name    : YMAdjointStringBreaking.noncube_surface_eight_floor_lollipop
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:26:10.707165+00:00
-- url     : https://prove2.me/theorems/e974ba33-a913-5d33-a0f2-e95c76a1e11d
-- title:
--   Noncube surface eight floor lollipop: Branch (b): single-slab lollipop (|S_0| = 5): stem + C_4 covers <= 2 edges of p_0,
-- statement:
--   Branch (b): single-slab lollipop (|S_0| = 5): stem + C_4 covers <= 2 edges of p_0,
--       leaving >= 2 uncovered links on each slice (each spatial plaquette covers <= 1),
--       so |S| = 5 + |Y_0'| + |Y_1'| >= 5 + 2 + 2 = 9 >= 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.noncube_surface_eight_floor_lollipop` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L49-L55

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.noncube_surface_eight_floor_lollipop (y0 y1 : Nat)
    (h0 : 2 <= y0) (h1 : 2 <= y1) : 8 <= 5 + y0 + y1 := by sorry
