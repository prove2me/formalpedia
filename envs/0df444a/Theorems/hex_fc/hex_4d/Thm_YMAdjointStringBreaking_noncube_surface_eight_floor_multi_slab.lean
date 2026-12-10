-- Prove2me | Theorems.hex_fc.hex_4d.Thm_YMAdjointStringBreaking_noncube_surface_eight_floor_multi_slab
-- name    : YMAdjointStringBreaking.noncube_surface_eight_floor_multi_slab
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:26:01.217198+00:00
-- url     : https://prove2.me/theorems/fc4d6273-c244-54b2-a77f-0bf7f4ac3b24
-- title:
--   Noncube surface eight floor multi slab: Branch (a): multi-slab surface (two slabs each >= 4) gives |S| >= 8
-- statement:
--   Branch (a): multi-slab surface (two slabs each >= 4) gives |S| >= 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.noncube_surface_eight_floor_multi_slab` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L44-L47

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.noncube_surface_eight_floor_multi_slab (s1 s2 : Nat)
    (h1 : 4 <= s1) (h2 : 4 <= s2) : 8 <= s1 + s2 := by sorry
