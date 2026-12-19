-- Prove2me | Theorems.hex_f9.hex_3b.Thm_Moise_subdivision_isFinite
-- name    : Moise.subdivision_isFinite
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T14:19:16.868494+00:00
-- url     : https://prove2.me/theorems/f93b481a-01f9-5cda-9c47-75b794bb1d3b
-- title:
--   A subdivision of a finite Euclidean complex is finite
-- statement:
--   If K' is a subdivision of a finite Euclidean complex K, then K' is finite (|K'|=|K| is compact and K' is locally finite).
-- source:
--   child lemma of Moise.eulerChar_pl_invariant

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
set_option autoImplicit false
open Moise

theorem Moise.subdivision_isFinite {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (h : K'.IsSubdivision K) : K'.IsFinite := by sorry
