-- Prove2me | Theorems.hex_de.hex_18.Thm_IntRootFindingCore_graeffe_root_squaring
-- name    : IntRootFindingCore.graeffe_root_squaring
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:59.12608+00:00
-- url     : https://prove2.me/theorems/de18c279-17d4-5e38-a9d1-acaf3ea07a6d
-- title:
--   Graeffe root squaring: Theorem 3 (Universal Graeffe Root-Squaring Identity & Root Preservation):
-- statement:
--   Theorem 3 (Universal Graeffe Root-Squaring Identity & Root Preservation):
--       For EVERY integer polynomial p : List Int and EVERY x : Int:
--         evalPoly p x * evalPoly p (-x) =
--           (evalPoly (polyEven p) (x * x)) ^ 2 - (x * x) * (evalPoly (polyOdd p) (x * x)) ^ 2.
--       In particular, if evalPoly p r = 0, then r^2 is an EXACT root of the Graeffe transform!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntRootFindingCore.graeffe_root_squaring` from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L101-L129

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.graeffe_root_squaring (p : List Int) (x : Int) :
    let E := evalPoly (polyEven p) (x * x)
    let O := evalPoly (polyOdd p) (x * x)
    evalPoly p x * evalPoly p (-x) = E * E - (x * x) * (O * O) := by sorry
