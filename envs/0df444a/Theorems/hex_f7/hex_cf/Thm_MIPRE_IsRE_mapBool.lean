-- Prove2me | Theorems.hex_f7.hex_cf.Thm_MIPRE_IsRE_mapBool
-- name    : MIPRE.IsRE.mapBool
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:46:26.638953+00:00
-- url     : https://prove2.me/theorems/f7cf16f4-8610-51fe-bfc6-abe460f53511
-- title:
--   Lemma `MIPRE.IsRE.mapBool`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.IsRE.mapBool`.
--
--   IsRE {z | z.map f ∈ L}
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.IsRE.mapBool {L : Set BitStr} (hL : IsRE L) (f : Bool → Bool) : IsRE {z | z.map f ∈ L} := by sorry
