-- Prove2me | Theorems.hex_eb.hex_0d.Thm_MIPRE_isRE_iff
-- name    : MIPRE.isRE_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:29:13.530451+00:00
-- url     : https://prove2.me/theorems/eb0d1034-f517-566d-8b1a-7669de04f670
-- title:
--   Lemma `MIPRE.isRE_iff`
-- statement:
--   The Lean lemma `MIPRE.isRE_iff`, stated in the Prove2me vocabulary of the MIP* mission.
--
--   IsRE L ↔ REPred (· ∈ L)
--
--   It is one of the infrastructure lemmas for the `UnitalMIP` mission (arXiv:2609.39318); see the accompanying source repository for the surrounding development.
-- source:
--   Dong, Jiang, Qin, Yao, Zhou, A Dichotomy for MIP* in the Presence of Unital Noise, arXiv:2609.39318 -- computability infrastructure for the class IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.isRE_iff(L : Set BitStr) : IsRE L ↔ REPred (· ∈ L) := by sorry
