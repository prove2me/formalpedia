-- Prove2me | Theorems.hex_f7.hex_22.Thm_RomanivSagan2026_hierarchy
-- name    : RomanivSagan2026.hierarchy
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T16:58:01.078985+00:00
-- url     : https://prove2.me/theorems/f722a677-4436-5e80-9014-ef9b81220393
-- title:
--   The chain SClean, S2-good ⊆ SClear_sr ⊆ SClear_ur ⊆ Clear
-- statement:
--   Every strongly clean element and every strongly 2-good element is in $\mathrm{SClear}_{sr}$; $\mathrm{SClear}_{sr}\subseteq\mathrm{SClear}_{ur}\subseteq\mathrm{Clear}$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 1, chain of inclusions after Theorem 1

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem hierarchy {R : Type*} [Ring R] (a : R) :
    (IsStronglyClean a → IsSClearSR a) ∧ (IsStrongly2Good a → IsSClearSR a) ∧
    (IsSClearSR a → IsSClearUR a) ∧ (IsSClearUR a → IsClear a) := by sorry

end RomanivSagan2026
