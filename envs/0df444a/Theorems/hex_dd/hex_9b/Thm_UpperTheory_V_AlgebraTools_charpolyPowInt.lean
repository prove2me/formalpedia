-- Prove2me | Theorems.hex_dd.hex_9b.Thm_UpperTheory_V_AlgebraTools_charpolyPowInt
-- name    : UpperTheory.V.AlgebraTools.charpolyPowInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:07.421422+00:00
-- url     : https://prove2.me/theorems/dd9bbe5c-7a00-4fdb-b8d7-bcf8e93fb210
-- title:
--   Algebra Tools: charpoly Pow Int
-- statement:
--   The Algebra Tools construction uses the charpoly Pow Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/CharpolyPowInt.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/CharpolyPowInt.lean#L5-L36

import Mathlib
import Definitions.hex_70.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_CharpolyPowInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.charpolyPowInt :
    ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (S : Subring R) (M : Matrix ι ι R) (N : ℕ), 0 < N →
      (∀ i, (M ^ N).charpoly.coeff i ∈ S) → ∀ i, IsIntegral S (M.charpoly.coeff i) := by sorry
