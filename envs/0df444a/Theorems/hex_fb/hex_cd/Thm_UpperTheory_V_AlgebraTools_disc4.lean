-- Prove2me | Theorems.hex_fb.hex_cd.Thm_UpperTheory_V_AlgebraTools_disc4
-- name    : UpperTheory.V.AlgebraTools.disc4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:31.439906+00:00
-- url     : https://prove2.me/theorems/fbcda744-39b9-4009-9af0-e6f61a872468
-- title:
--   Algebra Tools: disc4
-- statement:
--   The Algebra Tools construction uses the disc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/AdjugateCornerEqMinor.lean#L160-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/AdjugateCornerEqMinor.lean#L160-L254

import Mathlib
import Definitions.hex_79.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_AdjugateCornerEqMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
open WithZero

theorem UpperTheory.V.AlgebraTools.disc4 :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (x : Matrix (Fin 4) (Fin 4) K) (w : Fin 4 → ℤ), StrictAnti w → x 0 0 ≠ 0 → x.adjugate 3 3 ≠ 0 →
      (x.map (algebraMap K (RatFunc K)) * diagonal (fun i => (RatFunc.X : RatFunc K) ^ w i)).charpoly.Separable := by sorry
