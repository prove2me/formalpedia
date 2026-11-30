-- Prove2me | Theorems.hex_fe.hex_18.Thm_Formalism_MainNotions_flipOneThree_Pf_top_bounds
-- name    : Formalism.MainNotions.flipOneThree.Pf.top_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:32.966233+00:00
-- url     : https://prove2.me/theorems/fe185238-f230-5b64-a3ea-0da75382ad74
-- title:
--   Pf: top bounds
-- statement:
--   The Pf construction uses the top bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L66-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L66-L107

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.top_bounds (mm P Q ccl : ℕ) (lam : Fin (mm + 2) → ℤ) (hanti : Antitone lam) (h0 : lam 0 = (P : ℤ) + ccl)
    (hl : lam (Fin.last (mm + 1)) = -(Q : ℤ) - ccl) (hmid : ∀ j : Fin mm, |lam j.castSucc.succ| ≤ ccl)
    (t : ℝ) (ht : 0 ≤ t) (hP : ((2 * ccl : ℕ) : ℝ) ≤ t * P) (hQ : ((2 * ccl : ℕ) : ℝ) ≤ t * Q) :
    0 < (weylDim mm (fun j => lam j.castSucc.succ) : ℝ) ∧
    (weylDim mm (fun j => lam j.castSucc.succ) : ℝ) * (weylDim (mm + 2) (hwt mm P Q) : ℝ) ≤
      (weylDim (mm + 2) lam : ℝ) ∧
    (weylDim (mm + 2) lam : ℝ) ≤ (1 + t) ^ (2 * mm + 1) *
      ((weylDim mm (fun j => lam j.castSucc.succ) : ℝ) * (weylDim (mm + 2) (hwt mm P Q) : ℝ)) := by sorry
