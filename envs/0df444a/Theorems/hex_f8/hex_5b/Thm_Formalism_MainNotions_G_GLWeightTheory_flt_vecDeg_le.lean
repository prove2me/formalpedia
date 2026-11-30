-- Prove2me | Theorems.hex_f8.hex_5b.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_vecDeg_le
-- name    : Formalism.MainNotions.G.GLWeightTheory.flt_vecDeg_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:58.126024+00:00
-- url     : https://prove2.me/theorems/f85b583a-8113-45d7-a7d2-fb1aa6f574c1
-- title:
--   GLWeight Theory: flt vec Deg le
-- statement:
--   The GLWeight Theory construction uses the flt vec Deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivativeValuationBounds.lean#L774-L777
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivativeValuationBounds.lean#L774-L777

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.flt_vecDeg_le {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (al : ι × Fin n →₀ ℕ) :
    vecDeg LL S al ≤ al.sum fun _ k => k := by sorry
