-- Prove2me | Theorems.hex_dd.hex_50.Thm_Formalism_MainNotions_G_GLWeightTheory_last_column_weight_eq
-- name    : Formalism.MainNotions.G.GLWeightTheory.last_column_weight_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:48.425134+00:00
-- url     : https://prove2.me/theorems/dd50c2de-f8e5-56ca-a70f-300194ed1184
-- title:
--   GLWeight Theory: last column weight eq
-- statement:
--   The GLWeight Theory construction uses the last column weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L124-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L124-L136

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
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
open Classical

theorem Formalism.MainNotions.G.GLWeightTheory.last_column_weight_eq {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
    (m : ι × Fin r →₀ ℕ) :
    eWt LL S m = ∑ i : ι, (if i ∈ S then
      (if LL.vec i then (m (i, lastIdx r) : ℤ) else -(m (i, lastIdx r) : ℤ)) else 0) := by sorry
