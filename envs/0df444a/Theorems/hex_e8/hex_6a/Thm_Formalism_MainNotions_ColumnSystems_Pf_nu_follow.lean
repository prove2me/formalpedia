-- Prove2me | Theorems.hex_e8.hex_6a.Thm_Formalism_MainNotions_ColumnSystems_Pf_nu_follow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nu_follow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:26:52.033852+00:00
-- url     : https://prove2.me/theorems/e86af065-c8ba-41b8-8df9-db9a80b00fa1
-- title:
--   Pf: nu follow
-- statement:
--   The Pf construction uses the nu follow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseThresholdRatioConsecutive.lean#L13-L28

import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Definitions.hex_5a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseThresholdRatioConsecutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}

theorem Formalism.MainNotions.ColumnSystems.Pf.nu_follow (hP : IsPair A Ai Ci mu lam) (hr : s ≤ r) (i : ℕ) :
    ∀ d : ℕ, i + d < s → wbK mu (2 * i + 3) (r - 1) ≤ wbK mu (2 * (i + d) + 3) (r - 1 - d) := by sorry
