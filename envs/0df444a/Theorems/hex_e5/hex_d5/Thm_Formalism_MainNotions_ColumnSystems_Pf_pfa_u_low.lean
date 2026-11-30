-- Prove2me | Theorems.hex_e5.hex_d5.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfa_u_low
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pfa_u_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:53.991296+00:00
-- url     : https://prove2.me/theorems/e5d569a2-f070-5e73-8bb4-cddfe38a6a74
-- title:
--   Pf: pfa u low
-- statement:
--   The Pf construction uses the pfa u low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreesLargeOfStd.lean#L215-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreesLargeOfStd.lean#L215-L224

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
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

theorem Formalism.MainNotions.ColumnSystems.Pf.pfa_u_low [NeZero r] (hP : IsPair A Ai Ci mu lam) (q : ℝ)
    (hN : ∀ i : Fin s, (∑ l : Fin s, if l.val < i.val then (Ai l : ℝ) else 0) ≤ q * Ai i) (i : Fin s) :
    -(q * (Ai i : ℝ)) ≤ ((pairO mu Ai i - pairRho mu i.val : ℤ) : ℝ) := by sorry
