-- Prove2me | Theorems.hex_f6.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_oddSet_disj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.oddSet_disj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:27:22.827758+00:00
-- url     : https://prove2.me/theorems/f69a7150-f912-4190-940e-112d01c2e7d2
-- title:
--   Pf: odd Set disj
-- statement:
--   The Pf construction uses the odd Set disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L193-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L193-L210

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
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
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.oddSet_disj (TT : Finset (Fin n')) (j j' : Fin (numSeg TT)) (h : j ≠ j') :
    Disjoint (oddSet TT j) (oddSet TT j') := by sorry
