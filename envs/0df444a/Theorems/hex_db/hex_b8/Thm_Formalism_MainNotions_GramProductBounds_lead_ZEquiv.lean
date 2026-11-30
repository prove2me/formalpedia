-- Prove2me | Theorems.hex_db.hex_b8.Thm_Formalism_MainNotions_GramProductBounds_lead_ZEquiv
-- name    : Formalism.MainNotions.GramProductBounds.lead_ZEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:22.673686+00:00
-- url     : https://prove2.me/theorems/dbb8aee3-8e8c-5852-87d4-00490f939e53
-- title:
--   Gram Product Bounds: lead ZEquiv
-- statement:
--   The Gram Product Bounds construction uses the lead ZEquiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean#L45-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductBounds.lean#L45-L69

import Definitions.hex_6a.hex_c0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InertPrimesSquareNormOfGeneral
import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K]

theorem Formalism.MainNotions.GramProductBounds.lead_ZEquiv {E : Type} [Field E] [NumberField E] {n : ℕ} {Z Z₂ : Matrix (Fin n) (Fin n) E}
    (h : ZEquiv Z Z₂) (l : ℕ) : leadMinorE Z₂ l = leadMinorE Z l := by sorry
