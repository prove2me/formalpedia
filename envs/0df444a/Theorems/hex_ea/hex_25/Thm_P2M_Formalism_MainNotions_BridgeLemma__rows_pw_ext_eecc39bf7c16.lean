-- Prove2me | Theorems.hex_ea.hex_25.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_pw_ext_eecc39bf7c16
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_pw_ext_eecc39bf7c16
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:57.46953+00:00
-- url     : https://prove2.me/theorems/ea25f5c7-375b-5225-af18-c842578652e6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows pw ext eecc39bf7c16: P2 M Formalism Main Notions Bridge Lemma  rows pw ext eecc39bf7c16
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows pw ext eecc39bf7c16 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows pw ext eecc39bf7c16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L33-L37

import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_pw_ext_eecc39bf7c16 : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_pw_ext» := P2M_Formalism_MainNotions_BridgeLemma__rows_pw_ext_eecc39bf7c16
