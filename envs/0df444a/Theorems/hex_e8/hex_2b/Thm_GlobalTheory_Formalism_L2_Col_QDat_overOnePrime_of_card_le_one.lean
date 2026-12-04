-- Prove2me | Theorems.hex_e8.hex_2b.Thm_GlobalTheory_Formalism_L2_Col_QDat_overOnePrime_of_card_le_one
-- name    : GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_of_card_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:09.75708+00:00
-- url     : https://prove2.me/theorems/e82b5a69-b153-5fb8-b382-9e98f23d6c65
-- title:
--   QDat: over One Prime of card le one
-- statement:
--   The QDat construction uses the over One Prime of card le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L128-L129

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits

theorem GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_of_card_le_one {X : Fields} (Z : QDat X) (p : ℕ) (h : Z.Q.card ≤ 1) : QDat.OverOnePrime Z p := by sorry
