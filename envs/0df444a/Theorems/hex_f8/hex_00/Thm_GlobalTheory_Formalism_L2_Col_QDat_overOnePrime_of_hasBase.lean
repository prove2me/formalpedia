-- Prove2me | Theorems.hex_f8.hex_00.Thm_GlobalTheory_Formalism_L2_Col_QDat_overOnePrime_of_hasBase
-- name    : GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_of_hasBase
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:16.984217+00:00
-- url     : https://prove2.me/theorems/f800e520-427e-5f4d-ac91-a224a7647207
-- title:
--   QDat: over One Prime of has Base
-- statement:
--   The QDat construction uses the over One Prime of has Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L131-L137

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

theorem GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_of_hasBase {X : Fields} {Z : QDat X} {p : ℕ} (h : Z.HasBase p) (hf : X.f = 1) :
    QDat.OverOnePrime Z p := by sorry
