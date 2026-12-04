-- Prove2me | Theorems.hex_e2.hex_a0.Thm_GlobalTheory_Formalism_L2_Col_QDat_overOnePrime_iff
-- name    : GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:16.75674+00:00
-- url     : https://prove2.me/theorems/e2a0a27b-fdc7-58b5-a63b-de9fea7bd463
-- title:
--   QDat: over One Prime iff
-- statement:
--   The QDat construction uses the over One Prime iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L99-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean#L99-L116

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

theorem GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_iff {X : Fields} (Z : QDat X) (p : ℕ) :
    QDat.OverOnePrime Z p ↔ ∀ P ∈ Z.Q, ∀ P' ∈ Z.Q, ((p : ℕ) : 𝓞 X.E) ∈ P.asIdeal → ((p : ℕ) : 𝓞 X.E) ∈ P'.asIdeal →
      ∀ x : 𝓞 X.E, (x : X.E) ∈ X.Kq → x ∈ P.asIdeal → x ∈ P'.asIdeal := by sorry
