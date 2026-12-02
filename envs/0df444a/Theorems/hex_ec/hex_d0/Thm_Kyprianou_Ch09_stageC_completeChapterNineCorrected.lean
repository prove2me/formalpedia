-- Prove2me | Theorems.hex_ec.hex_d0.Thm_Kyprianou_Ch09_stageC_completeChapterNineCorrected
-- name    : Kyprianou.Ch09.stageC_completeChapterNineCorrected
-- status  : Open
-- author  : @pageman
-- created : 2026-12-02T14:18:47.112708+00:00
-- url     : https://prove2.me/theorems/ecd07b33-1669-5743-b6b7-1a88d5cfb88a
-- title:
--   Complete Chapter 9 (corrected): the sixteen source certificates with corrected Lemma 9.8
-- statement:
--   For every original full-quantification theorem, lemma, corollary or exercise of Chapter 9 of Kyprianou (2006), establish all fourteen numbered source-result propositions and both complete three-part exercise propositions simultaneously.
--
--   The card is the direct conjunction of exactly sixteen source-certified propositions — the same fifteen certificates as the falsified parent `Kyprianou.Ch09.stageC_completeChapterNine`, with the seventh conjunct replaced by the corrected Lemma 9.8 certificate `certificate_result_9_8_corrected.{v}` (polynomial-form Appell hypothesis family, see `Definitions.Def_Kyprianou_Ch09_AppellSourceCorrected`). The original seventh conjunct was machine-disproved (submission 9ed99fed-3e8b-44c9-bdf5-a70c554092c5): Mathlib's `deriv` returns the junk value $0$ at non-differentiability points, so the function-form ladder admitted an undetected jump at a zero of $Q_k$. Under the corrected polynomial-form family the ladder binds at every real point and the conjunct is true; the other fifteen conjuncts are carried over unchanged. All stopping, derivative and boundary cases are interpreted by the full formal Lean propositions; the process and filtration conventions follow the published completed natural filtration on a `Type`-sample space.
-- source:
--   Kyprianou (2006), Chapter 9, printed pp. 239-270, PDF pp. 247-278, author solutions PDF pp. 357-361; seventh conjunct corrected after submission 9ed99fed-3e8b-44c9-bdf5-a70c554092c5 disproved the function-form parent.

import Mathlib
import Definitions.hex_a4.hex_ad.Def_Kyprianou_Ch09_SourceCertificates
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
set_option autoImplicit false

namespace Kyprianou.Ch09

universe v

theorem stageC_completeChapterNineCorrected :
  certificate_result_9_1 ∧
    certificate_result_9_2 ∧
    certificate_result_9_3 ∧
    certificate_result_9_4 ∧
    certificate_result_9_6 ∧
    certificate_result_9_7 ∧
    certificate_result_9_8_corrected.{v} ∧
    certificate_result_9_9 ∧
    certificate_result_9_10 ∧
    certificate_result_9_11 ∧
    certificate_result_9_12 ∧
    certificate_result_9_13 ∧
    certificate_result_9_14 ∧
    certificate_result_9_15 ∧
    certificate_exercise_9_1 ∧
    certificate_exercise_9_2 := by
  sorry

end Kyprianou.Ch09
