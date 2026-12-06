-- Prove2me | Theorems.hex_de.hex_ae.Thm_Kyprianou_Ch09_stageC_completeChapterNinePenaltyConventionsV4
-- name    : Kyprianou.Ch09.stageC_completeChapterNinePenaltyConventionsV4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:23:38.847069+00:00
-- url     : https://prove2.me/theorems/deae91f0-4a02-53d1-a2a5-4b3fae773aaf
-- title:
--   Chapter 9 cumulative goal with explicit game payoff conventions
-- statement:
--   Retain the sixteen whole results and exercises and all 22 milestones. Theorem 9.14 uses the published low-penalty repair, preserving the high-penalty convention and all other chapter statements.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.14; Baurdoux and Kyprianou (2008), §10.

import Mathlib
import Definitions.hex_a4.hex_ad.Def_Kyprianou_Ch09_SourceCertificates
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
import Definitions.hex_cc.hex_06.Def_Kyprianou_Ch09_GameVerificationCorrected
import Definitions.hex_1f.hex_bf.Def_Kyprianou_Ch09_GameRegimesExplicitTerminal
set_option autoImplicit false

namespace Kyprianou.Ch09

universe v

theorem stageC_completeChapterNinePenaltyConventionsV4 :
    certificate_result_9_1 ∧
    mckeanValueAndThresholdV2 ∧
    spectrallyNegativeMckeanScaleV2 ∧
    mckeanContinuousSmoothFitV2 ∧
    novikovShiryaevOptimalStoppingV2 ∧
    certificate_result_9_7 ∧
    certificate_result_9_8_corrected.{v} ∧
    certificate_result_9_9 ∧
    certificate_result_9_10 ∧
    certificate_result_9_11 ∧
    certificate_result_9_12 ∧
    gameSaddleVerificationV2 ∧
    gameTwoPenaltyRegimesWithExplicitConventions ∧
    certificate_result_9_15 ∧
    exercise9_1V2 ∧
    certificate_exercise_9_2 := by
  sorry

end Kyprianou.Ch09
