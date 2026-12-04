-- Prove2me | Theorems.hex_e2.hex_dc.Thm_GlobalTheory_ZerosNearOne_main
-- name    : GlobalTheory.ZerosNearOne.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:08.320149+00:00
-- url     : https://prove2.me/theorems/e2dc5da2-9690-5941-8850-59a5cff0d170
-- title:
--   Zeros Near One: main
-- statement:
--   The Zeros Near One construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ImportsFurther.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ImportsFurther.lean#L8-L10

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_5d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DensityAndRegions
import Definitions.hex_39.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsFurther
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_c9.hex_b0.Thm_GlobalTheory_LandauPageRegion_main
import Theorems.hex_65.hex_59.Thm_GlobalTheory_LogDerivZeros_main
import Theorems.hex_52.hex_55.Thm_GlobalTheory_RealZeroNearOne_main
import Theorems.hex_10.hex_3f.Thm_GlobalTheory_ZeroFreeHalf_main
import Theorems.hex_76.hex_30.Thm_GlobalTheory_ZetaWide_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.ZerosNearOne

theorem GlobalTheory.ZerosNearOne.main : ∃ C1 c : ℝ, 0 < C1 ∧ 0 < c ∧ ∀ D : D7, adm6 D C1 c := by sorry
