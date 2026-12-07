-- Prove2me | Theorems.hex_f4.hex_94.Thm_GlobalTheory_PSerExist_norm_l_lt_one
-- name    : GlobalTheory.PSerExist.norm_l_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:59:50.856526+00:00
-- url     : https://prove2.me/theorems/f4942501-ba71-5084-88c8-0585e4db4deb
-- title:
--   PSer Exist: norm l lt one
-- statement:
--   The PSer Exist construction uses the norm l lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltZerosUntiltFrobeniusDoubleSeries.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltZerosUntiltFrobeniusDoubleSeries.lean#L12-L17

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusDoubleSeriesHasSumAndNormBoundsStatement
import Definitions.hex_8d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesOntoAndIndependentZerosStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusSeriesLinearIndependentOfFirstTerStatement
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftHasSumZeroOfSurjectiveModPrimeStatement
import Definitions.hex_95.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltZerosUntiltFrobeniusDoubleSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSerExist

theorem GlobalTheory.PSerExist.norm_l_lt_one (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by sorry
