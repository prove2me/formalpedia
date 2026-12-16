-- Prove2me | Theorems.hex_f0.hex_0f.Thm_GlobalTheory_ZUnfWt_continuous_detPow
-- name    : GlobalTheory.ZUnfWt.continuous_detPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:01.748831+00:00
-- url     : https://prove2.me/theorems/f00fb3dd-c729-5864-8347-dcd9a5fc5833
-- title:
--   ZUnf Wt: continuous det Pow
-- statement:
--   The ZUnf Wt construction uses the continuous det Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LastRowCongruenceDetWeightMeasurableInvariant.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LastRowCongruenceDetWeightMeasurableInvariant.lean#L66-L68

import Mathlib
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_a7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowCongruenceDetWeightMeasurableInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.ZUnfWt
open GlobalTheory.ZUnf
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.ZUnfWt.continuous_detPow (x : ℝ) : Continuous (detPow E (m + 1) x) := by sorry
