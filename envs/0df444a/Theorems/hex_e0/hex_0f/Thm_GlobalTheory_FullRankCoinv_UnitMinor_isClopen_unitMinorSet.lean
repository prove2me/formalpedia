-- Prove2me | Theorems.hex_e0.hex_0f.Thm_GlobalTheory_FullRankCoinv_UnitMinor_isClopen_unitMinorSet
-- name    : GlobalTheory.FullRankCoinv.UnitMinor.isClopen_unitMinorSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:05:09.170522+00:00
-- url     : https://prove2.me/theorems/e00f480e-a909-531b-a3f5-562b8c485348
-- title:
--   Unit Minor: is Clopen unit Minor Set
-- statement:
--   The Unit Minor construction uses the is Clopen unit Minor Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenUnitMinorSet.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenUnitMinorSet.lean#L37-L49

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSet
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.UnitMinor

theorem GlobalTheory.FullRankCoinv.UnitMinor.isClopen_unitMinorSet (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n d : ℕ) : IsClopen (unitMinorSet k n d) := by sorry
