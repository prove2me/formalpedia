-- Prove2me | Theorems.hex_ee.hex_ba.Thm_GlobalTheory_EtaValueBound_summable_zeta
-- name    : GlobalTheory.EtaValueBound.summable_zeta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:32:09.330576+00:00
-- url     : https://prove2.me/theorems/eeba43f3-397f-4861-8d7a-2a44c3ffe3ce
-- title:
--   Eta Value Bound: summable zeta
-- statement:
--   The Eta Value Bound construction uses the summable zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LValEtaBounds.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LValEtaBounds.lean#L14-L16

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LValEtaBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.EtaValueBound

theorem GlobalTheory.EtaValueBound.summable_zeta (M : ℕ) (hM : 2 ≤ M) : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ M) := by sorry
