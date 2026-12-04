-- Prove2me | Theorems.hex_f5.hex_2c.Thm_GlobalTheory_Mass_TotalMass_real_eq
-- name    : GlobalTheory.Mass.TotalMass.real_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:10:22.183065+00:00
-- url     : https://prove2.me/theorems/f52c9fa4-c59a-5005-a527-7509934c5789
-- title:
--   Total Mass: real eq
-- statement:
--   The Total Mass construction uses the real eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassLatticesOrbitsSubspacesSharpExponent.lean#L160-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassLatticesOrbitsSubspacesSharpExponent.lean#L160-L176

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FewOrbitsSubspacesHermitianLatticeDiscriminant
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
import Definitions.hex_ef.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.TotalMass

theorem GlobalTheory.Mass.TotalMass.real_eq (d i j : ℕ) (L c : ℝ) (hd : d ≠ 0) (hi : i ≠ 0) :
    (i : ℝ) ^ ((j : ℝ) + L) * (c * ((d ^ 2 : ℕ) : ℝ) ^ ((j : ℝ) / 2)) =
      c * ((d * i : ℕ) : ℝ) ^ j * ((d * i : ℕ) : ℝ) ^ L / (d : ℝ) ^ L := by sorry
