-- Prove2me | Theorems.hex_e0.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_unreal_continuous
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm.unreal_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:18.707264+00:00
-- url     : https://prove2.me/theorems/e0a757dd-8867-5d03-a858-460b36ac16c1
-- title:
--   Asm: unreal continuous
-- statement:
--   The Asm construction uses the unreal continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/Assembly.lean#L147-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/Assembly.lean#L147-L163

import Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
import Definitions.hex_53.hex_8a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm.unreal_continuous :
    Continuous fun x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r) =>
      (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _) : Mat k r) := by sorry
