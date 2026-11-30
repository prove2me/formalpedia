-- Prove2me | Theorems.hex_e4.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_conjT
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.gN_conjT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:49:15.353254+00:00
-- url     : https://prove2.me/theorems/e454162e-d7a2-5783-8327-0a0f20432f5f
-- title:
--   Dec A: g N conj T
-- statement:
--   The Dec A construction uses the g N conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L123-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L123-L128

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.gN_conjT {k r : ℕ} (g : Mat k r) : Formalism.FourierDecayAlt.B.gN gᴴ = Formalism.FourierDecayAlt.B.gN g := by sorry
