-- Prove2me | Theorems.hex_fb.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_mem_GV_iff_PG
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.mem_GV_iff_PG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:46.204621+00:00
-- url     : https://prove2.me/theorems/fbbf35c8-9b90-5707-a2e5-46de9fd3ea40
-- title:
--   Mult1: mem GV iff PG
-- statement:
--   The Mult1 construction uses the mem GV iff PG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L182-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L182-L201

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.mem_GV_iff_PG (g : Mat k r) :
    g ∈ GV k r ↔ Formalism.REAL.inUJ (epsG k r) (PG k r * g * PG k r) := by sorry
