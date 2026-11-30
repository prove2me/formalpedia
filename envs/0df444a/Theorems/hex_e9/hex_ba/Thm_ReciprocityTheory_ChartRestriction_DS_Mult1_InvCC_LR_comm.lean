-- Prove2me | Theorems.hex_e9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_LR_comm
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.LR_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:06.325145+00:00
-- url     : https://prove2.me/theorems/e9baf6e1-f0ca-5d64-9b64-f37a6e82f58a
-- title:
--   Inv CC: LR comm
-- statement:
--   The Inv CC construction uses the LR comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L367-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L367-L400

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open Formalism.REAL
open Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.LR_comm {f : Mat k r → ℂ} (hf : CkOn ((2 : ℕ) : ℕ∞) (GV k r) f) {X Y : Mat k r} (hX : inLie k r X)
    (hY : inLie k r Y) {g : Mat k r} (hg : g ∈ GV k r) : LdV X (RdV Y f) g = RdV Y (LdV X f) g := by sorry
