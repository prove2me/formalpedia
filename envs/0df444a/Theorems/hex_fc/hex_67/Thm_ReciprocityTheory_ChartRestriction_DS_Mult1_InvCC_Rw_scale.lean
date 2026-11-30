-- Prove2me | Theorems.hex_fc.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Rw_scale
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Rw_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:51:46.641829+00:00
-- url     : https://prove2.me/theorems/fc67d2e2-e544-5c62-8dbc-5840b8ea7ac7
-- title:
--   Inv CC: Rw scale
-- statement:
--   The Inv CC construction uses the Rw scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L140-L147

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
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
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Rw_scale (c : ℝ) (q : List (Mat k r)) (f : Mat k r → ℂ) :
    (q.map (fun X => (c : ℂ) • X)).foldr RdV f = c ^ q.length • q.foldr RdV f := by sorry
