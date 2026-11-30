-- Prove2me | Theorems.hex_e3.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_CkOn_LdV
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_LdV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:49:19.396509+00:00
-- url     : https://prove2.me/theorems/e3b30f2b-a371-51f8-8e02-7a779cdd8cbf
-- title:
--   Inv CC: Ck On Ld V
-- statement:
--   The Inv CC construction uses the Ck On Ld V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L343-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L343-L353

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_LdV {m : ℕ} {f : Mat k r → ℂ} (hf : CkOn ((m + 1 : ℕ) : ℕ∞) (GV k r) f) {X : Mat k r}
    (hX : inLie k r X) : CkOn (m : ℕ∞) (GV k r) (LdV X f) := by sorry
