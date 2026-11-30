-- Prove2me | Theorems.hex_ef.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Lw_congr
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Lw_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:51:43.818359+00:00
-- url     : https://prove2.me/theorems/eff0d561-475f-55ce-a211-347acfd1579f
-- title:
--   Inv CC: Lw congr
-- statement:
--   The Inv CC construction uses the Lw congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L40-L47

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Lw_congr (q : List (Mat k r)) (hq : ∀ X ∈ q, inLie k r X) {f₁ f₂ : Mat k r → ℂ}
    (h : ∀ g ∈ GV k r, f₁ g = f₂ g) : ∀ g ∈ GV k r, q.foldr LdV f₁ g = q.foldr LdV f₂ g := by sorry
