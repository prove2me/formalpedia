-- Prove2me | Theorems.hex_fc.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_bvec_supW
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.bvec_supW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:45:33.500297+00:00
-- url     : https://prove2.me/theorems/fcba8e86-528a-5e80-80a4-05917b9da28a
-- title:
--   Inv Grp: bvec sup W
-- statement:
--   The Inv Grp construction uses the bvec sup W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L190-L193

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.bvec_supW (j : Fin (2 * r + k + 1)) (hj : isW k r j) : ∀ l, ¬ isW k r l → bvec j l = 0 := by sorry
