-- Prove2me | Theorems.hex_e9.hex_69.Thm_GlobalTheory_PTypicalTangent_delete_step
-- name    : GlobalTheory.PTypicalTangent.delete_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:48:45.15324+00:00
-- url     : https://prove2.me/theorems/e969681c-2488-4d71-a10a-ef9bd8fce6b9
-- title:
--   PTypical Tangent: delete step
-- statement:
--   The PTypical Tangent construction uses the delete step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L142-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L142-L196

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.PTypicalTangent.delete_step [IsAlgClosed C] [CharZero C] (G : LogFGL v d) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : C) = 1) {l : ℕ} (hl2 : 2 ≤ l) (hpl : ¬ p ∣ l) {ga : Fin d → PowerSeries C}
    (hg : PTGood v ga) :
    ∃ s : Fin d → PowerSeries C, PTGood v s ∧ PTAgree l s ga ∧ ∀ a m,
      PowerSeries.coeff m (G.lgCurve s a) =
        if l ∣ m then 0 else PowerSeries.coeff m (G.lgCurve ga a) := by sorry
