-- Prove2me | Theorems.hex_db.hex_d5.Thm_CrystallineSemistableComparison_isIntegral_iff_norm_le
-- name    : CrystallineSemistableComparison.isIntegral_iff_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:13.381574+00:00
-- url     : https://prove2.me/theorems/dbd527bc-a2a2-4f67-8e78-554e1f4959b7
-- title:
--   Crystalline Semistable Comparison: is Integral iff norm le
-- statement:
--   The Crystalline Semistable Comparison construction uses the is Integral iff norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean#L16-L28

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.isIntegral_iff_norm_le (x : PadicAlgCl l) : IsIntegral ℤ_[l] x ↔ ‖x‖ ≤ 1 := by sorry
