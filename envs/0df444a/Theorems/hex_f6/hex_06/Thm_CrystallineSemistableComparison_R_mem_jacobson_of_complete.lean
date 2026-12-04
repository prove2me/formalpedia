-- Prove2me | Theorems.hex_f6.hex_06.Thm_CrystallineSemistableComparison_R_mem_jacobson_of_complete
-- name    : CrystallineSemistableComparison.R.mem_jacobson_of_complete
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:43:01.061888+00:00
-- url     : https://prove2.me/theorems/f6064e25-1498-55c4-9eae-13fe4e4df694
-- title:
--   R: mem jacobson of complete
-- statement:
--   The R construction uses the mem jacobson of complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L21-L22

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]

theorem CrystallineSemistableComparison.R.mem_jacobson_of_complete (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S] : ϖ ∈ (⊥ : Ideal S).jacobson := by sorry
