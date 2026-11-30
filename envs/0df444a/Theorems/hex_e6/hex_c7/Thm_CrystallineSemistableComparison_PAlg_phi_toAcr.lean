-- Prove2me | Theorems.hex_e6.hex_c7.Thm_CrystallineSemistableComparison_PAlg_phi_toAcr
-- name    : CrystallineSemistableComparison.PAlg.phi_toAcr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:14:14.120444+00:00
-- url     : https://prove2.me/theorems/e6c75bca-bce1-55e0-846c-58a7f6e2c8d3
-- title:
--   PAlg: phi to Acr
-- statement:
--   The PAlg construction uses the phi to Acr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/MapUgAlgebraMap.lean#L354-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/MapUgAlgebraMap.lean#L354-L354

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.PAlg
variable (A B C : PAlg l)
variable {A B C}
variable (A)

theorem CrystallineSemistableComparison.PAlg.phi_toAcr (n : ℕ) (x : A.W) : A.phi n (A.toAcr n x) = A.toAcr n (A.phiW x) := by sorry
