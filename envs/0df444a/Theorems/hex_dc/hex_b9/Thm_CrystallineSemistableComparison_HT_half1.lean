-- Prove2me | Theorems.hex_dc.hex_b9.Thm_CrystallineSemistableComparison_HT_half1
-- name    : CrystallineSemistableComparison.HT.half1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:46.237826+00:00
-- url     : https://prove2.me/theorems/dcb9dcd6-32c3-5dae-a29b-6c9130b351d9
-- title:
--   HT: half1
-- statement:
--   The HT construction uses the half1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Half1.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Half1.lean#L17-L29

import Mathlib
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Definitions.hex_0b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_H1LiftNaturality
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Definitions.hex_ee.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Half1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.HT.half1 (ht : TFil l) {e : E.EtFam l K} (he : EtP e) : Half1 ht (fun {_} r {_} v x => IsLift ht e r v x) := by sorry
