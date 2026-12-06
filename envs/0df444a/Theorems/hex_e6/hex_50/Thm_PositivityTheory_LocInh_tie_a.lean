-- Prove2me | Theorems.hex_e6.hex_50.Thm_PositivityTheory_LocInh_tie_a
-- name    : PositivityTheory.LocInh.tie_a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:59.934241+00:00
-- url     : https://prove2.me/theorems/e6502a27-c1e0-5f30-9032-c7f25a1ae937
-- title:
--   Loc Inh: tie a
-- statement:
--   The Loc Inh construction uses the tie a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/MaximalIdealEqSpanT.lean#L61-L63

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied6 l P AI)

theorem PositivityTheory.LocInh.tie_a (a : Ainf l) :
    T.eD (P.ιB (AI.ιA a)) = algebraMap (Per6.BdRp l) (Per6.BdR l) (Per6.aD l a) := by sorry
