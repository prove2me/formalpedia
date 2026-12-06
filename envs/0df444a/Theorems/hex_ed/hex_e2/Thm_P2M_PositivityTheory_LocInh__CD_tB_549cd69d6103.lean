-- Prove2me | Theorems.hex_ed.hex_e2.Thm_P2M_PositivityTheory_LocInh__CD_tB_549cd69d6103
-- name    : P2M_PositivityTheory_LocInh__CD_tB_549cd69d6103
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:50:29.417563+00:00
-- url     : https://prove2.me/theorems/ede2e153-e821-5325-85ba-75901c81deb0
-- title:
--   P2 M Positivity Theory Loc Inh  CD t B 549cd69d6103: P2 M Positivity Theory Loc Inh  CD t B 549cd69d6103
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD t B 549cd69d6103 construction uses the P2 M Positivity Theory Loc Inh  CD t B 549cd69d6103 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FrobAinfMapFrobenius.lean#L90-L91

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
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
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__CD_tB_549cd69d6103 : ιCD l (tB l) = algebraMap (Per6.BdRp l) (Per6.BdR l) (tBdR l) := by sorry

alias «PositivityTheory».«LocInh».«ιCD_tB» := P2M_PositivityTheory_LocInh__CD_tB_549cd69d6103
