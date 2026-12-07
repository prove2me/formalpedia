-- Prove2me | Theorems.hex_f2.hex_71.Thm_P2M_PositivityTheory_LocInh__CD__B_71a353321193
-- name    : P2M_PositivityTheory_LocInh__CD__B_71a353321193
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:01.516484+00:00
-- url     : https://prove2.me/theorems/f2716a9c-8193-58c8-8e62-4d98185c0bbb
-- title:
--   P2 M Positivity Theory Loc Inh  CD  B 71a353321193: P2 M Positivity Theory Loc Inh  CD  B 71a353321193
-- statement:
--   The P2 M Positivity Theory Loc Inh  CD  B 71a353321193 construction uses the P2 M Positivity Theory Loc Inh  CD  B 71a353321193 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L98-L99

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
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
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__CD__B_71a353321193 (g : GQ l) (b : Per6.Bcris l) : ιCD l (Per6.σB g b) = Per6.σD g (ιCD l b) := by sorry

alias «PositivityTheory».«LocInh».«ιCD_σB» := P2M_PositivityTheory_LocInh__CD__B_71a353321193
