-- Prove2me | Theorems.hex_ff.hex_7b.Thm_P2M_PositivityTheory_LocInh__D_oD_935aa6449f07
-- name    : P2M_PositivityTheory_LocInh__D_oD_935aa6449f07
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:15.799999+00:00
-- url     : https://prove2.me/theorems/ff7bc15f-2f49-515e-8f65-9fadbbc4d57a
-- title:
--   P2 M Positivity Theory Loc Inh  D o D 935aa6449f07: P2 M Positivity Theory Loc Inh  D o D 935aa6449f07
-- statement:
--   The P2 M Positivity Theory Loc Inh  D o D 935aa6449f07 construction uses the P2 M Positivity Theory Loc Inh  D o D 935aa6449f07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L101-L103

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

theorem P2M_PositivityTheory_LocInh__D_oD_935aa6449f07 (g : GQ l) (x : Om l) : Per6.σD g (oD l x) = oD l (g x) := by sorry

alias «PositivityTheory».«LocInh».«σD_oD» := P2M_PositivityTheory_LocInh__D_oD_935aa6449f07
