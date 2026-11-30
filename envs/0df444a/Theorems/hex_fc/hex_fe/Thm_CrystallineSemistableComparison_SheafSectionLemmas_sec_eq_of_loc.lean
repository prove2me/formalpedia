-- Prove2me | Theorems.hex_fc.hex_fe.Thm_CrystallineSemistableComparison_SheafSectionLemmas_sec_eq_of_loc
-- name    : CrystallineSemistableComparison.SheafSectionLemmas.sec_eq_of_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:08:26.609138+00:00
-- url     : https://prove2.me/theorems/fcfe28a5-7943-5d19-b7fb-069d774f2d93
-- title:
--   Sheaf Section Lemmas: sec eq of loc
-- statement:
--   The Sheaf Section Lemmas construction uses the sec eq of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/SheafSectionLemmas.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/SheafSectionLemmas.lean#L36-L39

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_ef.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSectionLemmas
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.SheafSectionLemmas
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.SheafSectionLemmas.sec_eq_of_loc {F : Shv R} {U : Scheme.{0}} (x y : Sec F U)
    (h : Loc U fun V g => Sec.res g x = Sec.res g y) : x = y := by sorry
