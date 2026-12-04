-- Prove2me | Theorems.hex_de.hex_1d.Thm_CrystallineSemistableComparison_Onto_bij_resU_of_sq
-- name    : CrystallineSemistableComparison.Onto.bij_resU_of_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:31.500895+00:00
-- url     : https://prove2.me/theorems/de1dc056-a628-515e-b7cd-22da2d6a5773
-- title:
--   Onto: bij res U of sq
-- statement:
--   The Onto construction uses the bij res U of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L54-L61

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}

theorem CrystallineSemistableComparison.Onto.bij_resU_of_sq (q : Z ⟶ Spec (CommRingCat.of K)) {Q Q' : ObjectProperty (Thick (smFun Z q))} (h : Q' ≤ Q)
    (a n : ℕ) (hb : Function.Bijective (((incl h).sq (incl_fil h (a : ℤ)) (incl_fil h ((a : ℤ) + 1))).pull n)) :
    Function.Bijective ((resU (G q a) h).pull n) := by sorry
