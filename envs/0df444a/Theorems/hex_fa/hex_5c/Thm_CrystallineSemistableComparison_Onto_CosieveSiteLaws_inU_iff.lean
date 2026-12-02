-- Prove2me | Theorems.hex_fa.hex_5c.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_iff
-- name    : CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:15.584997+00:00
-- url     : https://prove2.me/theorems/fa5c2c42-4949-5d0b-aa80-eccc49ed3fe6
-- title:
--   Cosieve Site Laws: in U iff
-- statement:
--   The Cosieve Site Laws construction uses the in U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean#L27-L28

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}

theorem CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_iff (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens) (T : Thick (smFun Z q)) :
    inU q V T ↔ ⊤ ≤ ptZ q T ⁻¹ᵁ V := by sorry
