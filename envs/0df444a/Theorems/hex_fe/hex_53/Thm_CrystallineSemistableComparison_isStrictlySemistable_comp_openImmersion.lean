-- Prove2me | Theorems.hex_fe.hex_53.Thm_CrystallineSemistableComparison_isStrictlySemistable_comp_openImmersion
-- name    : CrystallineSemistableComparison.isStrictlySemistable_comp_openImmersion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:53:09.925136+00:00
-- url     : https://prove2.me/theorems/fe53d649-3c79-5b71-bc60-ff70e83db398
-- title:
--   Crystalline Semistable Comparison: is Strictly Semistable comp open Immersion
-- statement:
--   The Crystalline Semistable Comparison construction uses the is Strictly Semistable comp open Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsStrictlySemistableCompOpenImmersion.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/IsStrictlySemistableCompOpenImmersion.lean#L11-L32

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_98.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsStrictlySemistableCompOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
set_option maxHeartbeats 800000

theorem CrystallineSemistableComparison.isStrictlySemistable_comp_openImmersion {O : Type} [CommRing O] (ϖ : O) {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of O)) (h : GlobalTheory.Et.IsStrictlySemistable ϖ p) (f : Y ⟶ X) [IsOpenImmersion f] :
    GlobalTheory.Et.IsStrictlySemistable ϖ (f ≫ p) := by sorry
