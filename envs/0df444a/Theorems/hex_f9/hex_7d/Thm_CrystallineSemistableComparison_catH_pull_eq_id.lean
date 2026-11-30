-- Prove2me | Theorems.hex_f9.hex_7d.Thm_CrystallineSemistableComparison_catH_pull_eq_id
-- name    : CrystallineSemistableComparison.catH_pull_eq_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:06:52.450766+00:00
-- url     : https://prove2.me/theorems/f97d5ba4-b349-56c5-9e38-cc8e1bcdc33f
-- title:
--   Crystalline Semistable Comparison: cat H pull eq id
-- statement:
--   The Crystalline Semistable Comparison construction uses the cat H pull eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PullRId.lean#L13-L28

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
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
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.LogCris
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.catH_pull_eq_id {R : Type} [CommRing R] {C : Type*} [Category C] {F : C ⥤ ModuleCat.{0} R}
    (m : GlobalTheory.CatH.Mor F F (RingHom.id R)) (hG : m.G = 𝟭 C) (hτ : ∀ T x, HEq (m.τ T x) x) (n : ℕ) :
    m.pull n = LinearMap.id := by sorry
