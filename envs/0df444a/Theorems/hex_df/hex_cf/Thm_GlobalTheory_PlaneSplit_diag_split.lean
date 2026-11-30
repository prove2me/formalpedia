-- Prove2me | Theorems.hex_df.hex_cf.Thm_GlobalTheory_PlaneSplit_diag_split
-- name    : GlobalTheory.PlaneSplit.diag_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:16:25.384927+00:00
-- url     : https://prove2.me/theorems/dfcfeb3d-cf4f-550f-bce3-2b74b87622ec
-- title:
--   Plane Split: diag split
-- statement:
--   The Plane Split construction uses the diag split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L204-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteUnimodularPlaneSplitAlongVector.lean#L204-L283

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_71.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.PlaneSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.PlaneSplit.diag_split (β₁ β₂ : E) (h1 : star β₁ = β₁) (h2 : star β₂ = β₂) (h10 : β₁ ≠ 0) (h20 : β₂ ≠ 0)
    (L : Submodule (𝓞 E) (E × E)) (hfg : L.FG) (hp : ∃ x ∈ L, x.1 ≠ 0) (hq : ∃ x ∈ L, x.2 ≠ 0)
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, IsIntegral ℤ (star y.1 * β₁ * x.1 + star y.2 * β₂ * x.2)) :
    ∃ (A B : Submodule (𝓞 E) E) (𝔫 : Ideal (𝓞 E)), Submodule.IsLattice E A ∧ Submodule.IsLattice E B ∧
      (∀ t, t ∈ A ↔ (t, 0) ∈ L) ∧ (∀ t, t ∈ B ↔ (0, t) ∈ L) ∧
      Submodule.span (𝓞 E) {t | ∃ x ∈ A, ∃ y ∈ A, t = star x * β₁ * y} =
        Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫 ∧
      Submodule.span (𝓞 E) {t | ∃ x ∈ B, ∃ y ∈ B, t = star x * β₂ * y} =
        Submodule.map (Algebra.linearMap (𝓞 E) E) 𝔫 ∧
      𝔫 = Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} := by sorry
