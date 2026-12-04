-- Prove2me | Theorems.hex_e3.hex_28.Thm_PositivityTheory_ThKG_Loc_KInv_htEx
-- name    : PositivityTheory.ThKG.Loc.KInv.htEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:00:27.038481+00:00
-- url     : https://prove2.me/theorems/e328b8c8-9f8e-5c58-8140-da21b7216a06
-- title:
--   KInv: ht Ex
-- statement:
--   The KInv construction uses the ht Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/KAtCompact.lean#L150-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/KAtCompact.lean#L150-L229

import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.KInv
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf PositivityTheory.ThKG.Loc.Cone
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}

theorem PositivityTheory.ThKG.Loc.KInv.htEx (hB : B.IsGood σ) (hY : Y.IsHerm σ B r s) (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) {K : Subgroup (UA σ Y.J)}
    (hI : Iwa H K) {N : Type} [TopologicalSpace N] {nn : N → UA σ Y.J} {ι : UA σ Y₁.J →* UA σ Y.J} {mm : (AE F E)ˣ →* UA σ Y.J}
    (hemb : IsClosedEmbedding fun z : N × UA σ Y₁.J × (AE F E)ˣ => nn z.1 * ι z.2.1 * mm z.2.2)
    (hu : ∀ u, u ∈ unip σ Y H ↔ ∃ p, u = nn p) (hL : ∀ t g, IsLevi H t g (ι g * mm t)) :
    (∀ x, ∃ p u t, ∃ k ∈ K, x = nn p * ι u * mm t * k) ∧
    (∀ q g₁ t, mat (nn q * ι g₁ * mm t) *ᵥ incV F H.x = t.1 • incV F H.x) ∧
    ∃ ht : UA σ Y.J → ℝ≥0, Continuous ht ∧ (∀ x, ht x ≠ 0) ∧ (∀ x, ∀ k ∈ K, ht (x * k) = ht x) ∧
      ∀ (p : UA σ Y.J) (t : (AE F E)ˣ), mat p *ᵥ incV F H.x = t.1 • incV F H.x → ∀ x, ht (p * x) = absE F E t ^ (n₁ + 1) * ht x := by sorry
