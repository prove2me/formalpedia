-- Prove2me | Theorems.hex_fe.hex_17.Thm_PositivityTheory_ThKG_Tow_Levi_exists_loc
-- name    : PositivityTheory.ThKG.Tow.Levi.exists_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:36.854645+00:00
-- url     : https://prove2.me/theorems/fe1781da-3623-5a58-b7f3-2ed1b1e414fc
-- title:
--   Levi: exists loc
-- statement:
--   The Levi construction uses the exists loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/LeviEx.lean#L20-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/LeviEx.lean#L20-L67

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}

theorem PositivityTheory.ThKG.Tow.Levi.exists_loc (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (hH : H.IsAdapted σ B W W₁ i₀ i₁) (w : InfinitePlace F)
    {g g' : Matrix (Fin d) (Fin d) ℂ} (h1 : g * g' = 1)
    (h2 : gᵀ * W.J.map (B.emb w).1 * g.map star = W.J.map (B.emb w).1) :
    ∃ (p p' : Matrix (Fin d) (Fin d) ℂ) (t : ℂ), t ≠ 0 ∧ p * p' = 1 ∧
      pᵀ * W.J.map (B.emb w).1 * p.map star = W.J.map (B.emb w).1 ∧
      (p *ᵥ fun i => (B.emb w).1 (H.x i)) = t • (fun i => (B.emb w).1 (H.x i)) ∧ Commute (p' * g) (W.θ w) := by sorry
