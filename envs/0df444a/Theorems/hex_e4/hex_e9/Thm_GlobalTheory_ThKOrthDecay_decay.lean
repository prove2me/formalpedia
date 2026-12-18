-- Prove2me | Theorems.hex_e4.hex_e9.Thm_GlobalTheory_ThKOrthDecay_decay
-- name    : GlobalTheory.ThKOrthDecay.decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:58:16.420353+00:00
-- url     : https://prove2.me/theorems/e4e96381-16f4-5c59-b389-aa8c66b38afc
-- title:
--   Th KOrth Decay: decay
-- statement:
--   The Th KOrth Decay construction uses the decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneThetaLiftVanishing.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneThetaLiftVanishing.lean#L15-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_18.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetSmoothModerateGrowthStatement
import Definitions.hex_8c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitianStatement
import Definitions.hex_48.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentityStatement
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishingStatement
import Definitions.hex_a7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaLiftVanishing
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay
import Theorems.hex_18.hex_34.Thm_Formalism_NuclearRankWeightBounds_Top_decay
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_35.hex_53.Thm_GlobalTheory_SliceOpDecay_decay
import Theorems.hex_ed.hex_c1.Thm_GlobalTheory_TransDecay_decay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKOrthDecay

theorem GlobalTheory.ThKOrthDecay.decay : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → G.q = 0 → 1 ≤ G.p →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ c : ℂ,
      (∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' → ∀ fa fb fa' fb', Split2 W₁ H' X (G.M.I om Φ) fa fb →
        Split2 W₁ H' X (G.M'.I om' Φ') fa' fb' → fa = c • fa' ∧ fb = c • fb') →
      ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' →
      IsCT H' (fun h => G.M.I om Φ h - c * G.M'.I om' Φ' h) 0 →
      ∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖G.M.I om Φ h - c * G.M'.I om' Φ' h‖ * (qht h : ℝ) ^ N ≤ C := by sorry
