-- Prove2me | Theorems.hex_e0.hex_95.Thm_GlobalTheory_ThK_FunFin_thetaIntegral_fin
-- name    : GlobalTheory.ThK.FunFin.thetaIntegral_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:35:02.643982+00:00
-- url     : https://prove2.me/theorems/e0953e58-977b-50cd-a361-535d2b22ecc2
-- title:
--   Fun Fin: theta Integral fin
-- statement:
--   The Fun Fin construction uses the theta Integral fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedTensorSchwartzFunction.lean#L19-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedTensorSchwartzFunction.lean#L19-L73

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzFunction
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FunFin

theorem GlobalTheory.ThK.FunFin.thetaIntegral_fin : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ (f : SInf F (Fin a × Fin (a + a'))) (φ : ∀ v : Pl F, (Fin a × Fin (a + a') → Fv F v) → ℂ)
      (h : UA σ G.W.J) (v : Pl F), (∀ w, φ w ∈ SB _) → (∀ᶠ w in cofinite, φ w = G.M.vac w) →
      (∀ p ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ q ∈ SB (Fin a × Fin (a + a') → Fv F v),
        G.M.I om (pure f (Function.update φ v (p + q))) h =
          G.M.I om (pure f (Function.update φ v p)) h + G.M.I om (pure f (Function.update φ v q)) h) ∧
      (∀ c : ℂ, ∀ p ∈ SB (Fin a × Fin (a + a') → Fv F v),
        G.M.I om (pure f (Function.update φ v (c • p))) h = c * G.M.I om (pure f (Function.update φ v p)) h) ∧
      ∀ g ∈ UAt σ G.V (evFin F v), ∀ p ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ p₁ ∈ SB (Fin a × Fin (a + a') → Fv F v),
        Acts (evFin F v) (om (g, 1)) p p₁ →
        G.M.I om (pure f (Function.update φ v p₁)) h = G.M.I om (pure f (Function.update φ v p)) h := by sorry
