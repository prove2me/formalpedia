-- Prove2me | Theorems.hex_e7.hex_18.Thm_GlobalTheory_LineCuspAll_constTerm_zero_all_lines
-- name    : GlobalTheory.LineCuspAll.constTerm_zero_all_lines
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:59:06.127278+00:00
-- url     : https://prove2.me/theorems/e7187fda-9246-5c19-ab8c-03863e436339
-- title:
--   Line Cusp All: const Term zero all lines
-- statement:
--   The Line Cusp All construction uses the const Term zero all lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstTermZeroAllLines.lean#L255-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstTermZeroAllLines.lean#L255-L291

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_d6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstTermZeroAllLines
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.ThKLiftCusp GlobalTheory.ThKOrthVInt
noncomputable section
open GlobalTheory GlobalTheory.LineCuspAll
open GlobalTheory.ThKLineCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LineCuspAll.constTerm_zero_all_lines : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
  IsCMExt F E σ → ∀ (m m₁ : ℕ) (W : Spc F E m) (W₁ : Spc F E m₁) (P : Plane E m m₁), IsIsoPlane σ B P W W₁ →
  (∀ k l, σ (W.J l k) = -W.J k l) → ∀ f : UA σ W.J → ℂ, (∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h) → IsCT (W := W) P f 0 →
  ∀ x : Fin m → E, x ≠ 0 → form σ W.J x x = 0 →
    ∀ (ν : Measure (unipSp σ W (Matrix.of fun k (_ : Fin 1) => x k))) (𝓖 : Set (unipSp σ W (Matrix.of fun k (_ : Fin 1) => x k))),
      ν.IsHaarMeasure → IsFundamentalDomain ((ratU σ W.J).subgroupOf (unipSp σ W (Matrix.of fun k (_ : Fin 1) => x k))) 𝓖 ν →
      ν 𝓖 = 1 → ∀ h, ∫ u in 𝓖, f (u.1 * h) ∂ν = 0 := by sorry
