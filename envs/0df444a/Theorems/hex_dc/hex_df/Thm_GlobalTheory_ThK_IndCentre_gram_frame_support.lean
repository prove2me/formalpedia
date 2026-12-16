-- Prove2me | Theorems.hex_dc.hex_df.Thm_GlobalTheory_ThK_IndCentre_gram_frame_support
-- name    : GlobalTheory.ThK.IndCentre.gram_frame_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:45:29.813544+00:00
-- url     : https://prove2.me/theorems/dcdffe9c-1abb-5ce3-bc4e-619b47bf2f8e
-- title:
--   Ind Centre: gram frame support
-- statement:
--   The Ind Centre construction uses the gram frame support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviActionFormula.lean#L210-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviActionFormula.lean#L210-L248

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Definitions.hex_9d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegral
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentityStatement
import Definitions.hex_9e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviActionFormula
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f8.hex_79.Thm_GlobalTheory_LeviHC_MidBlock_blk_castAdd_lt
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map
import Theorems.hex_de.hex_13.Thm_GlobalTheory_LeviHC_MidBlock_qdet_one
import Theorems.hex_b1.hex_1d.Thm_GlobalTheory_LeviHC_MidBlock_upperSpan_maps
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_StabLine_mem_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IndCentre
open GlobalTheory.SmoothForms (gelfA)
open Formalism.REAL (GlRel qdet)
open GlobalTheory.LeviHC.MidBlock (stab mem_stab qdet_map qdet_one upperSpan_maps blk_castAdd_lt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n₁ : ℕ}
  {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁}

theorem GlobalTheory.ThK.IndCentre.gram_frame_support (h : IsCMExt F E σ) (hsk : ∀ i j, σ (W.J j i) = -W.J i j) (hxx : form σ W.J H.x H.x = 0)
    (hyy : form σ W.J H.y H.y = 0) (horth : ∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0)
    (c : E) (τ : E →+* ℂ) (a b : Fin (1 + n₁ + 1)) (hab : blk n₁ a + blk n₁ b ≠ 2) :
    (((frame H).map τ)ᴴ * (c • W.J.map σ).map τ * (frame H).map τ) a b = 0 := by sorry
