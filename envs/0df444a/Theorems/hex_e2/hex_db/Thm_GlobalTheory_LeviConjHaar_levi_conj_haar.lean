-- Prove2me | Theorems.hex_e2.hex_db.Thm_GlobalTheory_LeviConjHaar_levi_conj_haar
-- name    : GlobalTheory.LeviConjHaar.levi_conj_haar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:28.764354+00:00
-- url     : https://prove2.me/theorems/e2dbf2de-8d34-5ca2-a325-c5b729efed0d
-- title:
--   Levi Conj Haar: levi conj haar
-- statement:
--   The Levi Conj Haar construction uses the levi conj haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarLeviConjMeasure.lean#L21-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarLeviConjMeasure.lean#L21-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_75.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergUnipotentCoordinatesStatement
import Definitions.hex_ab.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyCompactGroupFubiniSchwartzStatement
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingMultiplicativeStatement
import Definitions.hex_1e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingNormAdditiveStatement
import Definitions.hex_6b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScalingStatement
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviConjMeasure
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviConjHaar

theorem GlobalTheory.LeviConjHaar.levi_conj_haar : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → Y.IsHerm σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → ∀ (t : (AE F E)ˣ) (m : UA σ Y.J), IsLevi (W₁ := Y₁) H (Units.map (cA σ : AE F E →* AE F E) t) 1 m → ∀ μN : Measure (unip σ Y H), μN.IsHaarMeasure → ∀ S : Set (unip σ Y H), ENNReal.ofReal ((absE F E t : ℝ) ^ ((n : ℝ) - 1)) * μN (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' S))) = μN S := by sorry
