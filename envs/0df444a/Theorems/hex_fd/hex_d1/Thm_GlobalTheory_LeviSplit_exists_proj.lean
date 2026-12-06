-- Prove2me | Theorems.hex_fd.hex_d1.Thm_GlobalTheory_LeviSplit_exists_proj
-- name    : GlobalTheory.LeviSplit.exists_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:00.673071+00:00
-- url     : https://prove2.me/theorems/fdd1bd8c-3b5b-59f4-b8a0-66fc163f15af
-- title:
--   Levi Split: exists proj
-- statement:
--   The Levi Split construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L136-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L136-L191

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_5e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFirst
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_3f.hex_3f.Thm_GlobalTheory_ThK_GLTwo_IsHypPlane_skew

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
noncomputable section
open GlobalTheory GlobalTheory.LeviSplit
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.LeviElem GlobalTheory.LeviHom GlobalTheory.LeviPlaneHom

theorem GlobalTheory.LeviSplit.exists_proj (hσ : ∀ z, σ (σ z) = z) {b : ℕ} (W : Spc F E (b + 2)) (W₁ : Spc F E b)
    (H : Plane E (b + 2) b) (skew : ∀ i j, σ (W.J j i) = -W.J i j)
    (hxx : form σ W.J H.x H.x = 0) (hyy : form σ W.J H.y H.y = 0) (hxy : form σ W.J H.x H.y = 1)
    (horth : ∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) (hgram : H.ιᵀ * W.J * H.ι.map σ = W₁.J)
    (hdet : W₁.J.det ≠ 0) : ∃ L : Matrix (Fin b) (Fin (b + 2)) E, L * H.ι = 1 ∧ L *ᵥ H.x = 0 ∧ L *ᵥ H.y = 0 ∧
      (W.J *ᵥ (σ ∘ H.x)) ᵥ* H.ι = 0 ∧ (W.J *ᵥ (σ ∘ H.y)) ᵥ* H.ι = 0 ∧
      H.ι * L + vecMulVec H.x (W.J *ᵥ (σ ∘ H.y)) - vecMulVec H.y (W.J *ᵥ (σ ∘ H.x)) = 1 := by sorry
