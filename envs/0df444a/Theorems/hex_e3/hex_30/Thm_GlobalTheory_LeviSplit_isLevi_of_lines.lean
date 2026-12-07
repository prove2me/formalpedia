-- Prove2me | Theorems.hex_e3.hex_30.Thm_GlobalTheory_LeviSplit_isLevi_of_lines
-- name    : GlobalTheory.LeviSplit.isLevi_of_lines
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:35:16.735817+00:00
-- url     : https://prove2.me/theorems/e3304d48-444a-519b-92f0-8207f18984a6
-- title:
--   Levi Split: is Levi of lines
-- statement:
--   The Levi Split construction uses the is Levi of lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L203-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneModularCharacter.lean#L203-L251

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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.LeviSplit.isLevi_of_lines {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {L : Matrix (Fin n₁) (Fin n) E}
    (hxy : form σ W.J H.x H.y = 1) (hgram : H.ιᵀ * W.J * H.ι.map σ = W₁.J) (hdet : W₁.J.det ≠ 0)
    (hσ : ∀ z, σ (σ z) = z)
    (hx : (W.J *ᵥ (σ ∘ H.x)) ᵥ* H.ι = 0) (hy : (W.J *ᵥ (σ ∘ H.y)) ᵥ* H.ι = 0)
    (hD : H.ι * L + vecMulVec H.x (W.J *ᵥ (σ ∘ H.y)) - vecMulVec H.y (W.J *ᵥ (σ ∘ H.x)) = 1)
    (g : UA σ W.J) {t s : (AE F E)ˣ} (gx : mat g *ᵥ incV F H.x = t.1 • incV F H.x)
    (gy : mat g *ᵥ incV F H.y = s.1 • incV F H.y) : ∃ h₁ : UA σ W₁.J, IsLevi H t h₁ g := by sorry
