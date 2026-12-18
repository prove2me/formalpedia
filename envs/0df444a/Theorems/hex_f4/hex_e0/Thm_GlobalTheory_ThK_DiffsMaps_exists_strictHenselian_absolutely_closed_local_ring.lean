-- Prove2me | Theorems.hex_f4.hex_e0.Thm_GlobalTheory_ThK_DiffsMaps_exists_strictHenselian_absolutely_closed_local_ring
-- name    : GlobalTheory.ThK.DiffsMaps.exists_strictHenselian_absolutely_closed_local_ring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T05:39:37.113428+00:00
-- url     : https://prove2.me/theorems/f4e0961a-408a-5e02-baf9-b260d9922ae9
-- title:
--   Diffs Maps: exists strict Henselian absolutely closed local ring
-- statement:
--   The Diffs Maps construction uses the exists strict Henselian absolutely closed local ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferencesSpanIntertwiners.lean#L177-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferencesSpanIntertwiners.lean#L177-L242

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_5c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlaceStatement
import Definitions.hex_12.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStableStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorizationStatement
import Definitions.hex_3c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatibleStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwiners
import Theorems.hex_f3.hex_52.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_dif
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_1f.hex_78.Thm_GlobalTheory_ArchDecay_HeisArch_exists_strictHenselian_absolutely_closed_local_ring
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_18.hex_13.Thm_PI_UnitaryCorollaryDerivatives_CRH_dif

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DiffsMaps
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
variable (hK : KP) (hM : IsMatched B G X om om' R Rf) (c : ℂ)
include hK hM

theorem GlobalTheory.ThK.DiffsMaps.exists_strictHenselian_absolutely_closed_local_ring {f₀ : SInf F (Fin a' × Fin (a + a'))} (hf₀ : f₀ ∈ G.M'.Pol B.ψ B.emb)
    {φ₀ : ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ} (hφ₀ : GlobalTheory.BigNZ.Fam G.M' φ₀) :
    ∃ T : Rf.Pi B.v₁ →ₗ[ℂ] (UA σ G.W.J → ℂ),
      (∀ ξ, T ξ ∈ Diffs B G X om om' R Rf c) ∧
      (∀ y ∈ UAt σ G.W (evFin F B.v₁), ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁),
        ∀ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁),
        Acts (evFin F B.v₁) (om' (1, y)) φ φ₁ → ∀ h, T (Rf.p' B.v₁ φ₁) h = T (Rf.p' B.v₁ φ) (h * y)) ∧
      ∀ ξ, ∃ ζ Ψ, ζ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁) ∧ Rf.p' B.v₁ ζ = ξ ∧
        PolMatch B G X R Rf Ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ (Function.update φ₀ B.v₁ ζ)) ∧
        GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ (Function.update φ₀ B.v₁ ζ) ∈ G.M'.So B.ψ B.τ₁ ∧
        T ξ = dif G om om' c Ψ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ (Function.update φ₀ B.v₁ ζ)) := by sorry
