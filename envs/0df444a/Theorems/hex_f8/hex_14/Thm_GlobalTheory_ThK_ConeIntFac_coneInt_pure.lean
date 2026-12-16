-- Prove2me | Theorems.hex_f8.hex_14.Thm_GlobalTheory_ThK_ConeIntFac_coneInt_pure
-- name    : GlobalTheory.ThK.ConeIntFac.coneInt_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:48:07.726234+00:00
-- url     : https://prove2.me/theorems/f814e69c-1089-533b-bd5c-69910ac99f64
-- title:
--   Cone Int Fac: cone Int pure
-- statement:
--   The Cone Int Fac construction uses the cone Int pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerPairModelGoodDescent.lean#L111-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerPairModelGoodDescent.lean#L111-L184

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegral
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_09.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerComponentAtPlaceMem
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerPairModelGoodDescent
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeIntFac
open GlobalTheory.TruncFix (truncU)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeIntFac.coneInt_pure : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (_hKP : KP) (B : Base F E) {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
    (M : Model σ X W) (M₁ : Model σ X₁ W₁) {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ},
    IsPair B M χX χW om r s r' s' → M₁.IsGood B.ψ →
    ∀ {K : Subgroup (UA σ X.J)}, IsStab B K →
    ∀ (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (ei : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁))
      (ev : ∀ v : Pl F, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ),
    (∀ v, ev v (M.vac v) = M₁.vac v ∧ (SB (Fin n × Fin d → Fv F v)).map (ev v) = SB (Fin n₁ × Fin d₁ → Fv F v)) →
    (∀ (f : SInf F (Fin n × Fin d)) (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ),
      (∀ v, φ v ∈ SB (Fin n × Fin d → Fv F v)) → (∀ᶠ v in cofinite, φ v = M.vac v) →
      e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (c : AE F E →ₐ[AF F] AE F E) (Z : Matrix (Fin n) (Fin d) (AE F E)) (u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)),
    (∀ l, u l = c l.1 • Z) →
    ∀ (ν : Chr F E), Continuous ν → ∀ (z : ℕ) (T : Finset (Pl F)) (f : SInf F (Fin n × Fin d))
      (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ),
    (∀ v, φ v ∈ SB (Fin n × Fin d → Fv F v)) → (∀ v ∉ T, φ v = M.vac v) →
    (∀ v ∉ T, ∀ k ∈ KAt K (evFin F v), Acts (evFin F v) (om (k, 1)) (M.vac v) (M.vac v)) →
    ∀ k ∈ K, ∀ (l : (AE F E)ˣ) (y : Fin n₁ × Fin d₁ → AF F),
      coneInt B M om e u ν z (pure f φ) k l y =
        coneInfInt B M om ei u ν z f (compArch σ X.J k) (unitArch F E l) (fun i => evI F (y i)) *
        (∏ v ∈ T, coneFinInt B M om v (ev v) u ν z (φ v) (compAt σ X.J v k) (unitAt E v l) (fun i => evFin F v (y i))) *
        ∏ᶠ (v : Pl F) (_ : v ∉ T), coneFinInt B M om v (ev v) u ν z (M.vac v) 1 (unitAt E v l) (fun i => evFin F v (y i)) := by sorry
