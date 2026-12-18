-- Prove2me | Theorems.hex_f1.hex_06.Thm_GlobalTheory_TwoModels_exists_two_models
-- name    : GlobalTheory.TwoModels.exists_two_models
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:13:55.229554+00:00
-- url     : https://prove2.me/theorems/f106ddd7-08ce-511d-90c8-27a00252413b
-- title:
--   Two Models: exists two models
-- statement:
--   The Two Models construction uses the exists two models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterRestrictionCompatiblePair.lean#L22-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterRestrictionCompatiblePair.lean#L22-L92

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinatesStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsGoodModel
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartz
import Definitions.hex_3a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenSchwartzSurjective
import Definitions.hex_36.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveGoodModel
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterRestrictionCompatiblePair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.TwoModels
open scoped Classical

theorem GlobalTheory.TwoModels.exists_two_models : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n d r s r₁ s₁ : ℕ) (X : Spc F E n) (W : Spc F E d), X.IsHerm σ B r s → W.IsSkew σ B r₁ s₁ →
    ∀ (χX χW : Chr F E), IsHecke F E χX → IsHecke F E χW →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χX n →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χW d →
    ∀ cb co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d),
    (∀ x : Matrix (Fin n) (Fin d) E, ∃ y z : Fin n × Fin d → F,
      cb.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
    (∀ x : Matrix (Fin n) (Fin d) E, ∃ y z : Fin n × Fin d → F,
      co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
    ∃ (Mb M₁ : Model σ X W) (omb om₁ : Rep σ X W) (e : Fn F n d →ₗ[ℂ] Fn F n d) (c₀ : ℂ),
      Mb.co = cb ∧ M₁.co = co ∧ IsPair B Mb χX χW omb r s r₁ s₁ ∧ IsPair B M₁ χX χW om₁ r s r₁ s₁ ∧
      Set.BijOn e (schA F (Fin n × Fin d) : Set _) (schA F (Fin n × Fin d) : Set _) ∧
      (∀ l ∈ (adeleClass F).adm (Fin n × Fin d), l ∘ₗ e ∈ (adeleClass F).adm (Fin n × Fin d)) ∧
      ∀ Φ ∈ schA F (Fin n × Fin d), thetaSum F (e Φ) = c₀ * thetaSum F Φ ∧ (∀ x, e (omb x Φ) = om₁ x (e Φ)) ∧
        ∀ u, e (cb.rho B.ψ u Φ) = co.rho B.ψ u (e Φ) := by sorry
