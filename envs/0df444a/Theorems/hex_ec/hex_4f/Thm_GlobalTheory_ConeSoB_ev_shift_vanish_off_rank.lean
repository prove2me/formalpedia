-- Prove2me | Theorems.hex_ec.hex_4f.Thm_GlobalTheory_ConeSoB_ev_shift_vanish_off_rank
-- name    : GlobalTheory.ConeSoB.ev_shift_vanish_off_rank
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:35:19.763973+00:00
-- url     : https://prove2.me/theorems/ec4fa125-48c1-5e4e-9fad-a4910f6f5655
-- title:
--   Cone So B: ev shift vanish off rank
-- statement:
--   The Cone So B construction uses the ev shift vanish off rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationIntertwinesTheta.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationIntertwinesTheta.lean#L15-L51

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearBarModelTripleStatement
import Definitions.hex_59.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRelationContinuousStatement
import Definitions.hex_b7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibilityAltBis
import Definitions.hex_ac.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankInsertLeAddTwoStatement
import Definitions.hex_cf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationIntertwinesTheta
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.ConeSoB

theorem GlobalTheory.ConeSoB.ev_shift_vanish_off_rank : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a b : ℕ}
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b)), IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
    ei ≠ 0 → (∀ v, ev v (G.M'.vac v) = G₁.M'.vac v ∧ (SB _).map (ev v) = SB _) →
    (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → e' (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∃ ι₁ : ((Fin b × Fin (a + b) → Fv F B.v₁) → ℂ) →ₗ[ℂ] (Matrix (Fin b) (Fin (a + b)) (Fv F B.v₁) → ℂ),
      G₁.M'.IsLinBar B.ψ B.τ₁ 1 1 ι₁ ∧ ∀ φ ∈ G.M'.SoLoc B.ψ B.τ₁, ∀ l : (AE F E)ˣ, ∀ Y : Matrix (Fin b) (Fin (a + b)) (Fv F B.v₁),
        Y.rank ≠ b → ι₁ (ev B.v₁ (locOp B.v₁ (G.M'.co.rho B.ψ (partFin B.v₁ (shiftB σ H H' l))) φ)) Y = 0 := by sorry
