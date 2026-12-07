-- Prove2me | Theorems.hex_e2.hex_13.Thm_GlobalTheory_ConeSoB_ev_shift_integral
-- name    : GlobalTheory.ConeSoB.ev_shift_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:58.847896+00:00
-- url     : https://prove2.me/theorems/e2135ea0-94ed-5770-a66b-b98da90aeb66
-- title:
--   Cone So B: ev shift integral
-- statement:
--   The Cone So B construction uses the ev shift integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvShiftIntegral.lean#L21-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvShiftIntegral.lean#L21-L117

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_c3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleSecondFormStatement
import Definitions.hex_ca.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleThirdFormStatement
import Definitions.hex_4a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFourthFormStatement
import Definitions.hex_06.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFifthFormStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctionalStatement
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_8f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvShiftIntegral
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
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB

theorem GlobalTheory.ConeSoB.ev_shift_integral : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a b : ℕ}
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (L : ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F B.v₁) → ℂ),
    (∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁), L φ ∈ SB (Fin b × Fin (a + b) → Fv F B.v₁)) →
    (∀ z : Matrix (Fin b) (Fin (a + b)) (AE F E), At (evFin F B.v₁) z → ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁),
      L (schr (GlobalTheory.LatVac.psiAt B.ψ B.v₁) (GlobalTheory.LatVac.locCo G.M'.co B.v₁ (incM F H.ι * z * (incM F H'.ι)ᵀ)) φ) =
        schr (GlobalTheory.LatVac.psiAt B.ψ B.v₁) (GlobalTheory.LatVac.locCo G₁.M'.co B.v₁ z) (L φ)) →
    (∀ u ∈ isoB H H', At (evFin F B.v₁) u → ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁),
      L (schr (GlobalTheory.LatVac.psiAt B.ψ B.v₁) (GlobalTheory.LatVac.locCo G.M'.co B.v₁ u) φ) = L φ) →
    ∀ ι ι₁, G.M'.IsLinBar B.ψ B.τ₁ 1 1 ι → G₁.M'.IsLinBar B.ψ B.τ₁ 1 1 ι₁ →
    ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁), ∀ l : (AE F E)ˣ,
      ∃ (P : Matrix (Fin (b + 2)) (Fin (b + 2)) (Fv F B.v₁)) (Q : Matrix (Fin (a + (b + 2))) (Fin (a + (b + 2))) (Fv F B.v₁))
        (A : Matrix (Fin b) (Fin b) (Fv F B.v₁)) (A' : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F B.v₁))
        (g : (Fin (a + (b + 2)) → Fv F B.v₁) → (Fin b → Fv F B.v₁) → ℂ) (x : Fv F B.v₁),
        ∀ Y : Matrix (Fin b) (Fin (a + b)) (Fv F B.v₁),
          ι₁ (L (locOp B.v₁ (G.M'.co.rho B.ψ (partFin B.v₁ (shiftB σ H H' l))) φ)) Y =
            ∫ r, ∫ c, g r c * ι φ (P * insS (A * Y * A') r c x * Q) ∂(haarVec B.v₁ b) ∂(haarVec B.v₁ (a + (b + 2))) := by sorry
