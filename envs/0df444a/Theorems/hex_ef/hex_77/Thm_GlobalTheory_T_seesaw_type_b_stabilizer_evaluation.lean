-- Prove2me | Theorems.hex_ef.hex_77.Thm_GlobalTheory_T_seesaw_type_b_stabilizer_evaluation
-- name    : GlobalTheory.T.seesaw_type_b_stabilizer_evaluation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:36:53.581979+00:00
-- url     : https://prove2.me/theorems/ef77cec8-4430-50d8-aec3-2b74fc72a15c
-- title:
--   T: seesaw type b stabilizer evaluation
-- statement:
--   The T construction uses the seesaw type b stabilizer evaluation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBStabilizerEvaluationStatement.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBStabilizerEvaluationStatement.lean#L13-L32

import Mathlib
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluation
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_ae.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluationStatement
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical nonZeroDivisors
open GlobalTheory.Doubling (absE)
open GlobalTheory.LocIdeal (locId)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seesaw_type_b_stabilizer_evaluation : GlobalTheory.FunPr.Hypotheses₂ → ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a b : ℕ}
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b)), IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
    ei ≠ 0 → (∀ v, ev v (G.M'.vac v) = G₁.M'.vac v ∧ (SB _).map (ev v) = SB _) →
    (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → e' (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (f : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) (φ : ∀ v : Pl F, (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ),
    (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) →
    ∀ y : Fin b × Fin (a + b) → AF F, ∃ (g : (AE F E)ˣ → ℝ) (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 ∧ Measurable g ∧
      (∀ l, ∀ m ∈ idelesAt E (fun x : AF F => x.2), g (l * m) = g l) ∧
      (∀ μi : Measure (idelesAt E (evI F)), μi.IsHaarMeasure →
        Integrable (fun m : idelesAt E (evI F) => g m.1 * (absE F E m.1 : ℝ) ^ ((a - (b + 2)) / 2 + 1)) μi) ∧
      ∀ (k : K) (l : (AE F E)ˣ), ‖coneInt B G.M' om' e' (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) (pure f φ) k.1 l y‖ ≤
        g l * (if ∀ v : Pl F, compFin F E v (l : AE F E) ∈ locId v 𝔞 then (1 : ℝ) else 0) *
          (absE F E l : ℝ) ^ ((a - (b + 2)) / 2 + 1) := by sorry
