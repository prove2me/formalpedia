-- Prove2me | Theorems.hex_f9.hex_12.Thm_GlobalTheory_TripleAssembly_Irred_theta_triple_irreducible_at_real_place
-- name    : GlobalTheory.TripleAssembly.Irred.theta_triple_irreducible_at_real_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:30:54.320317+00:00
-- url     : https://prove2.me/theorems/f91259dc-3640-5c25-bc53-342748e4a69a
-- title:
--   Irred: theta triple irreducible at real place
-- statement:
--   The Irred construction uses the theta triple irreducible at real place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaTripleIrreducibleAtRealPlace.lean#L22-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaTripleIrreducibleAtRealPlace.lean#L22-L84

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilGlobalFactor
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_3e.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaImageEqSpanDarboux
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaTripleMapsEquivariantOnFiniteVectors
import Definitions.hex_6e.hex_96.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaTripleMapsLieEquivariant
import Definitions.hex_e9.hex_94.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaSumDifferentiableAlongLine
import Definitions.hex_0c.hex_e3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KFiniteSubspaceKStableIffLieStable
import Definitions.hex_ad.hex_63.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ILiescalar
import Definitions.hex_40.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilGlobalFactorStatement
import Definitions.hex_ab.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaTripleIrreducibleAtRealPlace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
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
noncomputable section
open GlobalTheory GlobalTheory.TripleAssembly GlobalTheory.TripleAssembly.Irred
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.TripleAssembly.Irred.theta_triple_irreducible_at_real_place (hP : _root_.GlobalTheory.FunPr.ThetaLocalInputs) {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E}
    {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} (h : IsTriple B G X om om') :
    Module.rank ℂ (G.M.Pol B.ψ B.emb) ≤ Cardinal.aleph0 ∧
    (∀ γ ∈ Lines σ G.W, ∃ δ : Module.End ℂ (SInf F (Fin a × Fin (a + a'))), ∀ f ∈ G.M.Pol B.ψ B.emb,
      δ f ∈ G.M.Pol B.ψ B.emb ∧ ∀ f₁ : SInf F (Fin a × Fin (a + a')),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ ↔ f₁ = δ f) ∧
    ∃ (r s : ℕ) (C : InfinitePlace F → Matrix (Fin (a + a')) (Ix r s) ℂ),
      (∀ w, IsFrame (Complex.I • G.W.J.map (B.emb w).1) (C w)) ∧
      ∀ S : Set (Multiplicative ℝ →* UA σ G.W.J),
        (∀ w, ∀ Z ∈ upq r s, ∃ γ ∈ S, γ ∈ Lines σ G.W ∧ IsGen B.emb C γ (Function.update (fun _ => 0) w Z)) →
        ∀ N : Submodule ℂ (SInf F (Fin a × Fin (a + a'))),
        (∀ γ ∈ S, γ ∈ Lines σ G.W → ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
          ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ → f ∈ N → f₁ ∈ N) →
        ∀ γ ∈ Lines σ G.W, ∀ f ∈ G.M.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a × Fin (a + a')),
          ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ → f ∈ N → f₁ ∈ N := by sorry
