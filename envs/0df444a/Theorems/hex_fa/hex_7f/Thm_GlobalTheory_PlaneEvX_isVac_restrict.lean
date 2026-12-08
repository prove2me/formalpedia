-- Prove2me | Theorems.hex_fa.hex_7f.Thm_GlobalTheory_PlaneEvX_isVac_restrict
-- name    : GlobalTheory.PlaneEvX.isVac_restrict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:52:18.75961+00:00
-- url     : https://prove2.me/theorems/fa7fb573-5370-5182-8822-a24f570419a3
-- title:
--   Plane Ev X: is Vac restrict
-- statement:
--   The Plane Ev X construction uses the is Vac restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleHyperbolicPlaneSplit.lean#L332-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleHyperbolicPlaneSplit.lean#L332-L373

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_48.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDotProductRepresentationCompactCharacterLo
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_89.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitian
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZero
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_df.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMap
import Definitions.hex_c0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeImageOpen
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantVectorLocalSupport
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumVectorIffLatticeEigen
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarboux
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleHyperbolicPlaneSplit
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.PlaneEvX

theorem GlobalTheory.PlaneEvX.isVac_restrict {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n d n₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (r s r' s' : ℕ) (hB : B.IsGood σ) (hX : X.IsHerm σ B r s)
    (hW : W.IsSkew σ B r' s') (X₁ : Spc F E n₁) (x : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E) (hxx : form σ X.J x x = 0)
    (hgram : ιᵀ * X.J * ι.map σ = X₁.J) (hlow : ∀ u, u ∈ X₁.L ↔ ι *ᵥ u ∈ X.L) (M₁ : Model σ X₁ W)
    (j : Fin n₁ × Fin d → Fin n × Fin d)
    (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d)) (hj : Function.Injective j)
    (hco : ∀ z, co.e (incM F ι * z) = (Function.extend j (M₁.co.e z).1 0, Function.extend j (M₁.co.e z).2 0))
    (hI : ∀ w, (co.e w).1 = 0 → (∀ k, (co.e w).2 (j k) = 0) → ∃ z, w = Matrix.vecMulVec (incV F x) z)
    (v : Pl F) (φ : (Fin n × Fin d → Fv F v) → ℂ) (hφ : (⟨co, fun _ => 0, 0, ∅⟩ : Model σ X W).IsVac B.ψ v φ) :
    M₁.IsVac B.ψ v (fun y => φ (Function.extend j y 0)) := by sorry
