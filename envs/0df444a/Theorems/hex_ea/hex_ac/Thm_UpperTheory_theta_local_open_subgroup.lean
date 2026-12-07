-- Prove2me | Theorems.hex_ea.hex_ac.Thm_UpperTheory_theta_local_open_subgroup
-- name    : UpperTheory.theta_local_open_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:01.985533+00:00
-- url     : https://prove2.me/theorems/eaac2a5b-f97e-5fb3-9ab7-46bc8568cb56
-- title:
--   Upper Theory: theta local open subgroup
-- statement:
--   The Upper Theory construction uses the theta local open subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaLocalOpenSubgroup.lean#L71-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaLocalOpenSubgroup.lean#L71-L92

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Definitions.hex_a7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstant
import Definitions.hex_8c.hex_1e.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaLocalOpenSubgroup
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.theta_local_open_subgroup :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W)
        (H' : Plane E d d₁), Continuous B.ψ → ∀ (v : Pl F), ∀ φ ∈ SB (Fin n × Fin d → Fv F v), ∀ x : Fin n → Fv F v ⊗[F] E,
        ∃ L : AddSubgroup (Fin n → Fv F v ⊗[F] E), IsOpen (L : Set (Fin n → Fv F v ⊗[F] E)) ∧ ∀ y ∈ L,
          locOp v (M.co.rho B.ψ (partFin v (yAt H' v y))) φ = φ ∧ GlobalTheory.LatVac.psiAt B.ψ v (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (pairV σ X.J v x y)) = 1 := by sorry
