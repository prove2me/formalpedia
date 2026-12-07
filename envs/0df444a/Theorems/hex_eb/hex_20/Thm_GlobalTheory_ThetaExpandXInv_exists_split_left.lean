-- Prove2me | Theorems.hex_eb.hex_20.Thm_GlobalTheory_ThetaExpandXInv_exists_split_left
-- name    : GlobalTheory.ThetaExpandXInv.exists_split_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:01:42.153937+00:00
-- url     : https://prove2.me/theorems/eb209e2b-f74a-5b7e-b360-282cc2b3183a
-- title:
--   Theta Expand XInv: exists split left
-- statement:
--   The Theta Expand XInv construction uses the exists split left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelEquivariance.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelEquivariance.lean#L25-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_52.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEquivariance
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
noncomputable section
open GlobalTheory GlobalTheory.ThetaExpandXInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThetaExpandXInv.exists_split_left {n n₁ d₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {B : Base F E} {H : Plane E n n₁} {j₀ j₁ : ℕ}
    (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hL : X.L.IsLattice E) (x : Matrix (Fin n) (Fin d₁) E) :
    ∃ (s t : Fin d₁ → E) (U : Matrix (Fin n₁) (Fin d₁) E),
      x = Matrix.vecMulVec H.x s + H.ι * U + Matrix.vecMulVec H.y t := by sorry
