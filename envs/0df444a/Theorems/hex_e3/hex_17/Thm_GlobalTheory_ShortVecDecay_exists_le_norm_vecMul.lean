-- Prove2me | Theorems.hex_e3.hex_17.Thm_GlobalTheory_ShortVecDecay_exists_le_norm_vecMul
-- name    : GlobalTheory.ShortVecDecay.exists_le_norm_vecMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:16.882737+00:00
-- url     : https://prove2.me/theorems/e3173f37-0974-5244-a525-b6081191e8d1
-- title:
--   Short Vec Decay: exists le norm vec Mul
-- statement:
--   The Short Vec Decay construction uses the exists le norm vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecaysOfMemSmoothSpan.lean#L99-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecaysOfMemSmoothSpan.lean#L99-L130

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped Pointwise
open GlobalTheory GlobalTheory.ShortVecDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.ShortVecDecay.exists_le_norm_vecMul {ω κ : Set (GA E a)} (hω : IsCompact ω) (hκ : IsCompact κ) {L : Set (Fin a → Af E)}
    (hL : IsCompact L) : ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ ω, ∀ k ∈ κ, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i) (ρ : ℝ), 0 < ρ →
      (∀ i, ρ ≤ r i) → ∀ η : Fin a → E, η ≠ 0 → ∀ x : Fin a → Ad E,
        x = (fun j => algebraMap E (Ad E) (η j)) ᵥ* (b * (diagUnits a fun i => posIdele (K := E) (r i) (hr i)) * k).val →
        (fun i => pFin E (x i)) ∈ L → δ * ρ ≤ ‖fun i => pInf E (x i)‖ := by sorry
