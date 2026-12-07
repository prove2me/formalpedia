-- Prove2me | Theorems.hex_ea.hex_82.Thm_GlobalTheory_UnipMatch_cond_iff
-- name    : GlobalTheory.UnipMatch.cond_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:07.252078+00:00
-- url     : https://prove2.me/theorems/ea82b5f8-8c87-5c41-aa49-e695e017a88d
-- title:
--   Unip Match: cond iff
-- statement:
--   The Unip Match construction uses the cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentSiegelSetIff.lean#L49-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentSiegelSetIff.lean#L49-L119

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentSiegelSetIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open Formalism.UG (cT)
open GlobalTheory.ThKLiftCusp
noncomputable section
open GlobalTheory GlobalTheory.UnipMatch
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipMatch.cond_iff {d j : ℕ} (J : Matrix (Fin d) (Fin d) E) (hJ : ∀ i l, σ (J l i) = -J i l) {c : E} (hc : c ≠ 0)
    (Y : Matrix (Fin d) (Fin j) E) (U : Matrix (Fin d) (Fin d) (AE F E)) :
    (U * incM F Y = incM F Y ∧
      (∀ z, (∀ k, formA σ J z (incV F fun i => Y i k) = 0) → ∃ a, U *ᵥ z = z + incM F Y *ᵥ a) ∧
      ∀ z k, formA σ J (U *ᵥ z - z) (incV F fun i => Y i k) = 0) ↔
    ((U - 1) * adMat F Y = 0 ∧ adMat F (cT (σ : E →+* E) Y * (c • J.map σ)) * (U - 1) = 0 ∧
      ∀ x : Fin d → E, (cT (σ : E →+* E) Y * (c • J.map σ)) *ᵥ x = 0 →
        ∃ a : Fin j → AF F ⊗[F] E, (U - 1) *ᵥ (fun i => inclR (F := F) (AF F) (x i)) = adMat F Y *ᵥ a) := by sorry
