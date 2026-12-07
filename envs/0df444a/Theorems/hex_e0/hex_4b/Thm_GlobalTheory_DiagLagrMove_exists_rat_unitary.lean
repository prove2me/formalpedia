-- Prove2me | Theorems.hex_e0.hex_4b.Thm_GlobalTheory_DiagLagrMove_exists_rat_unitary
-- name    : GlobalTheory.DiagLagrMove.exists_rat_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:34.264197+00:00
-- url     : https://prove2.me/theorems/e04b3869-d1c2-5079-8715-ce0794abae58
-- title:
--   Diag Lagr Move: exists rat unitary
-- statement:
--   The Diag Lagr Move construction uses the exists rat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceDarbouxCharacter.lean#L188-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceDarbouxCharacter.lean#L188-L245

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceDarbouxCharacter
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DiagLagrMove
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.DiagLagrMove.exists_rat_unitary [CharZero F] [CharZero E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {d d₁ : ℕ}
    (J : Matrix (Fin d) (Fin d) E) (J₁ : Matrix (Fin d₁) (Fin d₁) E) (hJ : ∀ i j, σ (J j i) = -J i j)
    (hJu : J.det ≠ 0) (hJ₁u : J₁.det ≠ 0) (x y : Fin d → E) (ι : Matrix (Fin d) (Fin d₁) E)
    (xx : form σ J x x = 0) (xy : form σ J x y = 1)
    (orth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) (gram : ιᵀ * J * ι.map σ = J₁)
    (e : Fin d ≃ (Unit ⊕ Unit) ⊕ Fin d₁) :
    ∃ g g' : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) E, gᵀ * dbl J * g.map σ = dbl J ∧
      g * Matrix.of (fun s j => lagCol x ι (e j) s) = diagCols (Fin d) ∧ g * g' = 1 := by sorry
