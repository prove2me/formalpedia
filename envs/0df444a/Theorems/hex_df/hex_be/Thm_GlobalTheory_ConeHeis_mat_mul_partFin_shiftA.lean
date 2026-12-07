-- Prove2me | Theorems.hex_df.hex_be.Thm_GlobalTheory_ConeHeis_mat_mul_partFin_shiftA
-- name    : GlobalTheory.ConeHeis.mat_mul_partFin_shiftA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:56.298628+00:00
-- url     : https://prove2.me/theorems/dfbe4334-221e-5403-9f16-49745fc3ad25
-- title:
--   Cone Heis: mat mul part Fin shift A
-- statement:
--   The Cone Heis construction uses the mat mul part Fin shift A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerEigenIdele.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerEigenIdele.lean#L22-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_bb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerEigenIdele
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
open GlobalTheory GlobalTheory.ConeHeis
open GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeHeis.mat_mul_partFin_shiftA {n d n₁ d₁ : ℕ} {J : Matrix (Fin n) (Fin n) E} (v : Pl F) (k : UA σ J)
    (H : Plane E n n₁) (H' : Plane E d d₁) (l : (AE F E)ˣ) (hk : mat k *ᵥ incV F H.x = (l : AE F E) • incV F H.x) :
    (mat k * (partFin v (shiftA H H' 1) : Matrix (Fin n) (Fin d) (AE F E)) : Matrix (Fin n) (Fin d) (AE F E)) =
      partFin v (shiftA H H' l) := by sorry
