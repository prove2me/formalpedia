-- Prove2me | Theorems.hex_f5.hex_2b.Thm_GlobalTheory_ThK_CTZero_hasSig_zero_aniso
-- name    : GlobalTheory.ThK.CTZero.hasSig_zero_aniso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:01:35.782056+00:00
-- url     : https://prove2.me/theorems/f52baef0-44da-5281-a92b-d441008f0e51
-- title:
--   CTZero: has Sig zero aniso
-- statement:
--   The CTZero construction uses the has Sig zero aniso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAExistsNonzeroCoefficient.lean#L19-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAExistsNonzeroCoefficient.lean#L19-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationConstantStatement
import Definitions.hex_24.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroCoefficient
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CTZero
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.CTZero.hasSig_zero_aniso {n s : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : HasSig M 0 s) (y : Fin n → ℂ)
    (hy : y ⬝ᵥ M *ᵥ star y = 0) : y = 0 := by sorry
