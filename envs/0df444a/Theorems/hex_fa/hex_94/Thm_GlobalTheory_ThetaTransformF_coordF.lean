-- Prove2me | Theorems.hex_fa.hex_94.Thm_GlobalTheory_ThetaTransformF_coordF
-- name    : GlobalTheory.ThetaTransformF.coordF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:02:25.115552+00:00
-- url     : https://prove2.me/theorems/fa9479d9-04eb-522c-911b-992211d99c40
-- title:
--   Theta Transform F: coord F
-- statement:
--   The Theta Transform F construction uses the coord F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L131-L152

import Mathlib
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAMulEqZeroIffSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransformF
open Formalism.IndefR.DatumF GlobalTheory.ThetaTransform GlobalTheory.SWQ
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}

theorem GlobalTheory.ThetaTransformF.coordF (m n N : ℕ) (e : Matrix (Fin m) (Fin n) (AF F ⊗[F] E) ≃ₗ[AF F] VA F N) :
    Continuous e ∧ Continuous e.symm ∧
      (∀ x, x.map (finPartF F E) = 0 ↔ fin (e x).1 = 0 ∧ fin (e x).2 = 0) ∧
      (∀ x, x.map (infPartF F E) = 0 ↔ inf (e x).1 = 0 ∧ inf (e x).2 = 0) := by sorry
