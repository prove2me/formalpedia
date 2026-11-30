-- Prove2me | Theorems.hex_ee.hex_9a.Thm_P2M_PI_OmLocU_fibU__of_onto_9911ec6bbaae
-- name    : P2M_PI_OmLocU_fibU__of_onto_9911ec6bbaae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:42.297248+00:00
-- url     : https://prove2.me/theorems/ee9a810d-ffd0-5725-8d7b-bbc82f2a8429
-- title:
--   P2 M PI Om Loc U fib U  of onto 9911ec6bbaae: P2 M PI Om Loc U fib U  of onto 9911ec6bbaae
-- statement:
--   The P2 M PI Om Loc U fib U  of onto 9911ec6bbaae construction uses the P2 M PI Om Loc U fib U  of onto 9911ec6bbaae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OmLocUOfOnto.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OmLocUOfOnto.lean#L17-L19

import Mathlib
import Definitions.hex_3f.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_FibTop
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
import Definitions.hex_30.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmLocUOfOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_fibU__of_onto_9911ec6bbaae (a : ℕ) (Y : TupV (E := E) v n a) (h : HensOnto σ J v Λ ψ a Y) :
    FibU' σ J ψ v Λ a Y := by sorry

alias «PI».«OmLocU».«fibU'_of_onto» := P2M_PI_OmLocU_fibU__of_onto_9911ec6bbaae
