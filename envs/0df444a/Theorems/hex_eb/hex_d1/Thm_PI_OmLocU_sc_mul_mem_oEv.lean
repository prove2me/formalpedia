-- Prove2me | Theorems.hex_eb.hex_d1.Thm_PI_OmLocU_sc_mul_mem_oEv
-- name    : PI.OmLocU.sc_mul_mem_oEv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:11:51.679127+00:00
-- url     : https://prove2.me/theorems/ebd15b48-639e-4592-aa0a-5a737942c399
-- title:
--   Om Loc U: sc mul mem o Ev
-- statement:
--   The Om Loc U construction uses the sc mul mem o Ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L105-L115

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))

theorem PI.OmLocU.sc_mul_mem_oEv {r : Fv F v} (hr : r ∈ v.adicCompletionIntegers F) {o : Fv F v ⊗[F] E}
    (ho : o ∈ OEv (E := E) v) : sc (E := E) v r * o ∈ OEv (E := E) v := by sorry
