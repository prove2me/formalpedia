-- Prove2me | Theorems.hex_ea.hex_34.Thm_PI_OmLocU_gram_rem
-- name    : PI.OmLocU.gram_rem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:46:30.288634+00:00
-- url     : https://prove2.me/theorems/ea34b5be-b594-5f63-8f15-1e0d64eb28c3
-- title:
--   Om Loc U: gram rem
-- statement:
--   The Om Loc U construction uses the gram rem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/CrossMSmulRight.lean#L79-L84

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
variable {R : Type} [CommRing R] [Algebra F R]

theorem PI.OmLocU.gram_rem {a : ℕ} (y Z W : Fin a → Fin n → R ⊗[F] E) :
    gramR R σ J (y + Z + W) - gramR R σ J (y + Z) -
        (gramR R σ J (y + W) - gramR R σ J y - gramR R σ J W) =
      crossM σ J Z W + gramR R σ J W := by sorry
