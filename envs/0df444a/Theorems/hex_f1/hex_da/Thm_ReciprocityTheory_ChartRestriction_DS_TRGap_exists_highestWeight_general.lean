-- Prove2me | Theorems.hex_f1.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_exists_highestWeight_general
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.exists_highestWeight_general
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:09:36.094774+00:00
-- url     : https://prove2.me/theorems/f1da8601-35e8-5aa2-afae-91b113ccade1
-- title:
--   TRGap: exists highest Weight general
-- statement:
--   The TRGap construction uses the exists highest Weight general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L60-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L60-L115

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {A : Fin n → Fin n → Module.End ℂ X}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.exists_highestWeight_general (ε : Fin n → Bool)
    (hK : ∀ a b c d, ε a = ε b → ε c = ε d →
      A a b * A c d - A c d * A a b = (if b = c then A a d else 0) - (if d = a then A c b else 0))
    (hreal : ∀ c (w : X) (z : ℂ), w ≠ 0 → A c c w = z • w → z = ((z.re : ℝ) : ℂ))
    {S : Submodule ℂ X} (hfd : FiniteDimensional ℂ S) (hS : IsKStableSub ε A S) (hne : S ≠ ⊥) :
    ∃ w ∈ S, w ≠ 0 ∧ ∃ μ : Fin n → ℝ, IsKHWVec ε A μ w := by sorry
