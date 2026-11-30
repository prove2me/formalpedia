-- Prove2me | Theorems.hex_ee.hex_73.Thm_GlobalTheory_Harm_exists_linearIndependent_flag
-- name    : GlobalTheory.Harm.exists_linearIndependent_flag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:02:15.728286+00:00
-- url     : https://prove2.me/theorems/ee737724-a4fe-47d4-b202-aef88aa5a8db
-- title:
--   Harm: exists linear Independent flag
-- statement:
--   The Harm construction uses the exists linear Independent flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L61-L83

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]

theorem GlobalTheory.Harm.exists_linearIndependent_flag {m : ℕ} (hm : m ≤ finrank K V) (v : Fin m → V) :
    ∃ w : Fin m → V, LinearIndependent K w ∧
      ∀ b, v b ∈ Submodule.span K (w '' Set.Iic b) := by sorry
