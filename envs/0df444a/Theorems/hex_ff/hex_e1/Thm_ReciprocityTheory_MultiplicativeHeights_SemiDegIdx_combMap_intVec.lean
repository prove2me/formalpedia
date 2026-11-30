-- Prove2me | Theorems.hex_ff.hex_e1.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_combMap_intVec
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.combMap_intVec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:09:06.694181+00:00
-- url     : https://prove2.me/theorems/ffe1b8b2-7df1-47ca-a31e-237fc6d02cdc
-- title:
--   Semi Deg Idx: comb Map int Vec
-- statement:
--   The Semi Deg Idx construction uses the comb Map int Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegC.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegC.lean#L87-L94

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_51.hex_55.Def_ReciprocityTheory_SemistableReduction_SemiDegCE
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiDegIdx
open NumberField Matrix
open scoped nonZeroDivisors

theorem ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.combMap_intVec {K : Type} [Field K] [NumberField K] {r k : ℕ}
    {b : Fin k → Fin r → K} {t : Fin k → K} (ht : t ∈ intVec K k)
    (P : Submodule (𝓞 K) (Fin r → K)) (hP : ∀ i, b i ∈ P) : combMap b t ∈ P := by sorry
