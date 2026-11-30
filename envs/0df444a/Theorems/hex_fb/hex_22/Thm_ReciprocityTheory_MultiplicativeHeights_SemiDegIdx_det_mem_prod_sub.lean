-- Prove2me | Theorems.hex_fb.hex_22.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_det_mem_prod_sub
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.det_mem_prod_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:48:15.555297+00:00
-- url     : https://prove2.me/theorems/fb22380f-4fdc-4270-bba8-9da4ffbd0377
-- title:
--   Semi Deg Idx: det mem prod sub
-- statement:
--   The Semi Deg Idx construction uses the det mem prod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCC.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCC.lean#L112-L118

import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_42.hex_09.Def_ReciprocityTheory_SemistableReduction_SemiDegCB
import Definitions.hex_5e.hex_7d.Def_Lemmata_MiscLemmasR_Imports
import Definitions.hex_e7.hex_a9.Def_ReciprocityTheory_SemistableReduction_SemiDegCC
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

theorem ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.det_mem_prod_sub {K : Type} [Field K] [NumberField K] {k : ℕ}
    (p : Fin k → Submodule (𝓞 K) K) (T : Matrix (Fin k) (Fin k) K)
    (hT : ∀ i j, T i j ∈ p i) : T.det ∈ ∏ i, p i := by sorry
