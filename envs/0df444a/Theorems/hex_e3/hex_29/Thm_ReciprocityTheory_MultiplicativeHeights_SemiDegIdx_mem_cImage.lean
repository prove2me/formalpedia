-- Prove2me | Theorems.hex_e3.hex_29.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_mem_cImage
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.mem_cImage
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:23:23.470895+00:00
-- url     : https://prove2.me/theorems/e32978aa-ee0d-4980-8145-9cf71290f2ef
-- title:
--   Semi Deg Idx: mem c Image
-- statement:
--   The Semi Deg Idx construction uses the mem c Image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCC.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCC.lean#L45-L46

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

theorem ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.mem_cImage {K : Type} [Field K] [NumberField K] (c : K →+* K) (C : Submodule (𝓞 K) K)
    {x : K} : x ∈ cImage c C ↔ c x ∈ C := by sorry
