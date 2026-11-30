-- Prove2me | Theorems.hex_ec.hex_13.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_lattice_split
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.lattice_split
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:48:30.61637+00:00
-- url     : https://prove2.me/theorems/ec13117e-27b9-4d17-a316-8bfdc5cd345b
-- title:
--   Semi Deg Idx: lattice split
-- statement:
--   The Semi Deg Idx construction uses the lattice split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCB.lean#L58-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegCB.lean#L58-L176

import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_42.hex_09.Def_ReciprocityTheory_SemistableReduction_SemiDegCB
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
open NumberField
open scoped nonZeroDivisors

theorem ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.lattice_split (K : Type) [Field K] [NumberField K] : ∀ (k : ℕ)
    (X : Submodule (𝓞 K) (Fin k → K)), X.FG → intVec K k ≤ X →
    ∃ (C : Fin k → Submodule (𝓞 K) K) (z : Fin k → Fin k → K),
      (∀ i, (C i).FG) ∧ (∀ i, 1 ≤ C i) ∧ (∀ j i : Fin k, i < j → z j i = 0) ∧
      (∀ j, z j j = 1) ∧
      (∀ t : Fin k → K, (∀ i, t i ∈ C i) → ∑ i, t i • z i ∈ X) ∧
      (∀ x ∈ X, ∃ t : Fin k → K, (∀ i, t i ∈ C i) ∧ x = ∑ i, t i • z i) ∧
      (intVec K k).toAddSubgroup.relIndex X.toAddSubgroup =
        ∏ i, (1 : Submodule (𝓞 K) K).toAddSubgroup.relIndex (C i).toAddSubgroup
  := by sorry
