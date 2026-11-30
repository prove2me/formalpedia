-- Prove2me | Theorems.hex_ea.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_G2_tensor_group_mul_kDiag
-- name    : ReciprocityTheory.ChartRestriction.DS.G2.tensor_group_mul_kDiag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:51:10.570265+00:00
-- url     : https://prove2.me/theorems/eaa068a8-a2ef-58dc-9c6d-3e448cd365b6
-- title:
--   G2: tensor group mul k Diag
-- statement:
--   The G2 construction uses the tensor group mul k Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ContinuousUnitaryMatrix.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ContinuousUnitaryMatrix.lean#L19-L41

import Definitions.hex_0d.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_HasDerivAtInvExpCurveEntry
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_a9.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ContinuousUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.G2.tensor_group_mul_kDiag (dual : Bool) (hσ : IsURepOn (UJset ε) σ) {g k : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) (hk : k ∈ Kset ε) (f : Fin n → H) :
    tensGrp dual σ (g * k) f = tensGrp dual σ g (kDiag dual σ k f) := by sorry
