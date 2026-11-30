-- Prove2me | Theorems.hex_f7.hex_ed.Thm_SYK_GaussianChaos_hasSum_hermiteOrthonormal
-- name    : SYK.GaussianChaos.hasSum_hermiteOrthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:08:56.881323+00:00
-- url     : https://prove2.me/theorems/f7edeac0-1930-5898-9821-f547e9cee257
-- title:
--   Gaussian Chaos: has Sum hermite Orthonormal
-- statement:
--   The Gaussian Chaos construction uses the has Sum hermite Orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L348-L354
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L348-L354

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hasSum_hermiteOrthonormal {ι : Type*} [Fintype ι]
    (hdense : (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤)
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun α : ι → ℕ => ⟪hermiteOrthonormal α, f⟫_ℝ • hermiteOrthonormal α) f := by sorry
