-- Prove2me | Theorems.hex_dc.hex_a4.Thm_SYK_CLT_normalizedQuadraticSum_law
-- name    : SYK.CLT.normalizedQuadraticSum_law
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:09.648154+00:00
-- url     : https://prove2.me/theorems/dca44dc6-e3b4-55a5-addd-0d9967047d9b
-- title:
--   CLT: normalized Quadratic Sum law
-- statement:
--   The CLT construction uses the normalized Quadratic Sum law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L69-L79
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L69-L79

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.normalizedQuadraticSum_law (N q : ℕ) :
    (standardGaussianMeasure N q).map (normalizedQuadraticSum N q) =
    (gaussianCouplings (InteractionIndex N q)).map (fun g =>
      (Real.sqrt (Fintype.card (InteractionIndex N q) : ℝ))⁻¹ *
        ∑ i : InteractionIndex N q, centeredGaussianSquare (g i)) := by sorry
