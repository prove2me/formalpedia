-- Prove2me | Theorems.hex_de.hex_5e.Thm_ann_continuousOn
-- name    : ann_continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:55.2725+00:00
-- url     : https://prove2.me/theorems/de5ec189-5e45-4b93-b008-97daaa89f3ad
-- title:
--   ann continuous On: ann continuous On
-- statement:
--   The ann continuous On construction uses the ann continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2764-L2765
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2764-L2765

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}

theorem ann_continuousOn (hψ : IsHelmholtzOn k ψ (annulus a b)) :
    ContinuousOn ψ (annulus a b) := by sorry
