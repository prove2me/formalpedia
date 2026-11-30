-- Prove2me | Theorems.hex_e7.hex_49.Thm_formB_symm
-- name    : formB_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:01.358049+00:00
-- url     : https://prove2.me/theorems/e749b34a-2ade-5897-af66-8c1af725447c
-- title:
--   form B symm: form B symm
-- statement:
--   The form B symm construction uses the form B symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8280-L8282
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8280-L8282

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem formB_symm {p q : ℂ → ℝ} (hp : MemLp p 2 (volume.restrict (ball (0 : ℂ) 1))) (hpm : StronglyMeasurable p)
    (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hqm : StronglyMeasurable q) : formB p q = formB q p := by sorry
