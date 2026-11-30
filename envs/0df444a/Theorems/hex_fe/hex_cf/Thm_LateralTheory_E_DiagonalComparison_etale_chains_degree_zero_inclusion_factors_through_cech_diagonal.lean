-- Prove2me | Theorems.hex_fe.hex_cf.Thm_LateralTheory_E_DiagonalComparison_etale_chains_degree_zero_inclusion_factors_through_cech_diagonal
-- name    : LateralTheory.E.DiagonalComparison.etale_chains_degree_zero_inclusion_factors_through_cech_diagonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:13.371938+00:00
-- url     : https://prove2.me/theorems/fecf2319-72cb-5f23-97ec-b1462ffb44ad
-- title:
--   Diagonal Comparison: etale chains degree zero inclusion factors through cech diagonal
-- statement:
--   The Diagonal Comparison construction uses the etale chains degree zero inclusion factors through cech diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L58-L63

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_1c.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiagonalComparison

theorem LateralTheory.E.DiagonalComparison.etale_chains_degree_zero_inclusion_factors_through_cech_diagonal {R : Type} [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) :
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map (inv (((chains R).map (diag f)).f 0)) ≫
      LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (sch.obj Y)) ≫ (chains R).map (diag f) =
    LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (cech f)) := by sorry
