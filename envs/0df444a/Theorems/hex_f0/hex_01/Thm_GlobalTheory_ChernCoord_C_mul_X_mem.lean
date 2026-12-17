-- Prove2me | Theorems.hex_f0.hex_01.Thm_GlobalTheory_ChernCoord_C_mul_X_mem
-- name    : GlobalTheory.ChernCoord.C_mul_X_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:01.015417+00:00
-- url     : https://prove2.me/theorems/f0013863-5b28-5a9b-8562-265d25452e7d
-- title:
--   Chern Coord: C mul X mem
-- statement:
--   The Chern Coord construction uses the C mul X mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyIsHomogeneous.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyIsHomogeneous.lean#L39-L45

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ChernCoord

theorem GlobalTheory.ChernCoord.C_mul_X_mem {σ : Type} {a : MvPolynomial σ ℂ} (ha : a.IsHomogeneous 1) :
    Polynomial.C a * Polynomial.X ∈ gradedSubring σ := by sorry
