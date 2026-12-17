-- Prove2me | Theorems.hex_fd.hex_13.Thm_P2M_GlobalTheory_GoodMetric_chernPoly_zero__01707c9b8d2a
-- name    : P2M_GlobalTheory_GoodMetric_chernPoly_zero__01707c9b8d2a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:16:50.3815+00:00
-- url     : https://prove2.me/theorems/fd13a7a2-9c57-52c6-a585-2dd9073d3337
-- title:
--   P2 M Global Theory Good Metric chern Poly zero  01707c9b8d2a: P2 M Global Theory Good Metric chern Poly zero  01707c9b8d2a
-- statement:
--   The P2 M Global Theory Good Metric chern Poly zero  01707c9b8d2a construction uses the P2 M Global Theory Good Metric chern Poly zero  01707c9b8d2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityUnitAndAboveRank.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityUnitAndAboveRank.lean#L9-L11

import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityUnitAndAboveRank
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
open GlobalTheory GlobalTheory.GoodMetric
open Polynomial

theorem P2M_GlobalTheory_GoodMetric_chernPoly_zero__01707c9b8d2a {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : ReciprocityTheory.L2DbarEstimates.V n → Matrix r r ℂ)
    (v : ReciprocityTheory.L2DbarEstimates.V n) : chernPoly G v 0 = 1 := by sorry

alias «GlobalTheory».«GoodMetric».«chernPoly_zero'» := P2M_GlobalTheory_GoodMetric_chernPoly_zero__01707c9b8d2a
