-- Prove2me | Theorems.hex_ec.hex_15.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_exists_coords_ne
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.exists_coords_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:17:37.485754+00:00
-- url     : https://prove2.me/theorems/ec1594ce-66b0-5442-a0c5-d3f0195adc6a
-- title:
--   c bm exists boundary: exists coords ne
-- statement:
--   The c bm exists boundary construction uses the exists coords ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMapConj.lean#L49-L55

import Mathlib
import Definitions.hex_76.hex_d6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsFrames
import Definitions.hex_55.hex_5c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMapConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary
open MvPolynomial Filter Topology
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)

theorem PositivityTheory.Xgp.c_bm_exists_boundary.exists_coords_ne (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {O : Set X} (hO : IsOpen O) {y : X}
    (hy : y ∈ O) (hyψ : y ∈ ψ.source) : ∃ y' ∈ O ∩ ψ.source, ∀ i, ψ y' i ≠ 0 := by sorry
