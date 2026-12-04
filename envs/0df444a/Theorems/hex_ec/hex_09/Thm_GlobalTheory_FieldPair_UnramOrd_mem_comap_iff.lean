-- Prove2me | Theorems.hex_ec.hex_09.Thm_GlobalTheory_FieldPair_UnramOrd_mem_comap_iff
-- name    : GlobalTheory.FieldPair.UnramOrd.mem_comap_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:06.274176+00:00
-- url     : https://prove2.me/theorems/ec091676-8bc9-5232-8a99-e712afefbade
-- title:
--   Unram Ord: mem comap iff
-- statement:
--   The Unram Ord construction uses the mem comap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceOrdEqAlongEtaleTower.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrPlaceOrdEqAlongEtaleTower.lean#L50-L54

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionDescendsEtaleCover
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComapMaximalIdealEqOfFormallyUnramifiedStatement
import Definitions.hex_82.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceOrdEqAlongEtaleTower
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.UnramOrd
variable {k K : Type} [Field k] [Field K] {c : k →+* K}

theorem GlobalTheory.FieldPair.UnramOrd.mem_comap_iff (E : Place c) {T : Subring K} (h : E.Contains T) (y : T) :
    y ∈ (IsLocalRing.maximalIdeal E.ring).comap (incl E h) ↔ (y : K) = 0 ∨ E.ord y ≠ 0 := by sorry
