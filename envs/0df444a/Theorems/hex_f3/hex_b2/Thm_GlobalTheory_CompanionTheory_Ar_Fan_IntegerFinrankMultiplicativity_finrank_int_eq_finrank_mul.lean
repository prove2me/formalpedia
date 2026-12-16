-- Prove2me | Theorems.hex_f3.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Fan_IntegerFinrankMultiplicativity_finrank_int_eq_finrank_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.finrank_int_eq_finrank_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:06:35.105579+00:00
-- url     : https://prove2.me/theorems/f3b2ae99-d9c3-57ff-bd88-c2477916485f
-- title:
--   Integer Finrank Multiplicativity: finrank int eq finrank mul
-- statement:
--   The Integer Finrank Multiplicativity construction uses the finrank int eq finrank mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimensionLabelBounded.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimensionLabelBounded.lean#L102-L109

import Mathlib
import Definitions.hex_cb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanCarrierDimensionBounded
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_82.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimensionLabelBounded
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_PolFan_finrank_int_eq_finrank_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity

theorem GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.finrank_int_eq_finrank_mul (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O]
    (X : Type) [AddCommGroup X] [Module O X] :
    Module.finrank ℤ X = Module.finrank ℤ O * Module.finrank O X := by sorry
