-- Prove2me | Theorems.hex_f7.hex_51.Thm_GlobalTheory_PhiGam_Model_heckeAlgebra_mapsTo_localisationLatticeSpan
-- name    : GlobalTheory.PhiGam.Model.heckeAlgebra_mapsTo_localisationLatticeSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:48.630012+00:00
-- url     : https://prove2.me/theorems/f751eaba-09fa-4d2c-88d2-6cc67be43a4c
-- title:
--   Model: hecke Algebra maps To localisation Lattice Span
-- statement:
--   The Model construction uses the hecke Algebra maps To localisation Lattice Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L173-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L173-L173

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]

theorem GlobalTheory.PhiGam.Model.heckeAlgebra_mapsTo_localisationLatticeSpan {y : k⸨X⸩} : y ∈ lat k 0 ↔ ∃ b : k⟦X⟧, (b : k⸨X⸩) = y := by sorry
