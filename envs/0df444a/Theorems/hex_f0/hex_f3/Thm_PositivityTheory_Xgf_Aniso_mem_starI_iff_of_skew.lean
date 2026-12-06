-- Prove2me | Theorems.hex_f0.hex_f3.Thm_PositivityTheory_Xgf_Aniso_mem_starI_iff_of_skew
-- name    : PositivityTheory.Xgf.Aniso.mem_starI_iff_of_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:36:06.137958+00:00
-- url     : https://prove2.me/theorems/f0f3146e-7805-5411-a088-6b750cb25be2
-- title:
--   Aniso: mem star I iff of skew
-- statement:
--   The Aniso construction uses the mem star I iff of skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean#L88-L92

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R] {I : Type} [Fintype I] [DecidableEq I]

theorem PositivityTheory.Xgf.Aniso.mem_starI_iff_of_skew (G : Matrix I I R) (hG : Gᴴ = -G) (m : Ideal R) (x : I → R) :
    hf G x x ∈ starI m ↔ hf G x x ∈ m := by sorry
