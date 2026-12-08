-- Prove2me | Theorems.hex_f1.hex_58.Thm_GlobalTheory_PlaceOfIdem_exists_place
-- name    : GlobalTheory.PlaceOfIdem.exists_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:23:10.676343+00:00
-- url     : https://prove2.me/theorems/f158534b-9422-5e46-b761-83eb93924e4c
-- title:
--   Place Of Idem: exists place
-- statement:
--   The Place Of Idem construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlace.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPlace.lean#L15-L45

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalComponentAdelicAddChar
import Definitions.hex_40.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlace
import Theorems.hex_ed.hex_ba.Thm_GlobalTheory_LocMod_Witness_exists_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocMod
open GlobalTheory GlobalTheory.PlaceOfIdem
open GlobalTheory.IdemModTwo GlobalTheory.SplitChart GlobalTheory.SplitIdem

theorem GlobalTheory.PlaceOfIdem.exists_place : ∀ (D : D7) (e : Formalism.L2.Theta.AE D), IsSplitIdem D e →
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k)
      (p : Place D k), p.e = e := by sorry
