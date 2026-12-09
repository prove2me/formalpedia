-- Prove2me | Theorems.hex_ea.hex_76.Thm_P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_zero__4b6dd3352307
-- name    : P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_zero__4b6dd3352307
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:28:52.142954+00:00
-- url     : https://prove2.me/theorems/ea76e505-1ecc-54bc-a1b9-43c9607ebd44
-- title:
--   P2 M Global Theory Fin Pl Datum Back is SBHalf zero  4b6dd3352307: P2 M Global Theory Fin Pl Datum Back is SBHalf zero  4b6dd3352307
-- statement:
--   The P2 M Global Theory Fin Pl Datum Back is SBHalf zero  4b6dd3352307 construction uses the P2 M Global Theory Fin Pl Datum Back is SBHalf zero  4b6dd3352307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L170-L171

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DatumBack
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.FinPl.OverProof GlobalTheory.FinPl.LatMem

theorem P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_zero__4b6dd3352307 {D : D7} {S T : HSp D} (e : AE D) (Λ : AddSubgroup (WO S T)) : IsSBHalf e Λ (0 : WO S T → ℂ) := by sorry

alias «GlobalTheory».«FinPl».«DatumBack».«isSBHalf_zero'» := P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_zero__4b6dd3352307
