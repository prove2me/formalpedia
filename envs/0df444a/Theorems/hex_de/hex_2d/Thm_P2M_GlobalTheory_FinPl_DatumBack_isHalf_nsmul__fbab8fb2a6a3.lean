-- Prove2me | Theorems.hex_de.hex_2d.Thm_P2M_GlobalTheory_FinPl_DatumBack_isHalf_nsmul__fbab8fb2a6a3
-- name    : P2M_GlobalTheory_FinPl_DatumBack_isHalf_nsmul__fbab8fb2a6a3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:50:56.579724+00:00
-- url     : https://prove2.me/theorems/de2d1017-baa1-5bd0-80a4-455959b211b1
-- title:
--   P2 M Global Theory Fin Pl Datum Back is Half nsmul  fbab8fb2a6a3: P2 M Global Theory Fin Pl Datum Back is Half nsmul  fbab8fb2a6a3
-- statement:
--   The P2 M Global Theory Fin Pl Datum Back is Half nsmul  fbab8fb2a6a3 construction uses the P2 M Global Theory Fin Pl Datum Back is Half nsmul  fbab8fb2a6a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L173-L174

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

theorem P2M_GlobalTheory_FinPl_DatumBack_isHalf_nsmul__fbab8fb2a6a3 {D : D7} {m n : ℕ} {e : AE D} {u : Mx D m n} (hu : IsHalf e u) (N : ℕ) : IsHalf e (N • u) := by sorry

alias «GlobalTheory».«FinPl».«DatumBack».«isHalf_nsmul'» := P2M_GlobalTheory_FinPl_DatumBack_isHalf_nsmul__fbab8fb2a6a3
