-- Prove2me | Theorems.hex_eb.hex_f8.Thm_P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_smul__5b09f2a79793
-- name    : P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_smul__5b09f2a79793
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:39:50.042171+00:00
-- url     : https://prove2.me/theorems/ebf80910-50d1-5c9f-99f1-bb3acaa22c24
-- title:
--   P2 M Global Theory Last See Saw Datum is Theta Fun O smul  5b09f2a79793: P2 M Global Theory Last See Saw Datum is Theta Fun O smul  5b09f2a79793
-- statement:
--   The P2 M Global Theory Last See Saw Datum is Theta Fun O smul  5b09f2a79793 construction uses the P2 M Global Theory Last See Saw Datum is Theta Fun O smul  5b09f2a79793 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumExistsAtLevelPrimePlace.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumExistsAtLevelPrimePlace.lean#L51-L59

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_d2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuumStatement
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceAlongLineDatumOverVacuumSplitPlaceStatement
import Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuumStatement
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumExistsAtLevelPrimePlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory GlobalTheory.LastSeeSawDatum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_smul__5b09f2a79793 {S T : HSp D} (r : ℂ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    IsThetaFunO ψ S T (r • f) := by sorry

alias «GlobalTheory».«LastSeeSawDatum».«isThetaFunO_smul'» := P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_smul__5b09f2a79793
