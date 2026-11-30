-- Prove2me | Theorems.hex_e7.hex_4b.Thm_QEC_Coding_BDL26RZLocalEdgeTower_physical_Y_dressed_Z
-- name    : QEC.Coding.BDL26RZLocalEdgeTower.physical_Y_dressed_Z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:20:08.522948+00:00
-- url     : https://prove2.me/theorems/e74b60ea-7ef6-4da2-b975-e0ae9cf1d2b7
-- title:
--   BDL26 RZLocal Edge Tower: physical Y dressed Z
-- statement:
--   The BDL26 RZLocal Edge Tower construction uses the physical Y dressed Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RZLocalEdgeTower.lean#L525-L531
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RZLocalEdgeTower.lean#L525-L531

import Definitions.hex_3f.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroQVertexTower
import Definitions.hex_74.hex_e6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundaryTailInvariance
import Definitions.hex_55.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RZLocalEdgeTower
import Theorems.hex_fb.hex_59.Thm_QEC_Coding_BDL26ActualFailureReadout_physical_Y_dressed_Z
import Theorems.hex_59.hex_84.Thm_QEC_Coding_BDL26BoundaryTailInvariance_physical_Y_dressed_Z
import Theorems.hex_87.hex_58.Thm_QEC_Coding_BDL26FirstZeroEmptySuffix_physical_Y_dressed_Z
import Theorems.hex_77.hex_45.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_physical_Y_dressed_Z
import Theorems.hex_b1.hex_c4.Thm_QEC_Coding_BDL26FirstZeroQVertexTower_physical_Y_dressed_Z

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RZLocalEdgeTower
open MultiscaleDecoder BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26LocalizedHistoryErrorDescent BDL26RZMap1CoordinateBridge
open BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26CSSHamiltonian BDL26ActualFailureReadout BDL26TransposedStoppedDecoder
open PauliSymplectic
open scoped Classical BigOperators
open QEC.Semantics BDL26PairedDecoderPhase

theorem QEC.Coding.BDL26RZLocalEdgeTower.physical_Y_dressed_Z (S : OddScale) (n : Nat) (s : Visible S n) (q : Physical S (n+2))
    (t : Killed S n q) :
    (PauliSymplectic.toHermitianQubitOperator (CSSDaviesLocality.singlePauli q .y)*BDL26PairedDecoderChannel.dressedZ S n-
      BDL26PairedDecoderChannel.dressedZ S n*PauliSymplectic.toHermitianQubitOperator (CSSDaviesLocality.singlePauli q .y))*
      atom S n s=0 := by sorry
