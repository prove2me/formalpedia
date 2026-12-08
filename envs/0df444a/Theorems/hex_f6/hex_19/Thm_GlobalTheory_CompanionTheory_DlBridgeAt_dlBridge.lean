-- Prove2me | Theorems.hex_f6.hex_19.Thm_GlobalTheory_CompanionTheory_DlBridgeAt_dlBridge
-- name    : GlobalTheory.CompanionTheory.DlBridgeAt.dlBridge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:02:54.816755+00:00
-- url     : https://prove2.me/theorems/f6192581-59db-5a5f-bbc1-682059bcdc63
-- title:
--   Dl Bridge At: dl Bridge
-- statement:
--   The Dl Bridge At construction uses the dl Bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaBlocksExponent.lean#L37-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaBlocksExponent.lean#L37-L58

import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_c7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardResidueEqQV
import Definitions.hex_d2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlocksExponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.CompanionTheory.DlBridgeAt

theorem GlobalTheory.CompanionTheory.DlBridgeAt.dlBridge : PositivityTheory.Rg.BcB.F.Tail.PExp.DlBridge := by sorry
