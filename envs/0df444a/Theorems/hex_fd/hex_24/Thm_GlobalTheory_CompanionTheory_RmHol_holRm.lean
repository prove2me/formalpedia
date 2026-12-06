-- Prove2me | Theorems.hex_fd.hex_24.Thm_GlobalTheory_CompanionTheory_RmHol_holRm
-- name    : GlobalTheory.CompanionTheory.RmHol.holRm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:36:36.875866+00:00
-- url     : https://prove2.me/theorems/fd2416a6-2bd6-57e4-8571-d0797d665aa7
-- title:
--   Rm Hol: hol Rm
-- statement:
--   The Rm Hol construction uses the hol Rm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableCoeffRowAct.lean#L73-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableCoeffRowAct.lean#L73-L89

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyLineUnit
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_e8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableCoeffRowAct
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.RmHol
open PositivityTheory.RgTw (Mat)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmHol
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.RmHol.holRm (n : ℕ) (lam : Fin n → ℤ) : HolRm lam := by sorry
