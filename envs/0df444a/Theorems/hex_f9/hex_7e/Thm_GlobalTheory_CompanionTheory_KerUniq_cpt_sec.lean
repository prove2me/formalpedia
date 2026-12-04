-- Prove2me | Theorems.hex_f9.hex_7e.Thm_GlobalTheory_CompanionTheory_KerUniq_cpt_sec
-- name    : GlobalTheory.CompanionTheory.KerUniq.cpt_sec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:11.684705+00:00
-- url     : https://prove2.me/theorems/f97e8dc4-f281-559b-bc31-b1b094a11497
-- title:
--   Ker Uniq: cpt sec
-- statement:
--   The Ker Uniq construction uses the cpt sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelUniqueness.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelUniqueness.lean#L171-L186

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_c7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ContinuousIteratedFDerivPartial
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerUniq
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] msK
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_27
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_28
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_29
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_31
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_33
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_36
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_37
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_117
attribute [local instance] GlobalTheory.CompanionTheory.KerUniq._p2m_local_instance_de6f66a273_118
variable (E : KMod n)
variable {E}
variable {β : Mat n → ℝ} {v : E.V}

theorem GlobalTheory.CompanionTheory.KerUniq.cpt_sec {U : Set (Mat n)} (hU : ∀ y ∈ U, ∀ k₂ : UK n, y * k₂.1 ∈ U) (hUG : U ⊆ GLs n)
    (hc : HasCompactSupport β) (hs : tsupport β ⊆ U) : Cpt (sec E β v) := by sorry
