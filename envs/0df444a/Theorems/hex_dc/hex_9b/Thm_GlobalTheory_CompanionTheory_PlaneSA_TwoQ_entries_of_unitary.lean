-- Prove2me | Theorems.hex_dc.hex_9b.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_entries_of_unitary
-- name    : GlobalTheory.CompanionTheory.PlaneSA.TwoQ.entries_of_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:07:38.101741+00:00
-- url     : https://prove2.me/theorems/dc9b7d3f-27af-5dac-9deb-5512e503e9c7
-- title:
--   Two Q: entries of unitary
-- statement:
--   The Two Q construction uses the entries of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L75-L86

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
variable {T : Type} [CommRing T]

theorem GlobalTheory.CompanionTheory.PlaneSA.TwoQ.entries_of_unitary (c : T →+* T) {B : T} {M : Matrix (Fin 2) (Fin 2) T} (hdet : M.det = 1)
    (hM : Formalism.UG.cT c M * !![1, 0; 0, -B] * M = !![1, 0; 0, -B]) :
    M 1 1 = c (M 0 0) ∧ M 0 1 = B * c (M 1 0) := by sorry
