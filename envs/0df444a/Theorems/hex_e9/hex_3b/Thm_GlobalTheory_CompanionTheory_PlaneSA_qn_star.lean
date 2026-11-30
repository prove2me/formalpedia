-- Prove2me | Theorems.hex_e9.hex_3b.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_star
-- name    : GlobalTheory.CompanionTheory.PlaneSA.qn_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:21:37.852547+00:00
-- url     : https://prove2.me/theorems/e93b5f02-acf3-563b-ae8d-807aafa7d9e1
-- title:
--   Plane SA: qn star
-- statement:
--   The Plane SA construction uses the qn star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L215-L218

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
variable {F : Type} [Field F] {d β : F} {R : Type} [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.PlaneSA.qn_star (x : Q d β R) : qn (star x) = qn x := by sorry
