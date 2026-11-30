-- Prove2me | Theorems.hex_e5.hex_7e.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_cay_zero
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.cay_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:52.415328+00:00
-- url     : https://prove2.me/theorems/e57e54f8-4f72-4b60-be97-d90c296cbdf9
-- title:
--   Reg Dense: cay zero
-- statement:
--   The Reg Dense construction uses the cay zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L86-L88

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegDense
open scoped Polynomial

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.cay_zero {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F) (p q r n : K) :
    cay d β p q r n 0 = 1 := by sorry
