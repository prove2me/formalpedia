-- Prove2me | Theorems.hex_fb.hex_ee.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_eventually_eval_ne
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.eventually_eval_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:57.368392+00:00
-- url     : https://prove2.me/theorems/fbeed530-d9c0-5367-bfb0-90eb9ec3a089
-- title:
--   Reg Dense: eventually eval ne
-- statement:
--   The Reg Dense construction uses the eventually eval ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L53-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L53-L72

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

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.eventually_eval_ne {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    (hV : ∃ V ∈ 𝓝 (0 : K), (1 : K) ∉ V) (P : K[X]) (hP : P ≠ 0) :
    ∀ᶠ e in 𝓝[≠] (0 : K), P.eval e ≠ 0 := by sorry
