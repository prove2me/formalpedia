-- Prove2me | Theorems.hex_f4.hex_09.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjQ_pureSub_mul
-- name    : GlobalTheory.CompanionTheory.PlaneSA.ConjQ.pureSub_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:16.870834+00:00
-- url     : https://prove2.me/theorems/f409eef7-0dd8-5594-a47e-0824e915f402
-- title:
--   Conj Q: pure Sub mul
-- statement:
--   The Conj Q construction uses the pure Sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean#L36-L46

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ConjQ
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.ConjQ.pureSub_mul (x b : Q d β K) (hre : x.re = b.re) (hq : qn x = qn b) :
    pureSub x b * x = star b * pureSub x b := by sorry
