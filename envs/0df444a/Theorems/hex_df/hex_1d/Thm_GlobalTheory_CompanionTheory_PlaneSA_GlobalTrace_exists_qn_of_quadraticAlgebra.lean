-- Prove2me | Theorems.hex_df.hex_1d.Thm_GlobalTheory_CompanionTheory_PlaneSA_GlobalTrace_exists_qn_of_quadraticAlgebra
-- name    : GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.exists_qn_of_quadraticAlgebra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:10:30.699254+00:00
-- url     : https://prove2.me/theorems/df1d7425-a76d-5bff-b55d-0d3cc7913127
-- title:
--   Global Trace: exists qn of quadratic Algebra
-- statement:
--   The Global Trace construction uses the exists qn of quadratic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L59-L84

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleNormTrace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open GroundTheory.Automorphic GroundTheory.Global
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace

theorem GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.exists_qn_of_quadraticAlgebra {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {d β t : K}
    (hβ : ¬ SqNorm d β) {x y : QuadraticAlgebra K (-1) t}
    (hxy : x ^ 2 - algebraMap K _ d * y ^ 2 = algebraMap K _ β) :
    ∃ q : Q d β K, qn q = 1 ∧ 2 * q.re = t := by sorry
