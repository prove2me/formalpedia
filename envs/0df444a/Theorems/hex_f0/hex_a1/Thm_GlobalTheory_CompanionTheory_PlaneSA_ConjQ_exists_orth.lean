-- Prove2me | Theorems.hex_f0.hex_a1.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjQ_exists_orth
-- name    : GlobalTheory.CompanionTheory.PlaneSA.ConjQ.exists_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:16.681473+00:00
-- url     : https://prove2.me/theorems/f0a17703-3a25-5f7d-807b-8b1c08d7f914
-- title:
--   Conj Q: exists orth
-- statement:
--   The Conj Q construction uses the exists orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean#L65-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean#L65-L99

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CompanionTheory.PlaneSA.ConjQ.exists_orth (h2 : (2 : K) ≠ 0) (hd : algebraMap F K d ≠ 0) (hβ : algebraMap F K β ≠ 0)
    (b : Q d β K) (hb : qn b - b.re ^ 2 ≠ 0) :
    ∃ z : Q d β K, z.re = 0 ∧ qn z ≠ 0 ∧
      algebraMap F K d * z.imI * b.imI + algebraMap F K β * z.imJ * b.imJ -
        algebraMap F K d * algebraMap F K β * z.imK * b.imK = 0 := by sorry
