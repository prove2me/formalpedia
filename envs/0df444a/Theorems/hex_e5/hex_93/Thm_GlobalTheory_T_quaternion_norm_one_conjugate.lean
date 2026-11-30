-- Prove2me | Theorems.hex_e5.hex_93.Thm_GlobalTheory_T_quaternion_norm_one_conjugate
-- name    : GlobalTheory.T.quaternion_norm_one_conjugate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:10.938865+00:00
-- url     : https://prove2.me/theorems/e5939635-7aed-571f-9d20-eec9528d4430
-- title:
--   T: quaternion norm one conjugate
-- statement:
--   The T construction uses the quaternion norm one conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugateStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugateStatement.lean#L9-L12

import Mathlib
import Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_df.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugateStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quaternion_norm_one_conjugate : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F), (2 : K) ≠ 0 → d ≠ 0 → β ≠ 0 →
  ∀ x b : Q d β K, qn x = 1 → qn b = 1 → x.re = b.re → x.re ^ 2 ≠ 1 →
    ∃ y : (Q d β K)ˣ, (y : Q d β K) * x * ((y⁻¹ : (Q d β K)ˣ) : Q d β K) = b := by sorry
