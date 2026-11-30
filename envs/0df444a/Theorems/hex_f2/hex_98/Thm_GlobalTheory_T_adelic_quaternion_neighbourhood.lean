-- Prove2me | Theorems.hex_f2.hex_98.Thm_GlobalTheory_T_adelic_quaternion_neighbourhood
-- name    : GlobalTheory.T.adelic_quaternion_neighbourhood
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:02:38.329206+00:00
-- url     : https://prove2.me/theorems/f2980014-e39a-54db-8dfe-a3215d2b9873
-- title:
--   T: adelic quaternion neighbourhood
-- statement:
--   The T construction uses the adelic quaternion neighbourhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionNeighbourhoodStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionNeighbourhoodStatement.lean#L9-L14

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_b4.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhoodStatement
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

theorem GlobalTheory.T.adelic_quaternion_neighbourhood : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (a : Q d β (AF F)), ∀ V ∈ 𝓝 a,
  ∃ T : Finset (Pl F), ∃ U : (u : Pl F) → Set (Q d β (Kp u)),
    (∀ u, U u ∈ 𝓝 (qmap (proj u) a)) ∧ (∀ w : InfinitePlace F, (Sum.inl w : Pl F) ∈ T) ∧
    ∀ b : Q d β (AF F), (∀ u ∈ T, qmap (proj u) b ∈ U u) →
      (∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → IntQ v (qmap (proj (Sum.inr v)) b)) → b ∈ V := by sorry
