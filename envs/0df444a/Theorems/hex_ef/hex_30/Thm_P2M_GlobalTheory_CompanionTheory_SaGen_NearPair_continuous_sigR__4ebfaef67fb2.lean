-- Prove2me | Theorems.hex_ef.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_sigR__4ebfaef67fb2
-- name    : P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_sigR__4ebfaef67fb2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:11:55.372393+00:00
-- url     : https://prove2.me/theorems/ef3023ba-e228-59f4-b0b8-90ef92cb0fe3
-- title:
--   P2 M Global Theory Companion Theory Sa Gen Near Pair continuous sig R  4ebfaef67fb2: P2 M Global Theory Companion Theory Sa Gen Near Pair continuous sig R  4ebfaef67fb2
-- statement:
--   The P2 M Global Theory Companion Theory Sa Gen Near Pair continuous sig R  4ebfaef67fb2 construction uses the P2 M Global Theory Companion Theory Sa Gen Near Pair continuous sig R  4ebfaef67fb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L164-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L164-L176

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_sigR__4ebfaef67fb2 (σ : E →ₐ[F] E) (K : Type) [NontriviallyNormedField K] [Algebra F K] :
    Continuous (sigR K σ) := by sorry

alias «GlobalTheory».«CompanionTheory».«SaGen».«NearPair».«continuous_sigR'» := P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_sigR__4ebfaef67fb2
