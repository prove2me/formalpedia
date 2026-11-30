-- Prove2me | Theorems.hex_ee.hex_69.Thm_GlobalTheory_T_norm_one_generated_of_field
-- name    : GlobalTheory.T.norm_one_generated_of_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:25.606832+00:00
-- url     : https://prove2.me/theorems/ee6975a9-ead3-53df-bb5b-71497d33463f
-- title:
--   T: norm one generated of field
-- statement:
--   The T construction uses the norm one generated of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfField
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_cf.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_one_generated_of_field : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K], IsField (K ⊗[F] E) → NormOneGen (sigR K σ) := by sorry
