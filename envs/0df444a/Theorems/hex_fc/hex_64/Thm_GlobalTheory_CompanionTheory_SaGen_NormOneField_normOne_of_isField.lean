-- Prove2me | Theorems.hex_fc.hex_64.Thm_GlobalTheory_CompanionTheory_SaGen_NormOneField_normOne_of_isField
-- name    : GlobalTheory.CompanionTheory.SaGen.NormOneField.normOne_of_isField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:16:19.760258+00:00
-- url     : https://prove2.me/theorems/fc64dc61-133c-57a4-b111-1cabb7ae27c0
-- title:
--   Norm One Field: norm One of is Field
-- statement:
--   The Norm One Field construction uses the norm One of is Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfField.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormOneGeneratedOfField.lean#L84-L100

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2d.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfField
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NormOneField

theorem GlobalTheory.CompanionTheory.SaGen.NormOneField.normOne_of_isField : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K], IsField (K ⊗[F] E) →
    NormOneGen (sigR K σ) := by sorry
