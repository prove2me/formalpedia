-- Prove2me | Theorems.hex_df.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_IndexBound_full_sublattice_normDegree_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.IndexBound.full_sublattice_normDegree_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:41:34.801176+00:00
-- url     : https://prove2.me/theorems/dff28537-07b3-532b-8e99-b4d51c51abb0
-- title:
--   Index Bound: full sublattice norm Degree bounds
-- statement:
--   The Index Bound construction uses the full sublattice norm Degree bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeFullRankSublattice.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormalizedDegreeFullRankSublattice.lean#L8-L9

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_38.hex_8c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeFullRankSubmoduleBounds
import Definitions.hex_57.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublattice
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.IndexBound

theorem GlobalTheory.CompanionTheory.Ar.IndexBound.full_sublattice_normDegree_bounds : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (F : Submodule (𝓞 K) E.carrier), E.rank F = Module.finrank (𝓞 K) E.carrier → E.normDegree F ≤ E.normDegree ⊤ ∧ ∀ d : ℤ, d ≠ 0 → (∀ x : E.carrier, d • x ∈ F) → E.normDegree ⊤ ≤ E.normDegree F + Module.finrank (𝓞 K) E.carrier * Real.log |(d : ℝ)| := by sorry
