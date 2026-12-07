-- Prove2me | Theorems.hex_f9.hex_8a.Thm_GlobalTheory_SemiUnfold_cocompact_of_semi
-- name    : GlobalTheory.SemiUnfold.cocompact_of_semi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:49:54.918883+00:00
-- url     : https://prove2.me/theorems/f98ae77b-a2d5-5217-876b-2b391ae0eb1e
-- title:
--   Semi Unfold: cocompact of semi
-- statement:
--   The Semi Unfold construction uses the cocompact of semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L83-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L83-L135

import Mathlib
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd GlobalTheory.SemiMean
open scoped Pointwise ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiUnfold
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.SemiUnfold.cocompact_of_semi (Γ N : Subgroup G) [DiscreteTopology Γ] (hN : IsClosed (N : Set G)) (s : K →* G)
    (hs : Continuous s) (hc : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
    (hinj : ∀ n ∈ N, ∀ n' ∈ N, ∀ h h', n * s h = n' * s h' → n = n' ∧ h = h')
    (ΓK : Subgroup K) (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ ΓK)
    (hP : ∃ C : Set (N ⊔ s.range : Subgroup G), IsCompact C ∧ ∀ n : (N ⊔ s.range : Subgroup G),
      ∃ γ ∈ Γ.subgroupOf (N ⊔ s.range), γ * n ∈ C) :
    ∃ C : Set N, IsCompact C ∧ ∀ n : N, ∃ γ ∈ Γ.subgroupOf N, γ * n ∈ C := by sorry
