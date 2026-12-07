-- Prove2me | Theorems.hex_dc.hex_2b.Thm_GlobalTheory_SemiHaar_fd_ne_top
-- name    : GlobalTheory.SemiHaar.fd_ne_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:53:58.797947+00:00
-- url     : https://prove2.me/theorems/dc2b190e-026e-583f-aec0-61860ddba61a
-- title:
--   Semi Haar: fd ne top
-- statement:
--   The Semi Haar construction uses the fd ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L77-L87

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
omit [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]

theorem GlobalTheory.SemiHaar.fd_ne_top (Γ : Subgroup N) [Countable Γ] {K : Set N} (hK : IsCompact K) (hcov : ∀ g, ∃ γ ∈ Γ, γ * g ∈ K)
    (ν : Measure N) [ν.IsHaarMeasure] {𝓝 : Set N} (h𝓝 : IsFundamentalDomain Γ 𝓝 ν) : ν 𝓝 ≠ ⊤ := by sorry
