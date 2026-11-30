-- Prove2me | Theorems.hex_fc.hex_38.Thm_GlobalTheory_ThK_RankRed_MeanConst_setIntegral_mul_right
-- name    : GlobalTheory.ThK.RankRed.MeanConst.setIntegral_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:31.349396+00:00
-- url     : https://prove2.me/theorems/fc389a20-0e4a-5227-b6bb-d5ca5d52d19c
-- title:
--   Mean Const: set Integral mul right
-- statement:
--   The Mean Const construction uses the set Integral mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanEqMeanConstTerm.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanEqMeanConstTerm.lean#L35-L52

import Mathlib
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RankRed GlobalTheory.ThK.RankRed.MeanConst
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.ThK.RankRed.MeanConst.setIntegral_mul_right (Γ : Subgroup G) [Countable Γ] (ν : Measure G)
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {fd : Set G} (hfd : IsFundamentalDomain Γ fd ν) {φ : G → ℂ}
    (hφ : ∀ γ ∈ Γ, ∀ u, φ (γ * u) = φ u) (k : G) :
    ∫ u in fd, φ (u * k) ∂ν = ∫ u in fd, φ u ∂ν := by sorry
