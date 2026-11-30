-- Prove2me | Theorems.hex_e5.hex_9a.Thm_GlobalTheory_CompanionTheory_NormLB_exists_chart_of_gen
-- name    : GlobalTheory.CompanionTheory.NormLB.exists_chart_of_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:37:57.709524+00:00
-- url     : https://prove2.me/theorems/e59a406e-0656-577a-a164-daccd18d0361
-- title:
--   Norm LB: exists chart of gen
-- statement:
--   The Norm LB construction uses the exists chart of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L259-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L259-L263

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}

theorem GlobalTheory.CompanionTheory.NormLB.exists_chart_of_gen {q : X ⟶ Y} (hq : IsClosedMap q) {y : Y} {W : X.Opens} (hW : ∀ x : X, q x = y → x ∈ W)
    (e : Frame L W) : ∃ c : Σ V : Y.Opens, Frame L (q ⁻¹ᵁ V), y ∈ c.1 := by sorry
