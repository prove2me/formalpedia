-- Prove2me | Theorems.hex_dc.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_point
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:34:00.496317+00:00
-- url     : https://prove2.me/theorems/dcbe8cd5-5f17-480f-ba21-b734aec55792
-- title:
--   Twist: chart point
-- statement:
--   The Twist construction uses the chart point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L130-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L130-L153

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_point (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) (q : Cpt ξ) (hqc : InChart ξ x c q) :
    ∃ Q : Ideal (chartR x c), Q.IsPrime ∧ ∀ a : chartR x c, a ∈ Q ↔ ¬ unitAt ξ q (a : Ω) := by sorry
