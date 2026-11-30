-- Prove2me | Theorems.hex_ea.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_data
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_data
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:14.95693+00:00
-- url     : https://prove2.me/theorems/eabcd9a2-095d-4e8c-a0c9-89b02be2ec45
-- title:
--   Twist: chart data
-- statement:
--   The Twist construction uses the chart data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L65-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L65-L106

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_data (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (θ : Γ(X, U) →+* Ω),
      (∀ q : X, q ∈ U ↔ ∃ h' : genPt ξ ⤳ q, InChart ξ x c ⟨q, h'⟩) ∧
      (∀ (q : Cpt ξ) (hq : q.1 ∈ U) (r : Γ(X, U)),
        genMap ξ q ((X.presheaf.germ U q.1 hq).hom r) = θ r) ∧
      (∀ r, θ r ∈ chartR x c) ∧ ∀ a ∈ chartR x c, ∃ r, θ r = a := by sorry
