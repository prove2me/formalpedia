-- Prove2me | Theorems.hex_e4.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_unit_chart
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.unit_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:33:10.336366+00:00
-- url     : https://prove2.me/theorems/e4e811dd-bd9e-4feb-adee-abf575d8f632
-- title:
--   Twist: unit chart
-- statement:
--   The Twist construction uses the unit chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L304-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L304-L344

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
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.unit_chart (h : CoordTie ℤ ξ x) {c c' : κ} (hc : x c ≠ 0) {s : Ω} (hs : s ∈ chartR x c) {d : ℕ}
    (hd : IsSec x d (s * x c ^ d)) {q : Cpt ξ} (hq : InChart ξ x c' q)
    (hu : unitAt ξ q (s * x c ^ (d + 1) / x c' ^ (d + 1))) : InChart ξ x c q ∧ unitAt ξ q s := by sorry
