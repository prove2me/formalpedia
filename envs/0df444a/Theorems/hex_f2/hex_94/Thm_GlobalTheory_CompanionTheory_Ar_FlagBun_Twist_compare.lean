-- Prove2me | Theorems.hex_f2.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_compare
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.compare
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:32:55.113133+00:00
-- url     : https://prove2.me/theorems/f2945c72-0b15-4691-a659-7efe6b4c0a4a
-- title:
--   Twist: compare
-- statement:
--   The Twist construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L391-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L391-L420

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.compare (h : CoordTie ℤ ξ x) {L : Lat ξ E} {c c' : κ} (hc : x c ≠ 0) (hc' : x c' ≠ 0)
    {s : Ω} (hs : s ∈ chartR x c) (s' : chartR x c') {d : ℕ} (hd : IsSec x d (s * x c ^ d))
    (hd' : IsSec x (d + 1) (s * x c ^ (d + 1))) {r : ℕ} {b b' : Fin r → E}
    (hb : ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q s → L.IsFrameAt b q)
    (hb' : ∀ q : Cpt ξ, InChart ξ x c' q → unitAt ξ q (s' : Ω) → L.IsFrameAt b' q)
    {β : Fin r → Module.Dual Ω E} (hβ : ∀ k l, β k (b l) = if k = l then 1 else 0) (k l : Fin r) :
    ∃ N : ℕ, (s * x c ^ (d + 1) / x c' ^ (d + 1) * (s' : Ω)) ^ N * β k (b' l) ∈ chartR x c' := by sorry
