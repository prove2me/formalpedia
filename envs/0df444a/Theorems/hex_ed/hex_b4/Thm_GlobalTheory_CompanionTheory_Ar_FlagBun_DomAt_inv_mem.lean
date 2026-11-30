-- Prove2me | Theorems.hex_ed.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_DomAt_inv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.DomAt.inv_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:32:42.673026+00:00
-- url     : https://prove2.me/theorems/edb44ed2-3655-4395-8fff-c0ed66c6a5ee
-- title:
--   Dom At: inv mem
-- statement:
--   The Dom At construction uses the inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDominatingSurjective.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDominatingSurjective.lean#L46-L57

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_56.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDominatingSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}}
variable {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {Ω' : Type} [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.DomAt.inv_mem {i : Ω →+* Ω'} {A : ValuationSubring Ω'} {p : Cpt ξ} (h : DomAt ξ i A p) {a : Ω}
    (h0 : a ≠ 0) (ha : a ∈ regAt ξ p) (hi : i a⁻¹ ∈ A) : a⁻¹ ∈ regAt ξ p := by sorry
