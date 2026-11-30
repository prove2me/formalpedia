-- Prove2me | Theorems.hex_db.hex_e8.Thm_PositivityTheory_HtPt_Flagb_exists_basis
-- name    : PositivityTheory.HtPt.Flagb.exists_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:25:13.165532+00:00
-- url     : https://prove2.me/theorems/dbe8184d-7298-4041-895c-b0aba1d508ad
-- title:
--   Flagb: exists basis
-- statement:
--   The Flagb construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L24-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean#L24-L109

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {A Ω W : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup W] [Module Ω W] [Module A W]
  [IsScalarTower A Ω W]

theorem PositivityTheory.HtPt.Flagb.exists_basis (hinj : Function.Injective (algebraMap A Ω)) (N : Submodule A W) {r : ℕ}
    (φ : Fin r → W →ₗ[Ω] Ω) (t : Fin r → Ω) (ht : ∀ i, t i ≠ 0)
    (hφ : ∀ w ∈ N, (∀ j, φ j w = 0) → w = 0)
    (ha : ∀ m : Ideal A, m.IsMaximal → ∀ i, ∃ s ∉ m, ∃ n ∈ N, (∀ j < i, φ j n = 0) ∧ φ i n = algebraMap A Ω s * t i)
    (hb : ∀ m : Ideal A, m.IsMaximal → ∀ i, ∀ n ∈ N, (∀ j < i, φ j n = 0) →
      ∃ s ∉ m, ∃ a : A, algebraMap A Ω s * φ i n = algebraMap A Ω a * t i) :
    ∃ b : Module.Basis (Fin r) A N, ∀ i, (∀ j < i, φ j (b i) = 0) ∧ φ i (b i) = t i := by sorry
