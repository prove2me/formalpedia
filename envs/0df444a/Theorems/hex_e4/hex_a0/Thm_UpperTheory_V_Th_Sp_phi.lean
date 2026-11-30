-- Prove2me | Theorems.hex_e4.hex_a0.Thm_UpperTheory_V_Th_Sp_phi
-- name    : UpperTheory.V.Th.Sp.phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:22.708755+00:00
-- url     : https://prove2.me/theorems/e4a06348-6988-5248-a4de-876f15d60091
-- title:
--   Sp: phi
-- statement:
--   The Sp construction uses the phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/ImportsMore.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/ImportsMore.lean#L5-L27

import Mathlib
import Definitions.hex_fb.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial

theorem UpperTheory.V.Th.Sp.phi :
    ∀ (S M O X : Type) [CommRing S] [AddCommGroup M] [Module S M] [Module.Projective S M] [CommRing O] [AddCommGroup X] [Module O X] (th : S →+* O) (ell : S →+ X) (lam : M →+ O), (∀ a b, ell (a * b) = th a • ell b + th b • ell a) → (∀ (σ : S) m, lam (σ • m) = th σ * lam m) → ∃ Φ : M →+ X, ∀ (σ : S) m, Φ (σ • m) = th σ • Φ m + lam m • ell σ := by sorry
