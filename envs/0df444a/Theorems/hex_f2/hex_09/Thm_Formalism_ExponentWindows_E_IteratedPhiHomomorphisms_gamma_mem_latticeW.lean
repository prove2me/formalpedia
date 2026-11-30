-- Prove2me | Theorems.hex_f2.hex_09.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_gamma_mem_latticeW
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.gamma_mem_latticeW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:32:51.796696+00:00
-- url     : https://prove2.me/theorems/f209da9a-3e94-4fcf-9fe8-f68d808e35bc
-- title:
--   Iterated Phi Homomorphisms: gamma mem lattice W
-- statement:
--   The Iterated Phi Homomorphisms construction uses the gamma mem lattice W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L115-L120

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.gamma_mem_latticeW (L : Lat B n V) (c : ZMod n) (ell : ℕ) (Λ : PowerSeries O) (h : L.GammaCongruentArc c ell Λ) :
    ∀ w ∈ L.W c ell Λ, L.γ c w ∈ L.W c ell Λ := by sorry
