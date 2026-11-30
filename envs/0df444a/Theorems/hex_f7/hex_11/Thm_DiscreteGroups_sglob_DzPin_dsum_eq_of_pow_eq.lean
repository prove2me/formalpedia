-- Prove2me | Theorems.hex_f7.hex_11.Thm_DiscreteGroups_sglob_DzPin_dsum_eq_of_pow_eq
-- name    : DiscreteGroups.sglob.DzPin.dsum_eq_of_pow_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:14:04.053321+00:00
-- url     : https://prove2.me/theorems/f7115239-49af-5e9f-858b-f3cc2fbd3f07
-- title:
--   Dz Pin: dsum eq of pow eq
-- statement:
--   The Dz Pin construction uses the dsum eq of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinA.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinA.lean#L54-L66

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin

theorem DiscreteGroups.sglob.DzPin.dsum_eq_of_pow_eq {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k]
    [Algebra (ZMod p) k] {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
    (D : Stick.GSDatum p f k A Q) {a₁ a₂ a₃ a₄ r : ℕ} (h₁ : a₁ < p ^ f - 1) (h₂ : a₂ < p ^ f - 1)
    (h₃ : a₃ < p ^ f - 1) (h₄ : a₄ < p ^ f - 1) (hr : 0 < r)
    (h : (D.g a₁ * D.g a₂) ^ r = (D.g a₃ * D.g a₄) ^ r) :
    Stick.dsum p a₁ + Stick.dsum p a₂ = Stick.dsum p a₃ + Stick.dsum p a₄ := by sorry
