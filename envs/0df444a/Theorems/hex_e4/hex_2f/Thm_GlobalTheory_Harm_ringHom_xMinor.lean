-- Prove2me | Theorems.hex_e4.hex_2f.Thm_GlobalTheory_Harm_ringHom_xMinor
-- name    : GlobalTheory.Harm.ringHom_xMinor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:23.606376+00:00
-- url     : https://prove2.me/theorems/e42fb4a3-81dc-5d95-b065-1636a4d50554
-- title:
--   Harm: ring Hom x Minor
-- statement:
--   The Harm construction uses the ring Hom x Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L138-L141

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.ringHom_xMinor [Fintype κ'] (F : Poly R T p q κ →+* Poly S T p q κ') (t : T) (i : Fin p)
    (ε : Fin p → κ → R) (ε' : Fin p → κ' → S)
    (h : ∀ a b, F (xForm t a (ε b)) = xForm t a (ε' b)) : F (xMinor t i ε) = xMinor t i ε' := by sorry
