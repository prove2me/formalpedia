-- Prove2me | Theorems.hex_de.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twist_retract_d79f336d62c9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_twist_retract_d79f336d62c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:49:38.550803+00:00
-- url     : https://prove2.me/theorems/de98ae41-9419-4888-92d1-11655faa2d82
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman twist retract d79f336d62c9: P2 M Ground Theory Heights  Heights Kleiman twist retract d79f336d62c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman twist retract d79f336d62c9 construction uses the P2 M Ground Theory Heights  Heights Kleiman twist retract d79f336d62c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwistSplit.lean#L22-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwistSplit.lean#L22-L64

import Mathlib
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Definitions.hex_91.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwistSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ} (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
  {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
include hG hB

theorem P2M_GroundTheory_Heights__Heights_Kleiman_twist_retract_d79f336d62c9 (i : ℕ) :
    ∃ (ι : ((G.twist (B.pow n)).twist (twistSys S x c)).H i →+ cohom (twGraded η M₀) i c)
      (π : cohom (twGraded η M₀) i c →+ ((G.twist (B.pow n)).twist (twistSys S x c)).H i),
      ∀ z, π (ι z) = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«twist_retract» := P2M_GroundTheory_Heights__Heights_Kleiman_twist_retract_d79f336d62c9
