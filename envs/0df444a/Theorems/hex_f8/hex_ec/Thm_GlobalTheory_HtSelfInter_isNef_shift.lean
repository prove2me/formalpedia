-- Prove2me | Theorems.hex_f8.hex_ec.Thm_GlobalTheory_HtSelfInter_isNef_shift
-- name    : GlobalTheory.HtSelfInter.isNef_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:18:37.056892+00:00
-- url     : https://prove2.me/theorems/f8ecaf36-61b3-5cf0-acba-ec3a9fae8c30
-- title:
--   Ht Self Inter: is Nef shift
-- statement:
--   The Ht Self Inter construction uses the is Nef shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLowerHeight.lean#L154-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLowerHeight.lean#L154-L164

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier
open GlobalTheory GlobalTheory.HtSelfInter
variable {k : Type} [CommRing k] {X Z : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ}

theorem GlobalTheory.HtSelfInter.isNef_shift (hX : IsArithVar p D) {L : HermLB p} {e : ℝ} (hs : L.SemiPos D) (hf : NefFib L)
    (hh : ∀ x, IsAlgPt x → ∃ b, IsPtHt L x b ∧ e ≤ b) :
    (L.shift (fun _ => -e) fun _ => rfl).IsNef D := by sorry
