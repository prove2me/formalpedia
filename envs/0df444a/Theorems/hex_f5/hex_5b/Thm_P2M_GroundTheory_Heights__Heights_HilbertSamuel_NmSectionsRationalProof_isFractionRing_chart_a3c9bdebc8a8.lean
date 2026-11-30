-- Prove2me | Theorems.hex_f5.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_isFractionRing_chart_a3c9bdebc8a8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_isFractionRing_chart_a3c9bdebc8a8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:34.269672+00:00
-- url     : https://prove2.me/theorems/f55b4f72-ff79-5c97-a0ac-13e3c9e6b28f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof is Fraction Ring chart a3c9bdebc8a8: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof is Frac
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof is Fraction Ring chart a3c9bdebc8a8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof is Fraction Ring chart a3c9bdebc8a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L42-L59

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_isFractionRing_chart_a3c9bdebc8a8 [CharZero Ω] (y : (Σ k, ι k) → Ω) (hbir : Birational y) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    IsFractionRing (Algebra.adjoin ℚ (Set.range fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩)) Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRationalProof».«isFractionRing_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_isFractionRing_chart_a3c9bdebc8a8
