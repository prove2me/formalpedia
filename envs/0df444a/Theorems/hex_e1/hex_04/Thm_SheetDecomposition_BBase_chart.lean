-- Prove2me | Theorems.hex_e1.hex_04.Thm_SheetDecomposition_BBase_chart
-- name    : SheetDecomposition.BBase.chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:18:49.320913+00:00
-- url     : https://prove2.me/theorems/e1045a15-a462-44bd-9c2e-cc5de53bbff6
-- title:
--   BBase: chart
-- statement:
--   The BBase construction uses the chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L105-L118

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem SheetDecomposition.BBase.chart (h : CoordTie o ξ x) (c : κ) (hc : x c ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hg : genPt ξ ∈ U),
      (∀ q : X, q ∈ U ↔ ∃ h : genPt ξ ⤳ q, InChart ξ x c ⟨q, h⟩) ∧ Function.Injective (ev ξ U hg) ∧
      ∀ a, a ∈ (ev ξ U hg).range ↔ a ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by sorry
