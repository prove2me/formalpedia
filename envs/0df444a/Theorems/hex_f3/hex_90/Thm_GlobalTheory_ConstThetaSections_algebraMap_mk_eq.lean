-- Prove2me | Theorems.hex_f3.hex_90.Thm_GlobalTheory_ConstThetaSections_algebraMap_mk_eq
-- name    : GlobalTheory.ConstThetaSections.algebraMap_mk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:20:22.921037+00:00
-- url     : https://prove2.me/theorems/f390ee8e-8c7c-59a9-96c3-f6afd7da5ff2
-- title:
--   Const Theta Sections: algebra Map mk eq
-- statement:
--   The Const Theta Sections construction uses the algebra Map mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L195-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L195-L207

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections

theorem GlobalTheory.ConstThetaSections.algebraMap_mk_eq {O : Type} [CommRing O] [StarRing O] (A : AnArc O) (j : ℕ) [NeZero j] (α : A.X)
    (th : (Fin A.gB → ℂ) → ℂ) (v : A.V) {m : ℕ} (hm : ∀ mu, 0 ≤ (m : ℤ) + A.exponent j α mu) :
    algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (PowerSeries.mk fun k => ∑ mu ∈ A.level j α ((k : ℤ) - m), A.term j α th mu v) =
      HahnSeries.single (m : ℤ) (1 : ℂ) * A.FSum j α th v := by sorry
