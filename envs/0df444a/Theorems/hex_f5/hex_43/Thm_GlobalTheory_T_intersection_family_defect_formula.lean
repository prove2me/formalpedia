-- Prove2me | Theorems.hex_f5.hex_43.Thm_GlobalTheory_T_intersection_family_defect_formula
-- name    : GlobalTheory.T.intersection_family_defect_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:21.312395+00:00
-- url     : https://prove2.me/theorems/f5437a90-e160-52a0-919e-3dd4877cd8f1
-- title:
--   T: intersection family defect formula
-- statement:
--   The T construction uses the intersection family defect formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntersectionFamilyDefectFormulaStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntersectionFamilyDefectFormulaStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ec.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intersection_family_defect_formula : RatRStatement → ResBridgeStatement → GoodProjExistsStatement → AvoidStatement → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ), IsIntersectionFamily I → ∀ (P J : Ideal (MRing ι)) (e : ℕ) (R : AnLogRes P J e) (L : Fin e → HermLine ι) (A B : HermLine ι) (f g : MRing ι) (w : ((Σ k, ι k) → ℂ) → ℝ), IsArithVar P (e + 1) → (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm A → IsSmoothHerm B → IsLineIso P A.a B.a f g → IsDefectOn P (mcPts P) f g A B w → I P (e + 1) (Fin.snoc L A) - I P (e + 1) (Fin.snoc L B) = -mInt R.A (fun j => potOf R (L j)) (fun x => w (R.lift x x)) := by sorry
