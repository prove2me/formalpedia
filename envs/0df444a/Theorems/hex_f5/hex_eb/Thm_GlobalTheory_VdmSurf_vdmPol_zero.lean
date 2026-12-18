-- Prove2me | Theorems.hex_f5.hex_eb.Thm_GlobalTheory_VdmSurf_vdmPol_zero
-- name    : GlobalTheory.VdmSurf.vdmPol_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:28:08.049748+00:00
-- url     : https://prove2.me/theorems/f5eb27b0-9697-5a4e-bcbb-94a86a0a0944
-- title:
--   Vdm Surf: vdm Pol zero
-- statement:
--   The Vdm Surf construction uses the vdm Pol zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagValueSecondChernDegree.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagValueSecondChernDegree.lean#L33-L37

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_11.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricGrLBPullFlag
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundlePullFlag
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_1b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimension
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalFlagBundleExistsStatement
import Definitions.hex_a7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValueSecondChernDegree
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.VdmSurf
open Limits

theorem GlobalTheory.VdmSurf.vdmPol_zero (r : ℕ) : vdmPol r 0 = ((r.factorial : ℝ)⁻¹) •
    (aeval fun z : Σ _ : Unit, Fin r => (MvPolynomial.X (some z.2) : MvPolynomial (Option (Fin r)) ℝ))
      ((∑ z : Σ _ : Unit, Fin r, MvPolynomial.X z ^ 2) * (∏ a : Unit, ∏ i : Fin r, ∏ i' ∈ Finset.Ioi i,
        (MvPolynomial.X (⟨a, i'⟩ : Σ _ : Unit, Fin r) - MvPolynomial.X ⟨a, i⟩)) : MvPolynomial (Σ _ : Unit, Fin r) ℝ) := by sorry
