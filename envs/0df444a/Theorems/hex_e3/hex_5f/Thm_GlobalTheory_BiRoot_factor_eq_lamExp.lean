-- Prove2me | Theorems.hex_e3.hex_5f.Thm_GlobalTheory_BiRoot_factor_eq_lamExp
-- name    : GlobalTheory.BiRoot.factor_eq_lamExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:33:03.628824+00:00
-- url     : https://prove2.me/theorems/e35f8d61-4826-5fc0-bdd0-bac38a9933e8
-- title:
--   Bi Root: factor eq lam Exp
-- statement:
--   The Bi Root construction uses the factor eq lam Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordBundleIsoSymmetricBirigidifiedCompl.lean#L212-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordBundleIsoSymmetricBirigidifiedCompl.lean#L212-L251

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertLineBundle
import Definitions.hex_ca.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismDescendsToAlgebraic
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianPullback
import Definitions.hex_3f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAppellHumbert
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFactor
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorImFormIntegralOnLattice
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierTrivialization
import Definitions.hex_4d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierIntegralImaginary
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoSymmetricBirigidifiedCompl
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BiRoot
open GlobalTheory.ProdUnifSq GlobalTheory.TorusRM

theorem GlobalTheory.BiRoot.factor_eq_lamExp : ∀ (g : ℕ) (Hm : Matrix (Fin (g + g)) (Fin (g + g)) ℂ) (c : ℂ) (z l : Fin (g + g) → ℂ),
    Hm.submatrix (Fin.castAdd g) (Fin.castAdd g) = 0 → Hm.submatrix (Fin.natAdd g) (Fin.natAdd g) = 0 →
    Hm.submatrix (Fin.natAdd g) (Fin.castAdd g) = Hm.submatrix (Fin.castAdd g) (Fin.natAdd g) →
    c * Complex.exp (Real.pi / 2 * (LamAdd.B Hm (Fin.append (halfL g l) 0) (Fin.append 0 (halfR g l)) +
      LamAdd.B Hm (Fin.append 0 (halfR g l)) (Fin.append (halfL g l) 0))) =
      Complex.exp (Real.pi * LamAdd.B Hm (Fin.append (halfL g l) 0) (Fin.append 0 (halfR g l))) →
    c * Complex.exp (Real.pi * (z ⬝ᵥ Hm.mulVec (star l)) + Real.pi / 2 * (l ⬝ᵥ Hm.mulVec (star l))) =
      Complex.exp (LamAdd.Q (Hm.submatrix (Fin.castAdd g) (Fin.natAdd g)) z l) := by sorry
