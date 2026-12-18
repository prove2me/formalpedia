-- Prove2me | Theorems.hex_e0.hex_15.Thm_GlobalTheory_Mum_PsiUnitAb_subset_abLocus_of_psiUnitOn
-- name    : GlobalTheory.Mum.PsiUnitAb.subset_abLocus_of_psiUnitOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:24:53.306996+00:00
-- url     : https://prove2.me/theorems/e015b863-6feb-5bd3-b29a-b154e261567f
-- title:
--   Psi Unit Ab: subset ab Locus of psi Unit On
-- statement:
--   The Psi Unit Ab construction uses the subset ab Locus of psi Unit On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupAbelianWhereTrivialisationsUnits.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupAbelianWhereTrivialisationsUnits.lean#L20-L38

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_0e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFixedUnramifiedCompleteTraitStatement
import Definitions.hex_97.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointMemAbelianLocusOfFixedTorsionStatement
import Definitions.hex_0e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PsiUnitAb

theorem GlobalTheory.Mum.PsiUnitAb.subset_abLocus_of_psiUnitOn : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → Unif (maximalIdeal R) D A G → ∀ W : (Sp R).Opens, (∀ y, PsiUnitOn D.toPre y W) → (W : Set (Sp R)) ⊆ abLocus G := by sorry
