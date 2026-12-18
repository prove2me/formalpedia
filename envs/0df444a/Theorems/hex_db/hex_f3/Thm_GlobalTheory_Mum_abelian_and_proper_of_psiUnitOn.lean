-- Prove2me | Theorems.hex_db.hex_f3.Thm_GlobalTheory_Mum_abelian_and_proper_of_psiUnitOn
-- name    : GlobalTheory.Mum.abelian_and_proper_of_psiUnitOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:45:53.710501+00:00
-- url     : https://prove2.me/theorems/dbf3126a-f604-5b31-89be-732186b24a5a
-- title:
--   Mum: abelian and proper of psi Unit On
-- statement:
--   The Mum construction uses the abelian and proper of psi Unit On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianProperUniformisedWhereTrivialisationsGene.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianProperUniformisedWhereTrivialisationsGene.lean#L15-L17

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnitsStatement
import Definitions.hex_80.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperUniformisedSemiAbelianOverOpenInAbLocusStatement
import Definitions.hex_a1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianProperUniformisedWhereTrivialisationsGene
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.abelian_and_proper_of_psiUnitOn : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ W : (Sp R).Opens, (∀ y, PsiUnitOn D.toPre y W) → (W : Set (Sp R)) ⊆ abLocus G ∧ IsProper (G.hom ∣_ W) := by sorry
