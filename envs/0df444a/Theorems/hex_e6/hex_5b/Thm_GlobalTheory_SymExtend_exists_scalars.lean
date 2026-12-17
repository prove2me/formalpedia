-- Prove2me | Theorems.hex_e6.hex_5b.Thm_GlobalTheory_SymExtend_exists_scalars
-- name    : GlobalTheory.SymExtend.exists_scalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:18:46.432924+00:00
-- url     : https://prove2.me/theorems/e65b212e-4ce2-5d61-9c8e-2514faf033a5
-- title:
--   Sym Extend: exists scalars
-- statement:
--   The Sym Extend construction uses the exists scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitOfAssociated.lean#L209-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitOfAssociated.lean#L209-L282

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_7d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericNormalLocalBase
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfAssociated
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl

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
noncomputable section
open GlobalTheory GlobalTheory.SymExtend
open GlobalTheory.CechPic TopologicalSpace
variable {R : Type} [CommRing R] [IsDomain R] (G : Over (Sp R))

theorem GlobalTheory.SymExtend.exists_scalars [Flat G.hom] [IsIntegral (pullback G.hom (jK R))]
    (hK : Function.Surjective (pullback.snd G.hom (jK R)).appTop.hom) {N : LB G.left} (hN : N.IsLB) (s t : N.Sec)
    (ht : ∀ y, cl t (pullback.fst G.hom (jK R)) y ≠ 0)
    (hst : ∀ y, cl s (pullback.fst G.hom (jK R)) y = cl t (pullback.fst G.hom (jK R)) y) :
    ∃ r r' : R, r ≠ 0 ∧ r' ≠ 0 ∧ ∀ x : G.left, Associates.mk (GlobalTheory.TwistLoc.gc G.hom x r') * cl s (𝟙 _) x =
      Associates.mk (GlobalTheory.TwistLoc.gc G.hom x r) * cl t (𝟙 _) x := by sorry
