-- Prove2me | Theorems.hex_dc.hex_73.Thm_GlobalTheory_T_affineOpen_meeting_fibres_is_nonvanishingLocus
-- name    : GlobalTheory.T.affineOpen_meeting_fibres_is_nonvanishingLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:04:42.922167+00:00
-- url     : https://prove2.me/theorems/dc736388-1605-5c69-8632-875cd5350bc9
-- title:
--   T: affine Open meeting fibres is nonvanishing Locus
-- statement:
--   The T construction uses the affine Open meeting fibres is nonvanishing Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenMeetingFibresIsNonvanishingLocusStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenMeetingFibresIsNonvanishingLocusStatement.lean#L12-L13

import Mathlib
import Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenMeetingFibresIsNonvanishingLocus
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_bc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenMeetingFibresIsNonvanishingLocusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affineOpen_meeting_fibres_is_nonvanishingLocus : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → ∃ c : Pic A.left, IsLocus c V := by sorry
