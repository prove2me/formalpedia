-- Prove2me | Theorems.hex_ec.hex_67.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieSections_spMap_comp__baaa4142789c
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_LieSections_spMap_comp__baaa4142789c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:39:56.771236+00:00
-- url     : https://prove2.me/theorems/ec6721cf-b172-5bf6-88ea-4842a2091734
-- title:
--   P2 M Global Theory Companion Theory Ar Lie Sections sp Map comp  baaa4142789c: P2 M Global Theory Companion Theory Ar Lie Sections sp Map comp  baaa4142789c
-- statement:
--   The P2 M Global Theory Companion Theory Ar Lie Sections sp Map comp  baaa4142789c construction uses the P2 M Global Theory Companion Theory Ar Lie Sections sp Map comp  baaa4142789c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean#L16-L19

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_ce.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtends
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSections
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.LieVB
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]

theorem P2M_GlobalTheory_CompanionTheory_Ar_LieSections_spMap_comp__baaa4142789c {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (c : A →+* B) (d : B →+* C) :
    spMap (d.comp c) = spMap d ≫ spMap c := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«LieSections».«spMap_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_LieSections_spMap_comp__baaa4142789c
