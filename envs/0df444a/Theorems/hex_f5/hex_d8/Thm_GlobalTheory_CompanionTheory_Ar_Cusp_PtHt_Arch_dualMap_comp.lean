-- Prove2me | Theorems.hex_f5.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_dualMap_comp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.dualMap_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:49:51.927306+00:00
-- url     : https://prove2.me/theorems/f5d812c2-2369-5a29-af4e-cb90deb2349b
-- title:
--   Arch: dual Map comp
-- statement:
--   The Arch construction uses the dual Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartIntegralLattice.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartIntegralLattice.lean#L26-L28

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_de.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexBaseChange
import Definitions.hex_96.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbedding
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_75.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeAltBis
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeExistsStatement
import Definitions.hex_5f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeActionStatement
import Definitions.hex_17.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChangeStatement
import Definitions.hex_9f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianBundleFibreTangentStatement
import Definitions.hex_90.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieValuePullbackFieldExtStatement
import Definitions.hex_d2.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositiveStatement
import Definitions.hex_46.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompatStatement
import Definitions.hex_87.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedFamilyBasisChangeStatement
import Definitions.hex_59.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartIntegralLattice
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.dualMap_comp {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (f : R →+* R') (g : R' →+* R'') :
    dualMap (g.comp f) = (dualMap g).comp (dualMap f) := by sorry
