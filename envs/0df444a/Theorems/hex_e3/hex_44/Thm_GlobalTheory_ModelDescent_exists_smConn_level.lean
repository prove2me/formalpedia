-- Prove2me | Theorems.hex_e3.hex_44.Thm_GlobalTheory_ModelDescent_exists_smConn_level
-- name    : GlobalTheory.ModelDescent.exists_smConn_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:53.734233+00:00
-- url     : https://prove2.me/theorems/e34417c0-3a3d-5160-a064-7bedc87ed562
-- title:
--   Model Descent: exists sm Conn level
-- statement:
--   The Model Descent construction uses the exists sm Conn level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmConnModelDescends.lean#L195-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmConnModelDescends.lean#L195-L212

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.ModelDescent

theorem GlobalTheory.ModelDescent.exists_smConn_level {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] (c : R₀ →+* W) (w : W →+* R)
    [Surjective (spMap w)] (G₀ : Over (Sp R₀)) [GrpObj G₀] [IsCommMonObj G₀] [Smooth G₀.hom] [IsSeparated G₀.hom]
    [QuasiCompact G₀.hom] (G' : Over (Sp R)) [GrpObj G'] [GeometricallyConnected G'.hom] (φ₀ : G'.left ⟶ G₀.left)
    (hφ₀ : IsGrpPullback G' G₀ (spMap (w.comp c)) φ₀) :
    ∃ (G : Over (Sp W)) (_ : GrpObj G) (ε : (Over.pullback (spMap w)).obj G ≅ G') (π : G.left ⟶ G₀.left),
      SmConn G ∧ IsMonHom ε.hom ∧ IsGrpPullback G G₀ (spMap c) π := by sorry
