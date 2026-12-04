-- Prove2me | Theorems.hex_f2.hex_a3.Thm_PositivityTheory_Xgn_ToricTorsionRankBounds_card_toric_torsion
-- name    : PositivityTheory.Xgn.ToricTorsionRankBounds.card_toric_torsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:27:20.048638+00:00
-- url     : https://prove2.me/theorems/f2a3bd2a-80b4-5618-b803-26455b3f470f
-- title:
--   Toric Torsion Rank Bounds: card toric torsion
-- statement:
--   The Toric Torsion Rank Bounds construction uses the card toric torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TwoTorsionRankBound.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TwoTorsionRankBound.lean#L21-L42

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_2b.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbPartBaseChange
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionMulCardToricTorsion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_09.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TwoTorsionRankBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ToricTorsionRankBounds

theorem PositivityTheory.Xgn.ToricTorsionRankBounds.card_toric_torsion (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G]
    (E : TorusExtension G) (N : ℕ) (hN : (N : k) ≠ 0) :
    Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ N = 1 ∧ ∃ y, x = y ≫ E.i} =
      N ^ @Module.finrank ℤ E.X _ E.addCommGroup.toAddCommMonoid _ := by sorry
