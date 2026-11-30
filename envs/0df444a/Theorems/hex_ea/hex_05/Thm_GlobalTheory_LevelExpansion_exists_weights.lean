-- Prove2me | Theorems.hex_ea.hex_05.Thm_GlobalTheory_LevelExpansion_exists_weights
-- name    : GlobalTheory.LevelExpansion.exists_weights
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:19:49.21201+00:00
-- url     : https://prove2.me/theorems/ea055815-f1bd-4716-bc1f-8aa53995ee31
-- title:
--   Level Expansion: exists weights
-- statement:
--   The Level Expansion construction uses the exists weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueThickTorusLevelWeightExpansion.lean#L156-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueThickTorusLevelWeightExpansion.lean#L156-L225

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B]
  {q : G ⟶ B} {i : splitTorus S X ⟶ G}
variable {Y : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] {φ : K → (B.left ⟶ Y)} {ε : K → ℤ}

theorem GlobalTheory.LevelExpansion.exists_weights [IsMonHom q] [IsMonHom i] [IsAffineHom q.left] [CompactSpace B.left]
    (hi : IsPullback i (toUnit _) q η[B]) (hL : L.IsLB) (σ : LB.Sec (LB.LinComb L (fun k => q.left ≫ φ k) ε)) :
    ∃ (s : Finset X) (τ : X → LB.Sec (LB.LinComb L (fun k => q.left ≫ φ k) ε)), (∀ α ∉ s, ∀ j, (τ α).f j = 0) ∧
      (∀ α (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ G) (z : Z.left) (J), Good L z J →
        sval (τ α) ((t ≫ i) * y).left z J = gs t.left z ⊤ (charUnit S X α).val * sval (τ α) y.left z J) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good L z J → sval σ r z J = ∑ α ∈ s, sval (τ α) r z J := by sorry
