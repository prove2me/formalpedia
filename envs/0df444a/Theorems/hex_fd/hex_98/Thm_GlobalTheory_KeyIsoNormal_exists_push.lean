-- Prove2me | Theorems.hex_fd.hex_98.Thm_GlobalTheory_KeyIsoNormal_exists_push
-- name    : GlobalTheory.KeyIsoNormal.exists_push
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:58.924556+00:00
-- url     : https://prove2.me/theorems/fd982026-025d-4508-860a-35bac373675f
-- title:
--   Key Iso Normal: exists push
-- statement:
--   The Key Iso Normal construction uses the exists push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormsEqOfKeyDataIsoComplex.lean#L77-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormsEqOfKeyDataIsoComplex.lean#L77-L131

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.KeyIsoNormal

theorem GlobalTheory.KeyIsoNormal.exists_push {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} (hL : L.IsLB)
    (hL' : L'.IsLB) (ψ : A' ⟶ A) (h : IsGrpPullback A' A (𝟙 _) ψ.left) (w : LB.Iso L' (L.pull ψ.left)) (hw : PGen w)
    {g : ℕ} (u' : HolUnif A' L' g) :
    ∃ u : HolUnif A L g, (∀ z, (u.ex z).left = (u'.ex z).left ≫ ψ.left) ∧ u.Λ = u'.Λ ∧
      ∀ j k z, ψ.left ((u'.ex z).left pt) ∈ L.U j → (u'.ex z).left pt ∈ L'.U k →
        u.fr j z = wv w (u'.ex z).left j k * u'.fr k z := by sorry
