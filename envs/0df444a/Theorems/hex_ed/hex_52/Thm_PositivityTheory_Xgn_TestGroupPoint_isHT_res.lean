-- Prove2me | Theorems.hex_ed.hex_52.Thm_PositivityTheory_Xgn_TestGroupPoint_isHT_res
-- name    : PositivityTheory.Xgn.TestGroupPoint.isHT_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:55.811136+00:00
-- url     : https://prove2.me/theorems/ed521e32-b525-53b6-b358-3bd28776005d
-- title:
--   Test Group Point: is HT res
-- statement:
--   The Test Group Point construction uses the is HT res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L232-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValAtSpecMap.lean#L232-L323

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open PositivityTheory.HtPt.Htat

theorem PositivityTheory.Xgn.TestGroupPoint.isHT_res {R : Type} [CommRing R] [IsDomain R] {T₁ T₂ : Type} [CommGroup T₁] [Finite T₁] [CommGroup T₂]
    (Γ₁ : QFGroup R T₁) (Γ₂ : QFGroup R T₂) {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) {i₁ : Γ₁.G.left ⟶ G.left}
    {i₂ : Γ₂.G.left ⟶ G.left} (h₁ : Γ₁.IsTorsionAlong G x N₁ i₁) (h₂ : Γ₂.IsTorsionAlong G x N₂ i₂)
    {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (α : T₁ →* T₂)
    (hα : ∀ t, (Γ₂.pt (α t)).left ≫ i₂ = (Γ₁.pt t).left ≫ i₁) (χ : T₂ →* Rˣ) (w : Module.Dual R L)
    (h : Γ₂.IsHT i₂ M N₂ χ w) : Γ₁.IsHT i₁ M N₁ (χ.comp α) w := by sorry
