-- Prove2me | Theorems.hex_fe.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_BT_FinPart_mono_finMap
-- name    : GlobalTheory.CompanionTheory.Ar.BT.FinPart.mono_finMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:43:04.494288+00:00
-- url     : https://prove2.me/theorems/fef84584-442a-5f49-9c5e-0bdcd6b16bc4
-- title:
--   Fin Part: mono fin Map
-- statement:
--   The Fin Part construction uses the mono fin Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionGroupOpenImmersionLift.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionGroupOpenImmersionLift.lean#L112-L123

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_de.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionGroupOpenImmersionLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.FinPart
variable {R : Type} [CommRing R] [IsDomain R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] {N : ℕ} {T : Type} [CommGroup T] {Γ : QFGroup R T} {i : Γ.G.left ⟶ G.left}
  {H : Type} [CommGroup H] {Γf : QFGroup R H} {u : Γf.G ⟶ Γ.G} [IsMonHom u]

theorem GlobalTheory.CompanionTheory.Ar.BT.FinPart.mono_finMap (ht : Γ.IsTorsionAlong G (𝟙 _) N i) [IsOpenImmersion u.left] : Mono (finMap ht u) := by sorry
