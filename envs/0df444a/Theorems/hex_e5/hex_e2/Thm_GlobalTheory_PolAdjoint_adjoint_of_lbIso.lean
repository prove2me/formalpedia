-- Prove2me | Theorems.hex_e5.hex_e2.Thm_GlobalTheory_PolAdjoint_adjoint_of_lbIso
-- name    : GlobalTheory.PolAdjoint.adjoint_of_lbIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:12:11.671302+00:00
-- url     : https://prove2.me/theorems/e5e29107-fa4a-5bb6-93a5-ff71ea1892e4
-- title:
--   Pol Adjoint: adjoint of lb Iso
-- statement:
--   The Pol Adjoint construction uses the adjoint of lb Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationCrystalFormAdjointConjAction.lean#L204-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationCrystalFormAdjointConjAction.lean#L204-L234

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_60.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjAction
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
open ReciprocityTheory.ChartRestriction.G.Semi MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolAdjoint

theorem GlobalTheory.PolAdjoint.adjoint_of_lbIso (P : GlobalTheory.Published.AbelianDeRham.Free) {R : Type} [CommRing R] {A : Over (Sp R)}
    [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) {L : LB A.left}
    (hL : L.IsLB) {ψ : LinearMap.BilinForm R (HdR A)} (hψ : IsPolForm (dp0 R) (𝟙 _) A L ψ)
    (α β : A ⟶ A) [IsMonHom α] [IsMonHom β]
    (H : LBIso (cubeLB A ![fst A A ≫ α, snd A A] L) (cubeLB A ![fst A A, snd A A ≫ β] L)) (x y : HdR A) :
    ψ (push (dp0 R) (𝟙 _) α x) y = ψ x (push (dp0 R) (𝟙 _) β y) := by sorry
