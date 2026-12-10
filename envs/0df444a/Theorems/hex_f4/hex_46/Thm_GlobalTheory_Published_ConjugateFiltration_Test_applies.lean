-- Prove2me | Theorems.hex_f4.hex_46.Thm_GlobalTheory_Published_ConjugateFiltration_Test_applies
-- name    : GlobalTheory.Published.ConjugateFiltration.Test.applies
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:57:23.140883+00:00
-- url     : https://prove2.me/theorems/f4461eb7-606e-54f8-8859-898bca218894
-- title:
--   Test: applies
-- statement:
--   The Test construction uses the applies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration.lean#L102-L112

import Mathlib
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_1b.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration_a8c1ce949d0820db
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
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
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ConjugateFiltration GlobalTheory.Published.ConjugateFiltration.Test
variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (hR : (p : R) = 0)
include hR

theorem GlobalTheory.Published.ConjugateFiltration.Test.applies (H : ConjugateFiltration) (D : DualAbelianScheme) (F : AbelianDeRham.Free)
    (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) :
    ∃ (B : Over (Sp R)) (_ : GrpObj B) (P : LB (A ⊗ B).left) (φ : HdR A →ₗ[R] HdR B →ₗ[R] R),
      GlobalTheory.AbDual.IsDual A B P ∧ GlobalTheory.AbDual.IsCorrForm (dp0 R) (𝟙 _) A B P φ ∧
      ∀ x ∈ (conjDR p R hR A).dualAnnihilator, ∀ y ∈ (conjDR p R hR B).dualAnnihilator, φ x y = 0 := by sorry
