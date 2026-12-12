-- Prove2me | Theorems.hex_fa.hex_61.Thm_P2M_GlobalTheory_ProdUnif_fam__pr_c60b73a70eb7
-- name    : P2M_GlobalTheory_ProdUnif_fam__pr_c60b73a70eb7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:51:31.970491+00:00
-- url     : https://prove2.me/theorems/fa61a30a-9e18-521f-8d66-f67352fe0d7e
-- title:
--   P2 M Global Theory Prod Unif fam  pr c60b73a70eb7: P2 M Global Theory Prod Unif fam  pr c60b73a70eb7
-- statement:
--   The P2 M Global Theory Prod Unif fam  pr c60b73a70eb7 construction uses the P2 M Global Theory Prod Unif fam  pr c60b73a70eb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean#L353-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean#L353-L364

import Mathlib
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProdUnif
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Definitions.hex_8f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFunctional
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Theorems.hex_e3.hex_76.Thm_P2M_GlobalTheory_FamFieldPull_fam__pr_1c2fe15d99d2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_ProdUnif_fam__pr_c60b73a70eb7 {D D₁ : DegPre R} {p : D.P.A ⟶ D₁.P.A} [IsMonHom p] {q : D.X → D₁.X}
    (hc : ∀ x, D.c x ≫ p = D₁.c (q x)) (F : Type) [Field F] [Algebra (FractionRing R) F] (α : D.X) (a : Fin 4) :
    DegPre.famφ D F α a ≫ p.left = (TF (R := R) F ◁ p).left ≫ DegPre.famφ D₁ F (q α) a := by sorry

alias «GlobalTheory».«ProdUnif».«famφ_pr» := P2M_GlobalTheory_ProdUnif_fam__pr_c60b73a70eb7
