-- Prove2me | Theorems.hex_fa.hex_94.Thm_P2M_GlobalTheory_CompHt_IndepPoint_al__tateIso_c752e5e9c62e
-- name    : P2M_GlobalTheory_CompHt_IndepPoint_al__tateIso_c752e5e9c62e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:45:11.093078+00:00
-- url     : https://prove2.me/theorems/fa94c4e3-3737-5320-a127-e7bec85e765b
-- title:
--   P2 M Global Theory Comp Ht Indep Point al  tate Iso c752e5e9c62e: P2 M Global Theory Comp Ht Indep Point al  tate Iso c752e5e9c62e
-- statement:
--   The P2 M Global Theory Comp Ht Indep Point al  tate Iso c752e5e9c62e construction uses the P2 M Global Theory Comp Ht Indep Point al  tate Iso c752e5e9c62e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L85-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L85-L102

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
open GlobalTheory.KernelNoTorsion
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.IndepPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] {P P' : Point p v O Λ}
variable [IsAlgClosed C] [CharZero C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O]

theorem P2M_GlobalTheory_CompHt_IndepPoint_al__tateIso_c752e5e9c62e (α : P.A.A ≅ P'.A.A) [IsMonHom α.hom] (hL : LBIso P.A.L (P'.A.L.pull α.hom.left))
    (g : P.G ⟶ P'.G) (hg : IsMonHom g) (hgen : α.hom.left ≫ P'.gen = P.gen ≫ g.left)
    {x : LieG P.Gt} {x' : LieG P'.Gt} {y : specO O (DualNumber O) ⟶ P.G} (hx : Corr P x.1 y)
    (hx' : Corr P' x'.1 (y ≫ g)) (t : P.T) : (P'.al₀ (tateIso p α t)).1 x' = (P.al₀ t).1 x := by sorry

alias «GlobalTheory».«CompHt».«IndepPoint».«al₀_tateIso» := P2M_GlobalTheory_CompHt_IndepPoint_al__tateIso_c752e5e9c62e
