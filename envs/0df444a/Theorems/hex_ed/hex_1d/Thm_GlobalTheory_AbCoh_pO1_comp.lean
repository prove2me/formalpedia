-- Prove2me | Theorems.hex_ed.hex_1d.Thm_GlobalTheory_AbCoh_pO1_comp
-- name    : GlobalTheory.AbCoh.pO1_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:57:06.787088+00:00
-- url     : https://prove2.me/theorems/ed1d4964-7abc-504e-8b7f-36bd3540cd38
-- title:
--   Ab Coh: p O1 comp
-- statement:
--   The Ab Coh construction uses the p O1 comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupSelfZeroAbelianH1.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupSelfZeroAbelianH1.lean#L17-L20

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupIdStatement
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1Vanish
import Definitions.hex_04.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxesVanishingNoetherianAbelianStatement
import Definitions.hex_3c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeNoPrimitiveO2Statement
import Definitions.hex_8e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupSelfZeroAbelianH1
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_AbCoh_Axes_pO1_comp
import Theorems.hex_1e.hex_f8.Thm_GlobalTheory_AbCoh_PrimLift_pO1_comp
import Theorems.hex_2f.hex_20.Thm_GlobalTheory_AbCoh_StepPrim_pO1_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.pO1_comp {R : Type} [CommRing R] {Z Y A : Over (Sp R)} (i : Z ⟶ Y) (f : Y ⟶ A) (x : HO1 A.hom) :
    pO1 i (pO1 f x) = pO1 (i ≫ f) x := by sorry
