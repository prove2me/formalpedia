-- Prove2me | Theorems.hex_ec.hex_1a.Thm_GlobalTheory_FlagPairExists_cls_div_pairPull
-- name    : GlobalTheory.FlagPairExists.cls_div_pairPull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:42:59.782034+00:00
-- url     : https://prove2.me/theorems/ec1a4f9e-3712-585e-a32f-1532c4148d9c
-- title:
--   Flag Pair Exists: cls div pair Pull
-- statement:
--   The Flag Pair Exists construction uses the cls div pair Pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairPullDivisorClass.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairPullDivisorClass.lean#L13-L15

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_9a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullDivisorClass
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_10.hex_25.Thm_GlobalTheory_Vert_FlagPairPull_cls_div_pairPull
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false

theorem GlobalTheory.FlagPairExists.cls_div_pairPull : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Z Z₁ : GlobalTheory.Vert.Model O) (f : Z₁.X ⟶ Z.X) (hf : f ≫ Z.str = Z₁.str) (E E' : Z.X.Modules) (φ : Z.GenIso E E') (N : ℕ) (P : GlobalTheory.Vert.Model.FlagPair φ N) (i : Fin N), ((GlobalTheory.FlagPairExists.pairPull hf P).div i).cls = GlobalTheory.Vert.Model.vPull hf ((P.div i).cls) := by sorry
