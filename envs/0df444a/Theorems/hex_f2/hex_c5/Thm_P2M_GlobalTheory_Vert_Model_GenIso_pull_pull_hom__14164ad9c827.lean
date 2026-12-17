-- Prove2me | Theorems.hex_f2.hex_c5.Thm_P2M_GlobalTheory_Vert_Model_GenIso_pull_pull_hom__14164ad9c827
-- name    : P2M_GlobalTheory_Vert_Model_GenIso_pull_pull_hom__14164ad9c827
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:13:19.078694+00:00
-- url     : https://prove2.me/theorems/f2c5ff15-131a-5e32-b121-92d12257c877
-- title:
--   P2 M Global Theory Vert Model Gen Iso pull pull hom  14164ad9c827: P2 M Global Theory Vert Model Gen Iso pull pull hom  14164ad9c827
-- statement:
--   The P2 M Global Theory Vert Model Gen Iso pull pull hom  14164ad9c827 construction uses the P2 M Global Theory Vert Model Gen Iso pull pull hom  14164ad9c827 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairPullbackComposition.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairPullbackComposition.lean#L134-L142

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_e7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackComposition
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model.GenIso

theorem P2M_GlobalTheory_Vert_Model_GenIso_pull_pull_hom__14164ad9c827 {Z Z₁ Z₂ : Model O} {f : Z₁.X ⟶ Z.X} {g : Z₂.X ⟶ Z₁.X}
    (hf : f ≫ Z.str = Z₁.str) (hg : g ≫ Z₁.str = Z₂.str) (hfg : (g ≫ f) ≫ Z.str = Z₂.str)
    {E E' : Z.X.Modules} (φ : Z.GenIso E E') :
    ((φ.pull hf).pull hg).hom ≫ Z₂.genRes.map ((Scheme.Modules.pullbackComp g f).hom.app E') =
      Z₂.genRes.map ((Scheme.Modules.pullbackComp g f).hom.app E) ≫ (φ.pull hfg).hom := by sorry

alias «GlobalTheory».«Vert».«Model».«GenIso».«pull_pull_hom'» := P2M_GlobalTheory_Vert_Model_GenIso_pull_pull_hom__14164ad9c827
