-- Prove2me | Theorems.hex_f9.hex_4a.Thm_UpperTheory_ConvolutionTheory_BW_Pair_ct_lev_rat
-- name    : UpperTheory.ConvolutionTheory.BW.Pair.ct_lev_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:56:06.346753+00:00
-- url     : https://prove2.me/theorems/f94a3a39-8880-5b5d-a1ec-3357dbba6760
-- title:
--   Pair: ct lev rat
-- statement:
--   The Pair construction uses the ct lev rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/ContinuousLev.lean#L94-L100

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HeightBlockEmbeddingLe
import Definitions.hex_d7.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousConstantTerm
import Definitions.hex_b0.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ConstantTermLeviRationalLeftInvariant
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core (qht)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Pair
variable {E : Type} [Field E] [NumberField E] {r s : ℕ}

theorem UpperTheory.ConvolutionTheory.BW.Pair.ct_lev_rat {φ : AdelicGLn.AdelicGL E (r + s) → ℂ} (hφ : AutomorphicForm.IsLeftInvariant φ)
    (γ₁ : GL (Fin r) E) (γ₂ : GL (Fin s) E) (x : AdelicGLn.AdelicGL E r) (m : AdelicGLn.AdelicGL E s) :
    AutomorphicForm.constantTerm r φ (lev (Ad E) r s (AdelicGLn.diagonal E r γ₁ * x, AdelicGLn.diagonal E s γ₂ * m)) =
      AutomorphicForm.constantTerm r φ (lev (Ad E) r s (x, m)) := by sorry
