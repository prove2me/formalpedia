-- Prove2me | Theorems.hex_f6.hex_d7.Thm_GlobalTheory_FrameEquiv_GenMove_values_of_move
-- name    : GlobalTheory.FrameEquiv.GenMove.values_of_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:55:26.923011+00:00
-- url     : https://prove2.me/theorems/f6d7c8f5-274b-5478-8b7e-66da67e12566
-- title:
--   Gen Move: values of move
-- statement:
--   The Gen Move construction uses the values of move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HostHalfRootAddConjEqOne.lean#L76-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HostHalfRootAddConjEqOne.lean#L76-L123

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_59.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushFrame
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanThetaAnFib
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyPvNeZero
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapPhi
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnFibFrEqOfExLeftEq
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvREqOfReadsSmul
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFormReindex
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMultiplierUnitary
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.GenMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Geo.Tor.Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ]
  {r g : ℕ}

theorem GlobalTheory.FrameEquiv.GenMove.values_of_move {X' X : Data E r} (h : SameSp X' X)
    {bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X'.Λ} {idx' : Fin g ≃ X'.Ψ × Fin r}
    {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw}
    {x' : Frame X'.Ψ r} {x : Frame X.Ψ r} {y y' y₂ : FrPt Xo c ℂ} (A : AnFib X' bas' idx' e x' X'.Λ y)
    (A₂ : AnFib X bas idx e x X.Λ y₂) (ga : GL (Fin r) E) (hs' : IsSympl X' bas') (hs : IsSympl X bas)
    (hx' : x' ∈ X'.dom) (hL' : SelfD X' X'.Λ) (hun : IsUn X ga)
    (hpv : ∀ v, pv X' idx' x' v = pv X idx (castFr h.psi x') v)
    (hty : ∀ j, rowType X' (idx' j) = rowType X (idx j)) (hA : l.A = 1)
    (e1 : mapL ga X'.Λ = X.Λ) (e2 : lact ga (castFr h.psi x') = x)
    {gM gA : Dw.La →ₗ[𝓞 E] Dw.La} (hlev : levR (gM, gA) y y')
    {mk' mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hmk : IsMark l X.Λ mk) (hm' : A.Marked mk') (hm : A₂.Marked mk)
    (hc : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ X.Λ,
      (ga : Matrix (Fin r) (Fin r) E) *ᵥ mk' (gM a) = mk a + l.M • u)
    {θ θ₂ : (Fin g → ℂ) → ℂ} (hθ : A.Reads 1 y.s θ) (hθ₂ : A₂.Reads 1 y₂.s θ₂)
    (h1 : MeanOne X' bas' idx' x' X'.Λ θ) :
    ∃ t : ℂ, θ₂ = t • θ ∧ (∃ v, θ (pv X' idx' x' v) ≠ 0) ∧
      (∀ v, pv X idx x ((ga : Matrix (Fin r) (Fin r) E) *ᵥ v) = pv X' idx' x' v) ∧
      (∀ z w, hx X bas idx x z w = hx X' bas' idx' x' z w) ∧
      ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, evR Xo c f y₂ = t ^ n * evR Xo c f y' := by sorry
