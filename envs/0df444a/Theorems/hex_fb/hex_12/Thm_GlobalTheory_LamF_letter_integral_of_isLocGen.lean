-- Prove2me | Theorems.hex_fb.hex_12.Thm_GlobalTheory_LamF_letter_integral_of_isLocGen
-- name    : GlobalTheory.LamF.letter_integral_of_isLocGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:17:31.512704+00:00
-- url     : https://prove2.me/theorems/fb12cbf1-23f5-52b2-989d-278383528dbb
-- title:
--   Lam F: letter integral of is Loc Gen
-- statement:
--   The Lam F construction uses the letter integral of is Loc Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLetterIntegralOfLocalGenerator.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLetterIntegralOfLocalGenerator.lean#L75-L88

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_90.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsModelAtIntegralIffMemLieLat
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MemLieVectorLineIdealIffMemLieLattice
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_b5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralOfLocalGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF

theorem GlobalTheory.LamF.letter_integral_of_isLocGen : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] (H : Host E) (l : Level H) (c : Coeff l) (nΨ n' f : ℕ) (o : LamObj c nΨ n') (La : ℝ), LamObjGood o f La → ∀ L : LamLetters o, L.IsGood → ∀ (p : HeightOneSpectrum (𝓞 o.K₁)) (M : Matrix (Fin o.xB.P.g) (Fin o.xB.P.g) o.K₁), IsModelAt o.B o.xB o.φB p M → ∀ (k : Fin o.xB.P.g) (cl : o.K₁), IsLocGen p cl (L.ℓ k).I → ∀ m, p.valuation o.K₁ (Matrix.vecMul (cl • L.U k) M⁻¹ m) ≤ 1 := by sorry
