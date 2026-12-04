-- Prove2me | Theorems.hex_f3.hex_df.Thm_GlobalTheory_LamT_FieldPoly_evR_frChg_mul_triangular
-- name    : GlobalTheory.LamT.FieldPoly.evR_frChg_mul_triangular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:17:24.846005+00:00
-- url     : https://prove2.me/theorems/f3dfeaa8-856b-5438-bc35-8e341a8dd0aa
-- title:
--   Field Poly: ev R fr Chg mul triangular
-- statement:
--   The Field Poly construction uses the ev R fr Chg mul triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsEqProdBlockDetPolyPowMul.lean#L157-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsEqProdBlockDetPolyPowMul.lean#L157-L179

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndComp
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_32.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DetDvdEquivariantFramePolynomial
import Definitions.hex_e9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ChartCoverFOfSecBaseChange
import Definitions.hex_34.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqProdBlockDetPolyPowMul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT GlobalTheory.LamT.FieldPoly

theorem GlobalTheory.LamT.FieldPoly.evR_frChg_mul_triangular (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [Algebra c.F K] (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ)
    (F : Rul Xo c) (hF : F ∈ sec Xo c a n) (z z' : FrPt Xo c K)
    (T : ∀ b : E →+* ℂ, Matrix (Fin (Dw.mult b)) (Fin (Dw.mult b)) K) (hT : ∀ b, (T b).BlockTriangular id)
    (hd : ∀ b, (T b).det ≠ 0) (h : FrChg (fun b => (T b).transpose) 1 z z') :
    evR Xo c F z' = (∏ b, ∏ i, T b i i ^ a (b, i)) * evR Xo c F z := by sorry
