-- Prove2me | Theorems.hex_fc.hex_f0.Thm_GlobalTheory_PosDefSwap_one_sub_mul_conjTranspose_posDef
-- name    : GlobalTheory.PosDefSwap.one_sub_mul_conjTranspose_posDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:18:42.373891+00:00
-- url     : https://prove2.me/theorems/fcf030e6-eeea-58da-aeb1-fe04c4ec21b8
-- title:
--   Pos Def Swap: one sub mul conj Transpose pos Def
-- statement:
--   The Pos Def Swap construction uses the one sub mul conj Transpose pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefOneSubMulConjTransposeOfPosDefSwap.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosDefOneSubMulConjTransposeOfPosDefSwap.lean#L15-L20

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefOneSubMulConjTransposeOfPosDefSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.PosDefSwap
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.PosDefSwap.one_sub_mul_conjTranspose_posDef {p q : ℕ} (z : Matrix (Fin p) (Fin q) ℂ)
    (h : (1 - zᴴ * z).PosDef) : (1 - z * zᴴ).PosDef := by sorry
