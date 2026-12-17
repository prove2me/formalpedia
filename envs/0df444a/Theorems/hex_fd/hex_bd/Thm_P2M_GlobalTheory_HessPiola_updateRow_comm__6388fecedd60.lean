-- Prove2me | Theorems.hex_fd.hex_bd.Thm_P2M_GlobalTheory_HessPiola_updateRow_comm__6388fecedd60
-- name    : P2M_GlobalTheory_HessPiola_updateRow_comm__6388fecedd60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:57:49.999822+00:00
-- url     : https://prove2.me/theorems/fdbda243-b716-5502-a7f4-01c386df06c5
-- title:
--   P2 M Global Theory Hess Piola update Row comm  6388fecedd60: P2 M Global Theory Hess Piola update Row comm  6388fecedd60
-- statement:
--   The P2 M Global Theory Hess Piola update Row comm  6388fecedd60 construction uses the P2 M Global Theory Hess Piola update Row comm  6388fecedd60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHessianAdjugateDivergenceFree.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHessianAdjugateDivergenceFree.lean#L54-L58

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_ed.hex_22.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_MacofFderivApplyContDiffOn
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianAdjugateDivergenceFree
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.HessPiola

theorem P2M_GlobalTheory_HessPiola_updateRow_comm__6388fecedd60 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {i j : Fin n} (h : i ≠ j)
    (e c : Fin n → ℂ) : (M.updateRow i e).updateRow j c = (M.updateRow j c).updateRow i e := by sorry

alias «GlobalTheory».«HessPiola».«updateRow_comm'» := P2M_GlobalTheory_HessPiola_updateRow_comm__6388fecedd60
