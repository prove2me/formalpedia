-- Prove2me | Theorems.hex_eb.hex_c6.Thm_P2M_GlobalTheory_Shares_eval__smul_of_isHomogeneous_23b849a12ba7
-- name    : P2M_GlobalTheory_Shares_eval__smul_of_isHomogeneous_23b849a12ba7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:41.313377+00:00
-- url     : https://prove2.me/theorems/ebc68129-2b9b-5b89-a5f0-f662566c4135
-- title:
--   P2 M Global Theory Shares eval  smul of is Homogeneous 23b849a12ba7: P2 M Global Theory Shares eval  smul of is Homogeneous 23b849a12ba7
-- statement:
--   The P2 M Global Theory Shares eval  smul of is Homogeneous 23b849a12ba7 construction uses the P2 M Global Theory Shares eval  smul of is Homogeneous 23b849a12ba7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsBoundedByGenericCombinations.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaFormsBoundedByGenericCombinations.lean#L50-L60

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperplaStatement
import Definitions.hex_64.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsBoundedByGenericCombinations
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Shares

theorem P2M_GlobalTheory_Shares_eval__smul_of_isHomogeneous_23b849a12ba7 {K : Type} [Field K] (σ : K →+* ℂ) {n d : ℕ} {Q : MvPolynomial (Fin n) K}
    (hQ : Q.IsHomogeneous d) (c : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval₂ σ (fun a => c * z a) Q = c ^ d * MvPolynomial.eval₂ σ z Q := by sorry

alias «GlobalTheory».«Shares».«eval₂_smul_of_isHomogeneous» := P2M_GlobalTheory_Shares_eval__smul_of_isHomogeneous_23b849a12ba7
