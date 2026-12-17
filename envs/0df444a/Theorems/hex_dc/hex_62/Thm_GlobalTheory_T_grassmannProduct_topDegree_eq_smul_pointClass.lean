-- Prove2me | Theorems.hex_dc.hex_62.Thm_GlobalTheory_T_grassmannProduct_topDegree_eq_smul_pointClass
-- name    : GlobalTheory.T.grassmannProduct_topDegree_eq_smul_pointClass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:49:56.643238+00:00
-- url     : https://prove2.me/theorems/dc6252b0-53cb-53e3-98c1-6c4093a4524b
-- title:
--   T: grassmann Product top Degree eq smul point Class
-- statement:
--   The T construction uses the grassmann Product top Degree eq smul point Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClassStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannProductTopDegreeEqSmulPointClassStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClass
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.grassmannProduct_topDegree_eq_smul_pointClass : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Q : MvPolynomial ((E →+* ℂ) × ℕ) ℝ), IsWeightedHomogeneous Prod.snd Q (Fintype.card (GlobalTheory.AllWt.Psi H) * (Dw.p * Dw.q)) → ∃ c : ℝ, Q - C c * pointPoly H Dw ∈ relIdeal H Dw := by sorry
