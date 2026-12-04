-- Prove2me | Theorems.hex_fb.hex_5d.Thm_GlobalTheory_Shares_Model_homRel_of_monomials
-- name    : GlobalTheory.Shares.Model.homRel_of_monomials
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:26:09.975869+00:00
-- url     : https://prove2.me/theorems/fb5d726e-ac00-520d-8ed4-59c724a957f1
-- title:
--   Model: hom Rel of monomials
-- statement:
--   The Model construction uses the hom Rel of monomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L465-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L465-L511

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up MvPolynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {K : Type} [Field K]

theorem GlobalTheory.Shares.Model.homRel_of_monomials (σ : K →+* ℂ) (X : Data E r) {m d : ℕ} (hm : 3 < m) (hd : 0 < d)
    (v : Fin 4 → Frame X.Ψ r → ℂ) (u : Fin m → Frame X.Ψ r → ℂ)
    (hu : ∀ a, ∃ e : Fin 4 → ℕ, e 0 + e 1 = d ∧ e 2 + e 3 = d ∧ ∀ x, u a x = ∏ k, v k x ^ e k) : HomRel σ X u := by sorry
