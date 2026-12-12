-- Prove2me | Theorems.hex_e7.hex_5f.Thm_GlobalTheory_CuspEmb_mul_pb_mem_cusp
-- name    : GlobalTheory.CuspEmb.mul_pb_mem_cusp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:01:59.605718+00:00
-- url     : https://prove2.me/theorems/e75f6b36-fe7e-5cbf-b829-dd0dc59ef563
-- title:
--   Cusp Emb: mul pb mem cusp
-- statement:
--   The Cusp Emb construction uses the mul pb mem cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsEmbedRegularRepresentationCopie.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsEmbedRegularRepresentationCopie.lean#L56-L68

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfGroupDetermStatement
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_ee.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsPullMemStatement
import Definitions.hex_30.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsMulMemAddWeightStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariantStatement
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocyclePullbackRepresentationStatement
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCHolInvariantMemNonZeroDivisorsStatement
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPullbackPolynomialRightActionOfCocycleStatement
import Definitions.hex_b6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsEmbedRegularRepresentationCopie
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.CuspEmb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U] [MulAction U C]

theorem GlobalTheory.CuspEmb.mul_pb_mem_cusp (M : TwoLevels E r U C) (ka mu : Wt M.Ψ r) (u0 : C → Frame M.Ψ r → ℂ) (hu0 : u0 ∈ M.SS mu)
    (k h : U) {f : C → M.dom → ℂ} (hf : f ∈ M.cusp ka) :
    f * pb M k (M.res u0) * pb M h (M.res u0) ∈ M.cusp (ka + 2 • mu) := by sorry
