-- Prove2me | Theorems.hex_f4.hex_0f.Thm_UpperTheory_TNZ_Grp_jacProd_of
-- name    : UpperTheory.TNZ.Grp.jacProd_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:15:59.569175+00:00
-- url     : https://prove2.me/theorems/f40f29ed-cc33-56db-824b-5321847c8692
-- title:
--   Grp: jac Prod of
-- statement:
--   The Grp construction uses the jac Prod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/NeedCProps.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/NeedCProps.lean#L19-L27

import Definitions.hex_f3.hex_32.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacNeZero
import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
import Definitions.hex_a7.hex_ff.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NeedCProps
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.jacProd_of (hjF : G.JacquetModuleFiniteProp) (hsub : G.SubquotientProp) (hten : G.TensorProductProp) (hsupp : G.SupportOfProductProp) :
    G.JacquetProductProp := by sorry
