-- Prove2me | Theorems.hex_ff.hex_9b.Thm_P2M_GlobalTheory_HermTransport_reGL_refl_apply__439cd2210f0c
-- name    : P2M_GlobalTheory_HermTransport_reGL_refl_apply__439cd2210f0c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:52:54.392328+00:00
-- url     : https://prove2.me/theorems/ff9b7c99-fe22-531e-ba73-80d9205c3122
-- title:
--   P2 M Global Theory Herm Transport re GL refl apply  439cd2210f0c: P2 M Global Theory Herm Transport re GL refl apply  439cd2210f0c
-- statement:
--   The P2 M Global Theory Herm Transport re GL refl apply  439cd2210f0c construction uses the P2 M Global Theory Herm Transport re GL refl apply  439cd2210f0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianClassConditionOfChartClasses.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianClassConditionOfChartClasses.lean#L15-L17

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_65.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianClassConditionOfChartClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open scoped TensorProduct

theorem P2M_GlobalTheory_HermTransport_reGL_refl_apply__439cd2210f0c {n : ℕ} (R : Type) [CommRing R] (g : GL (Fin n) R) : reGL rfl R g = g := by sorry

alias «GlobalTheory».«HermTransport».«reGL_refl_apply'» := P2M_GlobalTheory_HermTransport_reGL_refl_apply__439cd2210f0c
