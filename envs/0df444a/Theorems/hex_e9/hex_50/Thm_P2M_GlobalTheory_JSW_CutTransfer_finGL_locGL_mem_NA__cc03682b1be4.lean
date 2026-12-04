-- Prove2me | Theorems.hex_e9.hex_50.Thm_P2M_GlobalTheory_JSW_CutTransfer_finGL_locGL_mem_NA__cc03682b1be4
-- name    : P2M_GlobalTheory_JSW_CutTransfer_finGL_locGL_mem_NA__cc03682b1be4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:36.280631+00:00
-- url     : https://prove2.me/theorems/e9504900-7f76-569b-ba92-94a6f6413f39
-- title:
--   P2 M Global Theory JSW Cut Transfer fin GL loc GL mem NA  cc03682b1be4: P2 M Global Theory JSW Cut Transfer fin GL loc GL mem NA  cc03682b1be4
-- statement:
--   The P2 M Global Theory JSW Cut Transfer fin GL loc GL mem NA  cc03682b1be4 construction uses the P2 M Global Theory JSW Cut Transfer fin GL loc GL mem NA  cc03682b1be4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCutOperatorTransferAdelicWhittaker.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCutOperatorTransferAdelicWhittaker.lean#L65-L76

import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_42.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCutOperatorTransferAdelicWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.CutTransfer
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]

theorem P2M_GlobalTheory_JSW_CutTransfer_finGL_locGL_mem_NA__cc03682b1be4 (w : HeightOneSpectrum (𝓞 E)) {u : GL (Fin n) (w.adicCompletion E)}
    (hu : u ∈ GlobalTheory.SmGL.unipB (w.adicCompletion E) (Fin n)) : finGL E n (locGL E n w u) ∈ NA E n := by sorry

alias «GlobalTheory».«JSW».«CutTransfer».«finGL_locGL_mem_NA'» := P2M_GlobalTheory_JSW_CutTransfer_finGL_locGL_mem_NA__cc03682b1be4
