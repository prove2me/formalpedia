-- Prove2me | Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
-- name    : P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:38:58.666477+00:00
-- url     : https://prove2.me/theorems/ef81d3dc-e0c6-5cdb-b1ba-de2c413f1cb8
-- title:
--   P2 M Global Theory Type Asm Gram Pf rd E pos  97c8621e15c0: P2 M Global Theory Type Asm Gram Pf rd E pos  97c8621e15c0
-- statement:
--   The P2 M Global Theory Type Asm Gram Pf rd E pos  97c8621e15c0 construction uses the P2 M Global Theory Type Asm Gram Pf rd E pos  97c8621e15c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointGramMinorsAgreeProof.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointGramMinorsAgreeProof.lean#L203-L205

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0 (D : D7) : 0 < D.host.rdE := by sorry

alias «GlobalTheory».«TypeAsm».«GramPf».«rdE_pos'» := P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
