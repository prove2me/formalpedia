-- Prove2me | Theorems.hex_f5.hex_74.Thm_GlobalTheory_TypeAsm_CompatPf_fixedFrameOfWord_isotropic_eq_flag
-- name    : GlobalTheory.TypeAsm.CompatPf.fixedFrameOfWord_isotropic_eq_flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:46:45.287345+00:00
-- url     : https://prove2.me/theorems/f574fd1f-bc5c-5523-80ba-cdadea035b66
-- title:
--   Compat Pf: fixed Frame Of Word isotropic eq flag
-- statement:
--   The Compat Pf construction uses the fixed Frame Of Word isotropic eq flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermsOverRowCompatible.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermsOverRowCompatible.lean#L13-L19

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_0d.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictAll
import Definitions.hex_92.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOverRowCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CompatPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}

theorem GlobalTheory.TypeAsm.CompatPf.fixedFrameOfWord_isotropic_eq_flag : (F0 X u).X = (X.Fu u).X := by sorry
