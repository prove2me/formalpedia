-- Prove2me | Theorems.hex_ea.hex_66.Thm_GlobalTheory_CompanionTheory_CtS_absHalf_blockDet_value
-- name    : GlobalTheory.CompanionTheory.CtS.absHalf_blockDet_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:26:20.468782+00:00
-- url     : https://prove2.me/theorems/ea66d850-4413-5785-ab2f-d8fdff357c37
-- title:
--   Ct S: abs Half block Det value
-- statement:
--   The Ct S construction uses the abs Half block Det value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusHalfBlockValue.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusHalfBlockValue.lean#L27-L54

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_0f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagTMemIwGL
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Definitions.hex_0f.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfBlockValue
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS

theorem GlobalTheory.CompanionTheory.CtS.absHalf_blockDet_value : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w : Pl E) (i j : ℕ) (m : GLw a w × GLw b w), ordL m.1.val.det = (i : ℤ) → ordL m.2.val.det = (j : ℤ) → absHalf w (m.1.val.det ^ b / m.2.val.det ^ a) = (qV E w : ℂ) ^ (-((i : ℂ) * b - (j : ℂ) * a) / 2) := by sorry
