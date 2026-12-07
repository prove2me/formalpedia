-- Prove2me | Theorems.hex_f4.hex_e1.Thm_PositivityTheory_Rg_Sw_Glob_GenInfH_mat_nBarEl
-- name    : PositivityTheory.Rg.Sw.Glob.GenInfH.mat_nBarEl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:48:03.675716+00:00
-- url     : https://prove2.me/theorems/f4e11305-5c55-54cf-a3a3-8a0b91c67283
-- title:
--   Gen Inf H: mat n Bar El
-- statement:
--   The Gen Inf H construction uses the mat n Bar El property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenInf.lean#L114-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenInf.lean#L114-L114

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Definitions.hex_eb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenInf
import Theorems.hex_4e.hex_55.Thm_GlobalTheory_Member_Arch_mat_ext
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenInfH
open PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.PlaceFactsH
open Formalism.IndefR.Eqv (psiT glueA splitInv psiT_glueA finPart_glueA ae_ext' mat_ext)
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GenInfH.mat_nBarEl (c : Matrix (Fin n) (Fin n) (AE D)) (hc) : mat (nBarEl c hc) = blk4 1 0 c 1 := by sorry
