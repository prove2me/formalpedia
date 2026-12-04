-- Prove2me | Theorems.hex_ec.hex_21.Thm_P2M_GlobalTheory_ChainOnto_FlagModel_steps_of_is__b3f1987e9bf4
-- name    : P2M_GlobalTheory_ChainOnto_FlagModel_steps_of_is__b3f1987e9bf4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:16:49.73512+00:00
-- url     : https://prove2.me/theorems/ec210cbb-9b48-5826-983d-fa3ec35a431d
-- title:
--   P2 M Global Theory Chain Onto Flag Model steps of is  b3f1987e9bf4: P2 M Global Theory Chain Onto Flag Model steps of is  b3f1987e9bf4
-- statement:
--   The P2 M Global Theory Chain Onto Flag Model steps of is  b3f1987e9bf4 construction uses the P2 M Global Theory Chain Onto Flag Model steps of is  b3f1987e9bf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LevelLawOfPairLaw.lean#L135-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/LevelLawOfPairLaw.lean#L135-L136

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FlagModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : Com D} {s s' : PiLocalization₂ D}

theorem P2M_GlobalTheory_ChainOnto_FlagModel_steps_of_is__b3f1987e9bf4 (W : GlobalTheory.Core.Rk.Tower D) (hW : W.Is) :
    (∀ k, k + 1 < D.R.m → (stepY W k).Is (k + 1)) ∧ (stepX W).Is D.R.m := by sorry

alias «GlobalTheory».«ChainOnto».«FlagModel».«steps_of_is'» := P2M_GlobalTheory_ChainOnto_FlagModel_steps_of_is__b3f1987e9bf4
