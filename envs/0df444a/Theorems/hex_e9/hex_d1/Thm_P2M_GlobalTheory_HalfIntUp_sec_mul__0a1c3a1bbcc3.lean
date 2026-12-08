-- Prove2me | Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_HalfIntUp_sec_mul__0a1c3a1bbcc3
-- name    : P2M_GlobalTheory_HalfIntUp_sec_mul__0a1c3a1bbcc3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:41:56.395317+00:00
-- url     : https://prove2.me/theorems/e9d1d3c0-9029-5f0e-b629-71e77d2e60a1
-- title:
--   P2 M Global Theory Half Int Up sec mul  0a1c3a1bbcc3: P2 M Global Theory Half Int Up sec mul  0a1c3a1bbcc3
-- statement:
--   The P2 M Global Theory Half Int Up sec mul  0a1c3a1bbcc3 construction uses the P2 M Global Theory Half Int Up sec mul  0a1c3a1bbcc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralMatrixUpImageCompletedHomLattice.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralMatrixUpImageCompletedHomLattice.lean#L15-L21

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverseStatement
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_f8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralMatrixUpImageCompletedHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIntUp

theorem P2M_GlobalTheory_HalfIntUp_sec_mul__0a1c3a1bbcc3 {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (q : GlobalTheory.FinPl.SplitPt D k) (a b : k) : q.sec (a * b) = q.sec a * q.sec b := by sorry

alias «GlobalTheory».«HalfIntUp».«sec_mul'» := P2M_GlobalTheory_HalfIntUp_sec_mul__0a1c3a1bbcc3
