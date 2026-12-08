-- Prove2me | Theorems.hex_e4.hex_5f.Thm_GlobalTheory_FrameCont_continuous_mt
-- name    : GlobalTheory.FrameCont.continuous_mt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:06:41.609541+00:00
-- url     : https://prove2.me/theorems/e45f759c-2706-55d7-ba29-a84920440cec
-- title:
--   Frame Cont: continuous mt
-- statement:
--   The Frame Cont construction uses the continuous mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousSplitPlaceHermitianFrameGLEmbedding.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousSplitPlaceHermitianFrameGLEmbedding.lean#L97-L104

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_11.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameTransport_InstIsModTopTens
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FrameCont
open Matrix
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.FrameCont.continuous_mt (β : Frame p S n) : Continuous fun g : GL n k => mt S (β.gl g) := by sorry
