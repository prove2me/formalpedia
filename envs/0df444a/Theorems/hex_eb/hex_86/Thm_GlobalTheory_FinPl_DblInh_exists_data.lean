-- Prove2me | Theorems.hex_eb.hex_86.Thm_GlobalTheory_FinPl_DblInh_exists_data
-- name    : GlobalTheory.FinPl.DblInh.exists_data
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:42:13.854319+00:00
-- url     : https://prove2.me/theorems/eb86e0bc-17cd-5353-9e49-782669c16ce1
-- title:
--   Dbl Inh: exists data
-- statement:
--   The Dbl Inh construction uses the exists data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsSumFrame.lean#L92-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsSumFrame.lean#L92-L107

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_68.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsSumFrame
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_6c.hex_48.Thm_GlobalTheory_Unf_Inhab_exists_data

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DblInh
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt GlobalTheory.FinPl.Model.locAt

theorem GlobalTheory.FinPl.DblInh.exists_data {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) :
    ∃ (v : Pl D) (p : Unit → SplitPt D (Fv D.host.F v)) (B : BesLev D 1) (J : JacLev D 1) (B' : BesLev D 0)
      (_ : StepBF ψ B J) (_ : StepFB ψ J B') (_ : Link B B'.L B'.ζ) (Λ : DblLat B J B')
      (a : PairDat p B.A B.V₀ (Fin B.A.rank)) (_ : MidDat p J.W₀ (Fin J.W₀.rank)) (a' : PairDat p B'.A B'.V₀ (Fin B'.A.rank)),
      0 < B.A.rank ∧ 0 < J.W₀.rank ∧ 0 < B'.A.rank ∧ IsSelfDualC _ Λ.L₀ ∧ IsSelfDualC _ Λ.M₀ ∧ IsSelfDualC _ Λ.L₁ ∧
      IsSelfDualC _ Λ.M₁ ∧ IsSelfDualC _ Λ.L₂ ∧ IsSelfDualC _ Λ.M₂ ∧ IsSumFrame B.o B.ζ (a.α ()) (a.α₀ ()) ∧
      IsSumFrame B'.o B'.ζ (a'.α ()) (a'.α₀ ()) := by sorry
