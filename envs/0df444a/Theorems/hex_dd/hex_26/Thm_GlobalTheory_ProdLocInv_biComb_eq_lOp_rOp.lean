-- Prove2me | Theorems.hex_dd.hex_26.Thm_GlobalTheory_ProdLocInv_biComb_eq_lOp_rOp
-- name    : GlobalTheory.ProdLocInv.biComb_eq_lOp_rOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:29:08.882898+00:00
-- url     : https://prove2.me/theorems/dd2656d0-8b87-59b2-a09e-689421d6341b
-- title:
--   Prod Loc Inv: bi Comb eq l Op r Op
-- statement:
--   The Prod Loc Inv construction uses the bi Comb eq l Op r Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BiCombEqLOpROp.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BiCombEqLOpROp.lean#L22-L23

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDat
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_b2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiCombEqLOpROp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
noncomputable section
open GlobalTheory GlobalTheory.ProdLocInv
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (A S A' : HSp D)

theorem GlobalTheory.ProdLocInv.biComb_eq_lOp_rOp (c : WO A S →₀ ℂ) (c' : WO S A' →₀ ℂ) (C : WO A S → WO S A' → ℂ) :
    biComb ψ A S A' c c' C = lOp ψ A S A' c (rOp ψ A S A' c' C) := by sorry
