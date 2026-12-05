-- Prove2me | Theorems.hex_e3.hex_8c.Thm_GlobalTheory_TwBridge_PhiProof_refl_coords
-- name    : GlobalTheory.TwBridge.PhiProof.refl_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:44:09.625397+00:00
-- url     : https://prove2.me/theorems/e38ce00e-8330-5c8e-9022-751e180e9e18
-- title:
--   Phi Proof: refl coords
-- statement:
--   The Phi Proof construction uses the refl coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricTestFunctionsAgreeRationalPoints.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricTestFunctionsAgreeRationalPoints.lean#L171-L174

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionChainLatticeEntriesAgree
import Definitions.hex_95.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPoints
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.PhiProof
open GlobalTheory.SymBridge

theorem GlobalTheory.TwBridge.PhiProof.refl_coords {k : Type} [Field k] {ι n' : Type*} [Fintype ι] [DecidableEq ι] [Fintype n'] [DecidableEq n']
    {ι' : Type*} {c' : ℕ} (ord' : ι' ≃ n' ⊕ Fin c') (x : Matrix ι (n' ⊕ Fin c') k) (a : ι) (b : ι') :
    (LatFrame.refl k ι).coords (plainFrame ord') x a b = x a (ord' b) := by sorry
