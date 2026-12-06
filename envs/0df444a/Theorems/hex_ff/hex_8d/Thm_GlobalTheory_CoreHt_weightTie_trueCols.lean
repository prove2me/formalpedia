-- Prove2me | Theorems.hex_ff.hex_8d.Thm_GlobalTheory_CoreHt_weightTie_trueCols
-- name    : GlobalTheory.CoreHt.weightTie_trueCols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:54:26.295211+00:00
-- url     : https://prove2.me/theorems/ff8d512b-238c-5dff-8e20-1183f00c2449
-- title:
--   Core Ht: weight Tie true Cols
-- statement:
--   The Core Ht construction uses the weight Tie true Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeightTieTrueCols.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeightTieTrueCols.lean#L10-L35

import Mathlib
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
import Definitions.hex_6f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightTieRec
import Definitions.hex_fa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeightTieTrueCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.CoreHt

theorem GlobalTheory.CoreHt.weightTie_trueCols : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (h : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)) (L : SizeData₂ (I.rec7 l Z)), DelNat (I.rec7 l Z) → ∀ u : B.Word, GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.WeightTie (numDatumOfParameters (I.rec7 l Z) L) (X := B.fields) (Pr := B.primes X) B.wts (plRec (I.rec7 l Z)) u (codeRec L u) := by sorry
