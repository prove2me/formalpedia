-- Prove2me | Theorems.hex_f3.hex_f1.Thm_GlobalTheory_ArchFinSplit_pr_sub_one
-- name    : GlobalTheory.ArchFinSplit.pr_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:32.61404+00:00
-- url     : https://prove2.me/theorems/f3f18f0a-b4f8-5260-b76b-0a39b1e25fcb
-- title:
--   Arch Fin Split: pr sub one
-- statement:
--   The Arch Fin Split construction uses the pr sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicUnitaryFiniteInfiniteSplit.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicUnitaryFiniteInfiniteSplit.lean#L26-L27

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchFinSplit
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ArchFinSplit.pr_sub_one (e : A) (M : Matrix ι ι R) : pr e M - 1 = e • (M - 1) := by sorry
