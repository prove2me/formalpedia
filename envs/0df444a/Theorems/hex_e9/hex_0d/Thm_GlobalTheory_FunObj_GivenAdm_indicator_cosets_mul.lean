-- Prove2me | Theorems.hex_e9.hex_0d.Thm_GlobalTheory_FunObj_GivenAdm_indicator_cosets_mul
-- name    : GlobalTheory.FunObj.GivenAdm.indicator_cosets_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:40:26.252596+00:00
-- url     : https://prove2.me/theorems/e90d2c2d-6b14-5901-a8f9-db94dd14cfe1
-- title:
--   Given Adm: indicator cosets mul
-- statement:
--   The Given Adm construction uses the indicator cosets mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L113-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L113-L132

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem GlobalTheory.FunObj.GivenAdm.indicator_cosets_mul {ι : Type*} {p : ι → Prop} {f : ι → Matrix a b k} (hf : ∀ y, IntM (f y)) {c : kˣ}
    {g : GL a k} {h : GL b k} (hg : g ∈ glLatCong c (SplitFlip.stdLat k a)) (hh : h ∈ glLatCong c (SplitFlip.stdLat k b)) (x : Matrix a b k) :
    Set.indicator {x | ∃ y, p y ∧ x - f y ∈ matLat a (c • SplitFlip.stdLat k b)} (1 : Matrix a b k → ℂ) (g.val * x * h.val) =
      Set.indicator {x | ∃ y, p y ∧ x - f y ∈ matLat a (c • SplitFlip.stdLat k b)} 1 x := by sorry
