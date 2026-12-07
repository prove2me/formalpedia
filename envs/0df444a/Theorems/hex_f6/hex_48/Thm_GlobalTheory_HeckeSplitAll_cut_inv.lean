-- Prove2me | Theorems.hex_f6.hex_48.Thm_GlobalTheory_HeckeSplitAll_cut_inv
-- name    : GlobalTheory.HeckeSplitAll.cut_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:18:30.165494+00:00
-- url     : https://prove2.me/theorems/f6487ae3-4abe-5e11-80da-a88a1d42fe38
-- title:
--   Hecke Split All: cut inv
-- statement:
--   The Hecke Split All construction uses the cut inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean#L175-L176

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]

theorem GlobalTheory.HeckeSplitAll.cut_inv {ε : S} (hε : ε * ε = ε) (x : Rˣ) :
    (((cut hε x)⁻¹ : Rˣ) : R) = algebraMap S R ε * (x⁻¹ : Rˣ) + (1 - algebraMap S R ε) := by sorry
