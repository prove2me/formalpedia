-- Prove2me | Theorems.hex_ed.hex_35.Thm_GlobalTheory_FinPl_contraction_all
-- name    : GlobalTheory.FinPl.contraction_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T21:08:34.221685+00:00
-- url     : https://prove2.me/theorems/ed35ad0c-f80e-5fd9-93ef-c4a58fea3bf3
-- title:
--   Fin Pl: contraction all
-- statement:
--   The Fin Pl construction uses the contraction all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLineComponentsContraction.lean#L21-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLineComponentsContraction.lean#L21-L153

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_35.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharDotProductTrivialOnTsupportNhds
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_b9.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiDoubleUnfoldingBilinear
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiUnfoldingHeisenbergExchange
import Definitions.hex_83.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHeisenbergActionLineModulationTranslatStatement
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceStdCharContinuousNontrivial
import Definitions.hex_1d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OfTensColMem
import Definitions.hex_97.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLineComponentsContraction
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
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl

theorem GlobalTheory.FinPl.contraction_all : ∀ D : D7, GlobalTheory.FinPl.Contraction D := by sorry
