-- Prove2me | Theorems.hex_e3.hex_2d.Thm_GlobalTheory_WeilVacMove_hasDerivAt_exp_mul
-- name    : GlobalTheory.WeilVacMove.hasDerivAt_exp_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:56.407166+00:00
-- url     : https://prove2.me/theorems/e32d223c-65c9-5c8b-951f-984a3a304a1d
-- title:
--   Weil Vac Move: has Deriv At exp mul
-- statement:
--   The Weil Vac Move construction uses the has Deriv At exp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasDerivAtZeroAndIsTheta.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasDerivAtZeroAndIsTheta.lean#L23-L39

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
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
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {G R : Type} [AddCommGroup G] [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem GlobalTheory.WeilVacMove.hasDerivAt_exp_mul (ι : R →+ G) (c : ℂ) (f : G → ℂ) (hf : Sm ι f) (u : R) (w : G) :
    HasDerivAt (fun t : ℝ => Complex.exp (t * c) * f (w + ι (t • u)))
      (c * f w + fderiv ℝ (fun x : R => f (w + ι x)) 0 u) 0 := by sorry
