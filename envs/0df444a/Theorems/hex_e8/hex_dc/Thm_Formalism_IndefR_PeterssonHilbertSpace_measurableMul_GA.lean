-- Prove2me | Theorems.hex_e8.hex_dc.Thm_Formalism_IndefR_PeterssonHilbertSpace_measurableMul_GA
-- name    : Formalism.IndefR.PeterssonHilbertSpace.measurableMul_GA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:19:31.876052+00:00
-- url     : https://prove2.me/theorems/e8dc1814-5869-42d3-8d42-3c4aa97ae09b
-- title:
--   Petersson Hilbert Space: measurable Mul GA
-- statement:
--   The Petersson Hilbert Space construction uses the measurable Mul GA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L18-L19

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_7c.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_MeasurableMulGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.PeterssonHilbertSpace.measurableMul_GA (V : HSp D) : MeasurableMul (GA D V) := by sorry
