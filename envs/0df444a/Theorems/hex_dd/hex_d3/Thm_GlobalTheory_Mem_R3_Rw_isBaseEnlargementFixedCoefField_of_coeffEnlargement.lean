-- Prove2me | Theorems.hex_dd.hex_d3.Thm_GlobalTheory_Mem_R3_Rw_isBaseEnlargementFixedCoefField_of_coeffEnlargement
-- name    : GlobalTheory.Mem.R3.Rw.isBaseEnlargementFixedCoefField_of_coeffEnlargement
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:01:00.97928+00:00
-- url     : https://prove2.me/theorems/ddd301be-63e2-53f0-b1ab-f03dd1291cb6
-- title:
--   Rw: is Base Enlargement Fixed Coef Field of coeff Enlargement
-- statement:
--   The Rw construction uses the is Base Enlargement Fixed Coef Field of coeff Enlargement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen.lean#L18-L18

import Mathlib
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mem.R3.Rw.isBaseEnlargementFixedCoefField_of_coeffEnlargement {B B' : Base} (h : Enl B B') : Enl0 B B' := by sorry
