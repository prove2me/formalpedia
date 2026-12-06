-- Prove2me | Theorems.hex_ed.hex_59.Thm_P2M_GlobalTheory_TautFlag_g_adapt__quot_ebd82f40cfbf
-- name    : P2M_GlobalTheory_TautFlag_g_adapt__quot_ebd82f40cfbf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:10:44.477114+00:00
-- url     : https://prove2.me/theorems/ed596a22-b0c3-504a-9beb-4feeb72be25f
-- title:
--   P2 M Global Theory Taut Flag g adapt  quot ebd82f40cfbf: P2 M Global Theory Taut Flag g adapt  quot ebd82f40cfbf
-- statement:
--   The P2 M Global Theory Taut Flag g adapt  quot ebd82f40cfbf construction uses the P2 M Global Theory Taut Flag g adapt  quot ebd82f40cfbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean#L46-L48

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Points
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TautFlag

theorem P2M_GlobalTheory_TautFlag_g_adapt__quot_ebd82f40cfbf (j j' : Fin 2) :
    (VB.det (flag.gr 1) 1).g (adapt₁ j).quot (adapt₁ j').quot = (O1 ℤ 1).g j j' := by sorry

alias «GlobalTheory».«TautFlag».«g_adapt₁_quot» := P2M_GlobalTheory_TautFlag_g_adapt__quot_ebd82f40cfbf
