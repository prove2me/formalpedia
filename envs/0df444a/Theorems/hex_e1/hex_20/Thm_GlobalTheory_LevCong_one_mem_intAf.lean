-- Prove2me | Theorems.hex_e1.hex_20.Thm_GlobalTheory_LevCong_one_mem_intAf
-- name    : GlobalTheory.LevCong.one_mem_intAf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:31:28.36451+00:00
-- url     : https://prove2.me/theorems/e120deab-3801-5c9b-8bc0-27f26a39f177
-- title:
--   Lev Cong: one mem int Af
-- statement:
--   The Lev Cong construction uses the one mem int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeTransportCongruenceOfFrameVectors.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeTransportCongruenceOfFrameVectors.lean#L16-L19

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_06.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeTransportCongruenceOfFrameVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevCong
variable {D : D7}

theorem GlobalTheory.LevCong.one_mem_intAf : (1 : Af D.host.F) ∈ intAf D.host.F := by sorry
