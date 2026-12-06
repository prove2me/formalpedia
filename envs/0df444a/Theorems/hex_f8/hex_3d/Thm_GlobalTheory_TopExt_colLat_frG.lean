-- Prove2me | Theorems.hex_f8.hex_3d.Thm_GlobalTheory_TopExt_colLat_frG
-- name    : GlobalTheory.TopExt.colLat_frG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:43:59.604484+00:00
-- url     : https://prove2.me/theorems/f83ddbb1-e64f-5565-91b8-f058114e6157
-- title:
--   Top Ext: col Lat fr G
-- statement:
--   The Top Ext construction uses the col Lat fr G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridTopVertexFramePointTransportLattice.lean#L260-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridTopVertexFramePointTransportLattice.lean#L260-L298

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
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
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)

theorem GlobalTheory.TopExt.colLat_frG (d : HermitianOrthogonalExtensionData A B 1 1) (f : GL (Fin A.rank) D.host.E) (hf : cT σ f.1 * A.gram * f.1 = 1) :
    colLat (frG d f.1 hf) = d.lat (colLat f) fun _ => 1 := by sorry
