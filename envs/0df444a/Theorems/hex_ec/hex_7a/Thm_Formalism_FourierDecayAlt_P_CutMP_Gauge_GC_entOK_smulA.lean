-- Prove2me | Theorems.hex_ec.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_smulA
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_smulA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:46:45.313817+00:00
-- url     : https://prove2.me/theorems/ec7ae980-d120-5b41-a905-e3e4e2dbcbc3
-- title:
--   GC: ent OK smul A
-- statement:
--   The GC construction uses the ent OK smul A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L217-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L217-L219

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_smulA (z : ℂ) {A : MA.A P (MA.DQ P)} (hA : EntOK P A) : EntOK P (z • A) := by sorry
