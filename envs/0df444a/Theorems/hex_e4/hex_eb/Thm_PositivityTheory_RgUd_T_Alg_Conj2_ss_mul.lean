-- Prove2me | Theorems.hex_e4.hex_eb.Thm_PositivityTheory_RgUd_T_Alg_Conj2_ss_mul
-- name    : PositivityTheory.RgUd.T.Alg.Conj2.ss_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:51:26.829967+00:00
-- url     : https://prove2.me/theorems/e4eb2155-e7d9-547f-9883-ae94a264d8e5
-- title:
--   Conj2: ss mul
-- statement:
--   The Conj2 construction uses the ss mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean#L22-L25

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Conj2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Alg.Conj2.ss_mul {a b : Matrix (Fin n) (Fin n) k} (h : Commute a b) (ha : SS a) (hb : SS b) : SS (a * b) := by sorry
