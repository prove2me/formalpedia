-- Prove2me | Theorems.hex_e2.hex_a3.Thm_LateralTheory_E_t_E2Cut_IT_qc
-- name    : LateralTheory.E.t_E2Cut.IT.qc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:57.902318+00:00
-- url     : https://prove2.me/theorems/e2a3d298-0269-5f3e-973a-7c0b583dc7a1
-- title:
--   IT: qc
-- statement:
--   The IT construction uses the qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L145-L152

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.IT.qc {X S : Scheme.{0}} {p : X ⟶ S} (h : IT p) : QuasiCompact p ∧ QuasiSeparated p := by sorry
