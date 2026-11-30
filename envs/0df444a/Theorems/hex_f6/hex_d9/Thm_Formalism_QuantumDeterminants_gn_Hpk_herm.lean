-- Prove2me | Theorems.hex_f6.hex_d9.Thm_Formalism_QuantumDeterminants_gn_Hpk_herm
-- name    : Formalism.QuantumDeterminants.gn_Hpk_herm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T10:18:40.060825+00:00
-- url     : https://prove2.me/theorems/f6d9b6bc-6df5-4653-b691-00318813a491
-- title:
--   Quantum Determinants: gn Hpk herm
-- statement:
--   The Quantum Determinants construction uses the gn Hpk herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/GNonneg.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/GNonneg.lean#L153-L156

import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.QuantumDeterminants

theorem Formalism.QuantumDeterminants.gn_Hpk_herm (k r : ℕ) : (Hpk k r).IsHermitian := by sorry
