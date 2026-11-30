-- Prove2me | Theorems.hex_e6.hex_62.Thm_SensitivityBaselineLossNumeric_phase0_mcert_3_8
-- name    : SensitivityBaselineLossNumeric.phase0_mcert_3_8
-- status  : Proved
-- author  : @yousofy
-- created : 2026-11-24T15:45:57.544294+00:00
-- url     : https://prove2.me/theorems/e6629653-4a45-4bcc-bc35-e875c7e57319
-- title:
--   Unary baseline loss certificate at ranks $(3,8)$
-- statement:
--   Fix ranks $(i,j)=(3,8)$ in the twelve-rank unary Paley recipe $r_0$. Let $v$ be the checkpoint input profile, $w$ its first recorded image, and $D_{i,j}$ the stored table of integer dual certificates. A state $s=(a,b,f_i,f_j)$ is admissible when its heights, failure counts, and both acceptance tests satisfy the recipe's finite state conditions; the branch $b_0\in\{0,1\}$ obeys the prescribed top-rank restriction. Then
--
--   $$\forall(s,b_0)\in\mathcal{A}_{3,8},\quad V_{3,8}\bigl(s,b_0;D_{3,8}(\operatorname{key}(s,b_0))\bigr).$$
--
--   Here $V_{i,j}$ is dual validity: the denominator is positive, the extra-demand coefficient is nonpositive, every allowed guard column has a valid height cutoff and is dominated by the dual weights, and the resulting total weighted cost is at most the output loss bound $M_w(i,j)$. This supplies the numerical certificate required by the generic baseline-loss bound at these two ranks.
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; task source lean/Solutions/BaselineLossChecks/Phase0M03_08.lean lines 62–63; SHA256 cac10a712e37f43a5a596ee41d0de12761ae45e5032b27f4c4df58ffdbcac5b2; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

import Definitions.hex_f5.hex_6e.Def_Sensitivity214439_Phase0_Solutions_BaselineLossChecks_Phase0M03_08
import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Range

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


open SensitivityBaselineLossNumeric
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

theorem SensitivityBaselineLossNumeric.phase0_mcert_3_8 : Certified phase0 input0 output0 3 8 phase0_mdual_3_8 := by sorry
