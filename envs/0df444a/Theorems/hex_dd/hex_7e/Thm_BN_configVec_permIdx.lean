-- Prove2me | Theorems.hex_dd.hex_7e.Thm_BN_configVec_permIdx
-- name    : BN.configVec_permIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:26:44.991022+00:00
-- url     : https://prove2.me/theorems/dd7e8272-3498-5256-8e2e-0cc770534d42
-- title:
--   BN: config Vec perm Idx
-- statement:
--   The BN construction uses the config Vec perm Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L820-L829
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L820-L829

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000

theorem BN.configVec_permIdx {k p : ℕ} (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (σ : Equiv.Perm (Fin k)) (α : ConfigIdx k p) :
    configVec (s ∘ σ) (t ∘ σ) ρ x α = configVec s t ρ x (permIdx σ α) := by sorry
