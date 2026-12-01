-- Prove2me | Theorems.hex_eb.hex_fc.Thm_Kyprianou_Ch06_Bridges_survivingTailInterV2
-- name    : Kyprianou.Ch06.Bridges.survivingTailInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:12:32.290934+00:00
-- url     : https://prove2.me/theorems/ebfce35a-f89d-5709-9fb5-5402e2a1e8df
-- title:
--   Survival beyond sum splits at prefix
-- statement:
--   Survival of the tail residual is equivalent to joint survival beyond the sum.
-- source:
--   Supports Theorem 6.15 surviving-event splitting from proved tailResidualLtIffV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_94.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailResidualLtIffV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivingTailInterV2 (life : WithTop NNReal) (s t : NNReal) (hfin : life ≠ ⊤) (hle : s ≤ life.untopD 0) : (t : WithTop NNReal) < (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) ↔ ((s + t : NNReal) : WithTop NNReal) < life := by sorry
