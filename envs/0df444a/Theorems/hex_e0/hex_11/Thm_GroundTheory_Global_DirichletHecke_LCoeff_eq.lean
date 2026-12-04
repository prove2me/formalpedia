-- Prove2me | Theorems.hex_e0.hex_11.Thm_GroundTheory_Global_DirichletHecke_LCoeff_eq
-- name    : GroundTheory.Global.DirichletHecke.LCoeff_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:06.012688+00:00
-- url     : https://prove2.me/theorems/e01183b5-bd50-5b86-ae84-f5988f9616e9
-- title:
--   Dirichlet Hecke: LCoeff eq
-- statement:
--   The Dirichlet Hecke construction uses the LCoeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L69-L73

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.LCoeff_eq (hχ : χ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) : (heckeCharacter χ).LCoeff n = χ n := by sorry
