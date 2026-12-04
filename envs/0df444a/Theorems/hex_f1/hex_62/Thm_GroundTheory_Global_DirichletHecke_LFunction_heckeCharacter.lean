-- Prove2me | Theorems.hex_f1.hex_62.Thm_GroundTheory_Global_DirichletHecke_LFunction_heckeCharacter
-- name    : GroundTheory.Global.DirichletHecke.LFunction_heckeCharacter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:27:35.362482+00:00
-- url     : https://prove2.me/theorems/f1622486-72a2-5ee2-9b84-00cf5d4f8b71
-- title:
--   Dirichlet Hecke: LFunction hecke Character
-- statement:
--   The Dirichlet Hecke construction uses the LFunction hecke Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L75-L78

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

theorem GroundTheory.Global.DirichletHecke.LFunction_heckeCharacter (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    (heckeCharacter χ).LFunction s = DirichletCharacter.LFunction χ s := by sorry
