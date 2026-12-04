-- Prove2me | Theorems.hex_ff.hex_f1.Thm_GroundTheory_Global_DirichletHecke_mem_units_of_norm_padicRingEquiv_eq_one
-- name    : GroundTheory.Global.DirichletHecke.mem_units_of_norm_padicRingEquiv_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:23.906216+00:00
-- url     : https://prove2.me/theorems/fff14d20-001c-5049-9b5b-ed07575c3e8e
-- title:
--   Dirichlet Hecke: mem units of norm padic Ring Equiv eq one
-- statement:
--   The Dirichlet Hecke construction uses the mem units of norm padic Ring Equiv eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L96-L102

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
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
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.mem_units_of_norm_padicRingEquiv_eq_one {v : HeightOneSpectrum (𝓞 ℚ)} {a : (v.adicCompletion ℚ)ˣ}
    (ha : ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1) :
    a ∈ (Submonoid.ofClass (v.adicCompletionIntegers ℚ)).units := by sorry
