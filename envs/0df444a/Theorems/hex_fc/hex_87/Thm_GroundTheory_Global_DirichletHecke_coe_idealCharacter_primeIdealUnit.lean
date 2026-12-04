-- Prove2me | Theorems.hex_fc.hex_87.Thm_GroundTheory_Global_DirichletHecke_coe_idealCharacter_primeIdealUnit
-- name    : GroundTheory.Global.DirichletHecke.coe_idealCharacter_primeIdealUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:09.426482+00:00
-- url     : https://prove2.me/theorems/fc87d6fc-2ea6-51d9-afd0-dce33145b528
-- title:
--   Dirichlet Hecke: coe ideal Character prime Ideal Unit
-- statement:
--   The Dirichlet Hecke construction uses the coe ideal Character prime Ideal Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L201-L207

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

theorem GroundTheory.Global.DirichletHecke.coe_idealCharacter_primeIdealUnit {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ¬ prime v ∣ N) :
    ((heckeCharacter χ).idealCharacter
      ⟨primeIdealUnit v, primeIdealUnit_mem_idealsPrimeTo (not_dvd_conductor_of_not_dvd χ hv)⟩ : ℂ) =
      χ (prime v) := by sorry
