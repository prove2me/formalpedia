-- Prove2me | Theorems.hex_dc.hex_8e.Thm_GroundTheory_Global_DirichletHecke_continuous_localComponent
-- name    : GroundTheory.Global.DirichletHecke.continuous_localComponent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:07.532821+00:00
-- url     : https://prove2.me/theorems/dc8e523e-c946-5150-b6fb-a03acd630f15
-- title:
--   Dirichlet Hecke: continuous local Component
-- statement:
--   The Dirichlet Hecke construction uses the continuous local Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L169-L171

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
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
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.continuous_localComponent (v : HeightOneSpectrum (𝓞 ℚ)) :
    Continuous ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) := by sorry
