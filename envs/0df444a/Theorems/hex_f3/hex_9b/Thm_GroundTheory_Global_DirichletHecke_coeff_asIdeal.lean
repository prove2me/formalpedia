-- Prove2me | Theorems.hex_f3.hex_9b.Thm_GroundTheory_Global_DirichletHecke_coeff_asIdeal
-- name    : GroundTheory.Global.DirichletHecke.coeff_asIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:26:01.849404+00:00
-- url     : https://prove2.me/theorems/f39b2fb2-b0d9-5aca-84b5-a77d11832970
-- title:
--   Dirichlet Hecke: coeff as Ideal
-- statement:
--   The Dirichlet Hecke construction uses the coeff as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L43-L51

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

theorem GroundTheory.Global.DirichletHecke.coeff_asIdeal (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (heckeCharacter χ).coeff v.asIdeal = χ (prime v) := by sorry
