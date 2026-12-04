-- Prove2me | Theorems.hex_e5.hex_d7.Thm_GroundTheory_Global_DirichletHecke_coe_finiteOrderEquiv_apply
-- name    : GroundTheory.Global.DirichletHecke.coe_finiteOrderEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:29.932608+00:00
-- url     : https://prove2.me/theorems/e5d7bc4e-9adf-57cf-b3d7-b13ef3ac78b3
-- title:
--   Dirichlet Hecke: coe finite Order Equiv apply
-- statement:
--   The Dirichlet Hecke construction uses the coe finite Order Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeCorrespondence.lean#L254-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeCorrespondence.lean#L254-L256

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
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

theorem GroundTheory.Global.DirichletHecke.coe_finiteOrderEquiv_apply (χ : PrimitiveDirichletCharacter) :
    (finiteOrderEquiv χ : HeckeCharacter ℚ) = heckeCharacter χ.2.1 := by sorry
