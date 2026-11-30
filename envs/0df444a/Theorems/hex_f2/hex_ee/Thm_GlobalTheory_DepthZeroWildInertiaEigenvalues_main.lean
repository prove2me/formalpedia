-- Prove2me | Theorems.hex_f2.hex_ee.Thm_GlobalTheory_DepthZeroWildInertiaEigenvalues_main
-- name    : GlobalTheory.DepthZeroWildInertiaEigenvalues.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:15.487061+00:00
-- url     : https://prove2.me/theorems/f2eedba1-f568-5b3b-9af2-5fae58ae7a02
-- title:
--   Depth Zero Wild Inertia Eigenvalues: main
-- statement:
--   The Depth Zero Wild Inertia Eigenvalues construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsTerAlt.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsTerAlt.lean#L14-L55

import Mathlib
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_59.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerAlt
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.DepthZeroWildInertiaEigenvalues
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.PRep ValuativeRel

theorem GlobalTheory.DepthZeroWildInertiaEigenvalues.main : GlobalTheory.Published.DepthZeroWild := by sorry
