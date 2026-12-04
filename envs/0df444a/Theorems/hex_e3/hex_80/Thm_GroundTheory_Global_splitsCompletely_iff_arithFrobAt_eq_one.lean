-- Prove2me | Theorems.hex_e3.hex_80.Thm_GroundTheory_Global_splitsCompletely_iff_arithFrobAt_eq_one
-- name    : GroundTheory.Global.splitsCompletely_iff_arithFrobAt_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:54.534946+00:00
-- url     : https://prove2.me/theorems/e3803528-30d1-56b0-ac29-85ebb65270b1
-- title:
--   Global: splits Completely iff arith Frob At eq one
-- statement:
--   The Global construction uses the splits Completely iff arith Frob At eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L193-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassFieldLocal.lean#L193-L212

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.splitsCompletely_iff_arithFrobAt_eq_one
    (h : unitFiltrationUnits (v.adicCompletion K) 0 ≤ (localSymbol L v).ker)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    SplitsCompletely L v ↔ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = 1 := by sorry
