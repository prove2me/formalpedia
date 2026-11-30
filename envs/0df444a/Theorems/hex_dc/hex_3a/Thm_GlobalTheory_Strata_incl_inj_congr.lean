-- Prove2me | Theorems.hex_dc.hex_3a.Thm_GlobalTheory_Strata_incl_inj_congr
-- name    : GlobalTheory.Strata.incl_inj_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:03.254742+00:00
-- url     : https://prove2.me/theorems/dc3ac3fa-fb21-5b54-81a0-cc6df82384a9
-- title:
--   Strata: incl inj congr
-- statement:
--   The Strata construction uses the incl inj congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L69-L75

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)

theorem GlobalTheory.Strata.incl_inj_congr {s : ℕ} {A : Finset ι} {T T' : Idx ι s} (e : T.1 = T'.1) (h : T.1 ⊆ A) (h' : T'.1 ⊆ A) :
    incl I h ≫ inj I T = incl I h' ≫ inj I T' := by sorry
