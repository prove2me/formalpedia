-- Prove2me | Theorems.hex_f3.hex_be.Thm_GlobalTheory_Poinc_stalkMap_spMap_finite
-- name    : GlobalTheory.Poinc.stalkMap_spMap_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:22:58.582273+00:00
-- url     : https://prove2.me/theorems/f3be0b71-e6e1-58b9-8673-e7b3f91c1094
-- title:
--   Poinc: stalk Map sp Map finite
-- statement:
--   The Poinc construction uses the stalk Map sp Map finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalisationModelFiniteExtension.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalisationModelFiniteExtension.lean#L28-L46

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelNormalisationDedekind
import Definitions.hex_d0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationModelFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.stalkMap_spMap_finite {K L : Type} [Field K] [Field L] (φ : K →+* L) (hφ : φ.Finite) (y : Sp L) :
    ((spMap φ).stalkMap y).hom.Finite := by sorry
