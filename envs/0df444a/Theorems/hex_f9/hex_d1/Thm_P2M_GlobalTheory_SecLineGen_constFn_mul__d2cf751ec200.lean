-- Prove2me | Theorems.hex_f9.hex_d1.Thm_P2M_GlobalTheory_SecLineGen_constFn_mul__d2cf751ec200
-- name    : P2M_GlobalTheory_SecLineGen_constFn_mul__d2cf751ec200
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:41:11.19014+00:00
-- url     : https://prove2.me/theorems/f9d1f659-9eb3-4846-9f50-9dafc94d042d
-- title:
--   P2 M Global Theory Sec Line Gen const Fn mul  d2cf751ec200: P2 M Global Theory Sec Line Gen const Fn mul  d2cf751ec200
-- statement:
--   The P2 M Global Theory Sec Line Gen const Fn mul  d2cf751ec200 construction uses the P2 M Global Theory Sec Line Gen const Fn mul  d2cf751ec200 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/SecGeneratesOfNeZeroOnClosedFibre.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/SecGeneratesOfNeZeroOnClosedFibre.lean#L13-L20

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_a2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SecGeneratesOfNeZeroOnClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.SecLineGen

theorem P2M_GlobalTheory_SecLineGen_constFn_mul__d2cf751ec200 {V : Type} [CommRing V] {X : Scheme.{0}} (π : X ⟶ Sp V) (U : X.Opens)
    (a b : V) : constFn π U (a * b) = constFn π U a * constFn π U b := by sorry

alias «GlobalTheory».«SecLineGen».«constFn_mul'» := P2M_GlobalTheory_SecLineGen_constFn_mul__d2cf751ec200
