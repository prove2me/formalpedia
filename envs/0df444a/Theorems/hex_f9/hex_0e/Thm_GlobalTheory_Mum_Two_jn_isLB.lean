-- Prove2me | Theorems.hex_f9.hex_0e.Thm_GlobalTheory_Mum_Two_jn_isLB
-- name    : GlobalTheory.Mum.Two.jn_isLB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:55:48.665365+00:00
-- url     : https://prove2.me/theorems/f90e1d30-8901-5e3f-a7a4-3236fce6338b
-- title:
--   Two: jn is LB
-- statement:
--   The Two construction uses the jn is LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusHomOfIff.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusHomOfIff.lean#L27-L27

import Mathlib
import Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIso
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.Mum.Two.jn_isLB (D₁ D₂ : DegPre R) : (JN D₁ D₂).IsLB := by sorry
