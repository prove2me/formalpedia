-- Prove2me | Theorems.hex_ec.hex_3e.Thm_GlobalTheory_PolDeg_ofDeg_c
-- name    : GlobalTheory.PolDeg.ofDeg_c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:00.396295+00:00
-- url     : https://prove2.me/theorems/ec3e95ee-2d40-56ea-8025-bb15fe322ed7
-- title:
--   Pol Deg: of Deg c
-- statement:
--   The Pol Deg construction uses the of Deg c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InhabitedAndRefines.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InhabitedAndRefines.lean#L16-L16

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InhabitedAndRefines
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
open GlobalTheory GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.PolDeg.ofDeg_c (D : DegPre R) (hB : D.TauBimult) (a : D.X) : (ofDeg D hB).c a = D.c a := by sorry
