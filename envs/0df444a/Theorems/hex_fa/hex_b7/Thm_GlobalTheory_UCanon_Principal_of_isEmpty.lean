-- Prove2me | Theorems.hex_fa.hex_b7.Thm_GlobalTheory_UCanon_Principal_of_isEmpty
-- name    : GlobalTheory.UCanon.Principal.of_isEmpty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:55:29.298947+00:00
-- url     : https://prove2.me/theorems/fab791ba-09d0-5c15-93ff-83252b2e47e7
-- title:
--   Principal: of is Empty
-- statement:
--   The Principal construction uses the of is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperRelAmpleKTrivOfTrivialisationsGenerate.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperRelAmpleKTrivOfTrivialisationsGenerate.lean#L13-L22

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_a1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianProperUniformisedWhereTrivialisationsGene
import Definitions.hex_98.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTripleAbelianLocusProperRelAmple
import Definitions.hex_c1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRelAmpleKTrivOfTrivialisationsGenerate
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_IsNormalScheme_of_isEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.Principal

theorem GlobalTheory.UCanon.Principal.of_isEmpty {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Type} [CommRing S]
    [IsEmpty (Sp S)] (t : SAB H (Sp S)) :
    IsProper t.G.hom ∧ Out.RelAmple t.G t.PP.L ∧ Out.KTriv t.G t.PP.L := by sorry
