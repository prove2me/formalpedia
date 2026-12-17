-- Prove2me | Theorems.hex_ee.hex_9d.Thm_GlobalTheory_BdFib_GenRk_finrank_addMonoidHom_int
-- name    : GlobalTheory.BdFib.GenRk.finrank_addMonoidHom_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:40:19.014615+00:00
-- url     : https://prove2.me/theorems/ee9d5ee4-af4d-519c-9a0b-a91415865f01
-- title:
--   Gen Rk: finrank add Monoid Hom int
-- statement:
--   The Gen Rk construction uses the finrank add Monoid Hom int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionOpenLocus.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionOpenLocus.lean#L20-L23

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuasiCompactIffLocallyOfFinitePresentation
import Definitions.hex_87.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionSpreadsOutStatement
import Definitions.hex_86.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSpecializationLocallyLiftsStatement
import Definitions.hex_3d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointLiftsFiniteTypeStatement
import Definitions.hex_78.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionOpenLocus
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
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BdFib GlobalTheory.BdFib.GenRk

theorem GlobalTheory.BdFib.GenRk.finrank_addMonoidHom_int (Y : Type) [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] :
    Module.finrank ℤ (Y →+ ℤ) = Module.finrank ℤ Y := by sorry
