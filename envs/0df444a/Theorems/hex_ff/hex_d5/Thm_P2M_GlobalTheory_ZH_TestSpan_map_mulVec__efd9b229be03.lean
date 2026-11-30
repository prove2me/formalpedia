-- Prove2me | Theorems.hex_ff.hex_d5.Thm_P2M_GlobalTheory_ZH_TestSpan_map_mulVec__efd9b229be03
-- name    : P2M_GlobalTheory_ZH_TestSpan_map_mulVec__efd9b229be03
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:26:04.048279+00:00
-- url     : https://prove2.me/theorems/ffd54c5e-3b4f-4934-aa92-3cb83dc9636e
-- title:
--   P2 M Global Theory ZH Test Span map mul Vec  efd9b229be03: P2 M Global Theory ZH Test Span map mul Vec  efd9b229be03
-- statement:
--   The P2 M Global Theory ZH Test Span map mul Vec  efd9b229be03 construction uses the P2 M Global Theory ZH Test Span map mul Vec  efd9b229be03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L27-L30

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

theorem P2M_GlobalTheory_ZH_TestSpan_map_mulVec__efd9b229be03 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : Matrix J J R) (w : J → R) :
    (A.map f).mulVec (fun j => f (w j)) = fun j => f (A.mulVec w j) := by sorry

alias «GlobalTheory».«ZH».«TestSpan».«map_mulVec'» := P2M_GlobalTheory_ZH_TestSpan_map_mulVec__efd9b229be03
