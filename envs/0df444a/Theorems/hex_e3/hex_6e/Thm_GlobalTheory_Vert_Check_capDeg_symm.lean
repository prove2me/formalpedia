-- Prove2me | Theorems.hex_e3.hex_6e.Thm_GlobalTheory_Vert_Check_capDeg_symm
-- name    : GlobalTheory.Vert.Check.capDeg_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:16.816022+00:00
-- url     : https://prove2.me/theorems/e36ef380-1c38-5d7a-accd-9de31232f98b
-- title:
--   Check: cap Deg symm
-- statement:
--   The Check construction uses the cap Deg symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CapDegUniformiserLine.lean#L80-L95

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_a6.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CapDegUniformiserLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Check
open Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]

theorem GlobalTheory.Vert.Check.capDeg_symm (D D' : (Z.toITh p).VDiv) (Q : (Z.toITh p).Ch) :
    (Z.toITh p).capDeg D ((Z.toITh p).cD D' * Q) = (Z.toITh p).capDeg D' ((Z.toITh p).cD D * Q) := by sorry
