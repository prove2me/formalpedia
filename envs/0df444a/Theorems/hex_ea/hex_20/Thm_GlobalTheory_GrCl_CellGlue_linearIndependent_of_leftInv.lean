-- Prove2me | Theorems.hex_ea.hex_20.Thm_GlobalTheory_GrCl_CellGlue_linearIndependent_of_leftInv
-- name    : GlobalTheory.GrCl.CellGlue.linearIndependent_of_leftInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:18:27.465227+00:00
-- url     : https://prove2.me/theorems/ea2006f4-3884-53d3-a87b-648a8e85d76f
-- title:
--   Cell Glue: linear Independent of left Inv
-- statement:
--   The Cell Glue construction uses the linear Independent of left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatesBaseChange.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellCoordinatesBaseChange.lean#L19-L33

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreservedStatement
import Definitions.hex_f5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExistStatement
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependentStatement
import Definitions.hex_26.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatesBaseChange
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.CellGlue

theorem GlobalTheory.GrCl.CellGlue.linearIndependent_of_leftInv {K : Type} [Field K] {m M : ℕ} {D c : Fin m → Fin M → K} (h : LeftInv D c) :
    LinearIndependent K c := by sorry
