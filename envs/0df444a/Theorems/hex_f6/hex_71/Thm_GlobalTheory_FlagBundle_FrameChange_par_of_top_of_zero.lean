-- Prove2me | Theorems.hex_f6.hex_71.Thm_GlobalTheory_FlagBundle_FrameChange_par_of_top_of_zero
-- name    : GlobalTheory.FlagBundle.FrameChange.par_of_top_of_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:23:44.595469+00:00
-- url     : https://prove2.me/theorems/f6712405-83e3-57a4-b522-88efee37a5ab
-- title:
--   Frame Change: par of top of zero
-- statement:
--   The Frame Change construction uses the par of top of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterion.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterion.lean#L11-L13

import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.FrameChange
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.FrameChange.par_of_top_of_zero {O : Subring K} {g : GlobalTheory.FlagBundle.Mat m K}
    (h1 : GlobalTheory.FlagBundle.Par k ⊤ g) (h2 : GlobalTheory.FlagBundle.Par 0 O g) : GlobalTheory.FlagBundle.Par k O g := by sorry
