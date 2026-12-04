-- Prove2me | Theorems.hex_fc.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weight_shift_level_zero_eq
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weight_shift_level_zero_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:17:54.830176+00:00
-- url     : https://prove2.me/theorems/fcfb5373-aba5-5191-ba4d-5f0dd27d181b
-- title:
--   Local Lattice Bases: weight shift level zero eq
-- statement:
--   The Local Lattice Bases construction uses the weight shift level zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L258-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PowSmulLatticeLeWeightLatticeTop.lean#L258-L259

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weight_shift_level_zero_eq (τ : D.what₂.Tau) : shiftOf (lamT u 0) τ = ((D.fm u).lam 0 τ).detShift := by sorry
