-- Prove2me | Theorems.hex_dc.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_diamond_same_place_of_matchings
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.diamond_same_place_of_matchings
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:25:11.922054+00:00
-- url     : https://prove2.me/theorems/dc7c149c-aa87-5221-bb5d-40c207a071f7
-- title:
--   Unramified Diagonal: diamond same place of matchings
-- statement:
--   The Unramified Diagonal construction uses the diamond same place of matchings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/DiaSame.lean#L202-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/DiaSame.lean#L202-L203

import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.diamond_same_place_of_matchings (T : Forms0 D u) (hU : UpDiaSame0F T) (hD : DnDiaSame0F T) : DiamondOperatorCommutationAtPlace D u := by sorry
