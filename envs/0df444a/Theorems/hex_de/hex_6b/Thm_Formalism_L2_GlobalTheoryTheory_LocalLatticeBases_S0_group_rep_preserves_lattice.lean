-- Prove2me | Theorems.hex_de.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_rep_preserves_lattice
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.group_rep_preserves_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:55:40.324412+00:00
-- url     : https://prove2.me/theorems/de6b44aa-5ef2-5885-b536-0965f0db7ec3
-- title:
--   S0: group rep preserves lattice
-- statement:
--   The S0 construction uses the group rep preserves lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L703-L715
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L703-L715

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms
variable (Tf : Forms0 D u) (hE : DiamondElementsExist Tf)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.group_rep_preserves_lattice (g : ∀ v, t2sG D u v) : ∀ x ∈ ((D.fm u).lat 0).L, t2sRho Tf hE g x ∈ ((D.fm u).lat 0).L := by sorry
