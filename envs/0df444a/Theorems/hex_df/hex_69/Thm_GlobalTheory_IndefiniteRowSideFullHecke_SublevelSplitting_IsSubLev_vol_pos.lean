-- Prove2me | Theorems.hex_df.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SublevelSplitting_IsSubLev_vol_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.IsSubLev.vol_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:46:01.518523+00:00
-- url     : https://prove2.me/theorems/df69317e-48f0-5f6b-b912-45ed39e6a41f
-- title:
--   Is Sub Lev: vol pos
-- statement:
--   The Is Sub Lev construction uses the vol pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SublevelSplitting.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/SublevelSplitting.lean#L93-L97

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.IsSubLev.vol_pos {V : HSp D} {J J' : Subgroup (Bridge.Gf V)} {vol : ℝ} (h : IsSubLev V J J' vol) :
    0 < vol ∧ vol ≤ 1 := by sorry
