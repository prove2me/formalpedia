-- Prove2me | Theorems.hex_ec.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_VarWirtinger_maDens_euclPot_comp_f2ecf689047b
-- name    : P2M_GroundTheory_Heights__Heights_VarWirtinger_maDens_euclPot_comp_f2ecf689047b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:16.075141+00:00
-- url     : https://prove2.me/theorems/ec7f3f41-6bbd-5cb6-9c1b-6107e8ce178a
-- title:
--   P2 M Ground Theory Heights  Heights Var Wirtinger ma Dens eucl Pot comp f2ecf689047b: P2 M Ground Theory Heights  Heights Var Wirtinger ma Dens eucl Pot comp f2ecf689047b
-- statement:
--   The P2 M Ground Theory Heights  Heights Var Wirtinger ma Dens eucl Pot comp f2ecf689047b construction uses the P2 M Ground Theory Heights  Heights Var Wirtinger ma Dens eucl Pot comp f2ecf689047b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarWirtinger.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarWirtinger.lean#L20-L41

import Mathlib
import Definitions.hex_f0.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarWirtinger
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_09.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetComass
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_24.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetImageAreaSet
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_70.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarWirtinger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ENNReal ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.VarWirtinger

theorem P2M_GroundTheory_Heights__Heights_VarWirtinger_maDens_euclPot_comp_f2ecf689047b {n D : ℕ} (s : (Fin D → ℂ) → Fin n → ℂ) (y : Fin D → ℂ)
    (hs : AnalyticAt ℂ s y) :
    maDens (fun _ : Fin D => (euclPot : (Fin n → ℂ) → ℝ) ∘ s) y =
      (D.factorial : ℝ) * (2 / Real.pi) ^ D * sheetJac s y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VarWirtinger».«maDens_euclPot_comp» := P2M_GroundTheory_Heights__Heights_VarWirtinger_maDens_euclPot_comp_f2ecf689047b
