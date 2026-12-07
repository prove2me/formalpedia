-- Prove2me | Theorems.hex_f0.hex_26.Thm_GlobalTheory_LevModel_mem_dom_of_moved
-- name    : GlobalTheory.LevModel.mem_dom_of_moved
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:59:27.709086+00:00
-- url     : https://prove2.me/theorems/f0267df5-36ab-53cb-93b4-fee8f0a28257
-- title:
--   Lev Model: mem dom of moved
-- statement:
--   The Lev Model construction uses the mem dom of moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFramedLiftsEquivMovedGroupCosets.lean#L71-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFramedLiftsEquivMovedGroupCosets.lean#L71-L83

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjIsometryMovesCoverPoint
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFramedLiftsEquivMovedGroupCosets
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevModel
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LevModel.mem_dom_of_moved {X₂ X : Data E r} (δ : GL (Fin r) E) (hp : X₂.p0 = X.p0) (hΨ : X₂.Ψ = X.Ψ) (hG : X₂.Gm = X.Gm)
    (hiso : ∀ v w, herm X₂.Gm ((δ : Matrix (Fin r) (Fin r) E).mulVec v) ((δ : Matrix (Fin r) (Fin r) E).mulVec w) =
      herm X₂.Gm v w)
    {x : Frame X₂.Ψ r} {x' : Frame X.Ψ r} (hm : Moved X₂ X δ x x') (hx' : x' ∈ X.dom) : x ∈ X₂.dom := by sorry
