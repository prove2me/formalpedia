-- Prove2me | Theorems.hex_fa.hex_ea.Thm_PositivityTheory_Rg_BcB_E2_kerH_eq_of_isROp
-- name    : PositivityTheory.Rg.BcB.E2.kerH_eq_of_isROp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:36:44.71556+00:00
-- url     : https://prove2.me/theorems/faeac36a-95bb-52d4-80e1-c6e3f6e68fab
-- title:
--   E2: ker H eq of is ROp
-- statement:
--   The E2 construction uses the ker H eq of is ROp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L52-L54

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {ι : Type} [Fintype ι]

theorem PositivityTheory.Rg.BcB.E2.kerH_eq_of_isROp (D : Dom E a b) {Φ Φ' : Matrix ι ι (H E a b → ℂ)} {T : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D}
    (h : IsTestM Φ) (h' : IsTestM Φ') (hT : IsROp D Φ T) (hT' : IsROp D Φ' T) (i j : ι) (x y : H E a b) :
    kerH (Φ i j) x y = kerH (Φ' i j) x y := by sorry
