-- Prove2me | Theorems.hex_e5.hex_07.Thm_PositivityTheory_Rg_Cz_cu_add
-- name    : PositivityTheory.Rg.Cz.cu_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:14:04.067458+00:00
-- url     : https://prove2.me/theorems/e507c2b4-7ded-5de8-af0a-8823c2ffb29f
-- title:
--   Cz: cu add
-- statement:
--   The Cz construction uses the cu add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousInfGL.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousInfGL.lean#L19-L24

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.Rg.Cz.cu_add (M : Matrix (Fin a) (Fin a) (Cinf E)) (hM : M * M = 0) (s t : ℝ) :
    cu M hM (s + t) = cu M hM s * cu M hM t := by sorry
