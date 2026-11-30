-- Prove2me | Theorems.hex_e0.hex_ce.Thm_PositivityTheory_Rg_Cz_atEmb_real_mul
-- name    : PositivityTheory.Rg.Cz.atEmb_real_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:26.496264+00:00
-- url     : https://prove2.me/theorems/e0ceb10b-f227-5a77-8d70-06df167348a5
-- title:
--   Cz: at Emb real mul
-- statement:
--   The Cz construction uses the at Emb real mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousAtEmb.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/ArchimedeanWhittakerDerivatives/ContinuousAtEmb.lean#L18-L19

import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL
import Definitions.hex_bf.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordinateMatrixEquivariant
import Definitions.hex_c8.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousAtEmb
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
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.WigAlg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.Rg.Cz.atEmb_real_mul (τ : E →+* ℂ) (t : ℝ) (z : ℂ) : atEmb τ (t * z) = t • atEmb τ z := by sorry
