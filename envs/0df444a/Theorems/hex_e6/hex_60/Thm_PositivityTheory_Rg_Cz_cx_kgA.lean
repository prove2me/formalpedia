-- Prove2me | Theorems.hex_e6.hex_60.Thm_PositivityTheory_Rg_Cz_cx_kgA
-- name    : PositivityTheory.Rg.Cz.cx_kgA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:44.317078+00:00
-- url     : https://prove2.me/theorems/e660dc31-fd8f-59da-9123-a7a3b3a3733d
-- title:
--   Cz: cx kg A
-- statement:
--   The Cz construction uses the cx kg A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/KugaGluing/KgLieOpComm.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/KugaGluing/KgLieOpComm.lean#L85-L92

import Definitions.hex_1e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCoordAtEmbOfNe
import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (π : CuspSub E a) (Ξ : AlgRep E a) (σ : ℝ)

theorem PositivityTheory.Rg.Cz.cx_kgA (τ : E →+* ℂ) (i j : Fin a) :
    cx τ (kgA π Ξ σ) i j = (cx τ (lieOp π) i j).rTensor _ + (if i = j then -(σ / 2 : ℂ) else 0) • 1 := by sorry
