-- Prove2me | Theorems.hex_e6.hex_5f.Thm_GlobalTheory_StepLaw_TypeDatum_topL_mul
-- name    : GlobalTheory.StepLaw.TypeDatum.topL_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:57:49.652149+00:00
-- url     : https://prove2.me/theorems/e65f8e9c-8b23-5baf-9581-def96dede2c1
-- title:
--   Type Datum: top L mul
-- statement:
--   The Type Datum construction uses the top L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L111-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L111-L122

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}

theorem GlobalTheory.StepLaw.TypeDatum.topL_mul (hab : a ≤ b) {g : GL (Fin b) κ} (h2 : g ∈ blockTri (blk2 a)) {y : Matrix (Fin b) (Fin a) κ}
    (hy : LowZero a y) (s : Matrix (Fin a) (Fin a) κ) :
    topL a (g.val * y * s) = (upperLeftBlock hab g).val * topL a y * s := by sorry
