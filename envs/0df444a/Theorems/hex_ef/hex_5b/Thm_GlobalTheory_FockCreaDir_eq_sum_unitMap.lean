-- Prove2me | Theorems.hex_ef.hex_5b.Thm_GlobalTheory_FockCreaDir_eq_sum_unitMap
-- name    : GlobalTheory.FockCreaDir.eq_sum_unitMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:10.932351+00:00
-- url     : https://prove2.me/theorems/ef5bc040-81e9-586c-8727-99715aa267ee
-- title:
--   Fock Crea Dir: eq sum unit Map
-- statement:
--   The Fock Crea Dir construction uses the eq sum unit Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationPreservesFockVectorsTwoFrames.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockCreationPreservesFockVectorsTwoFrames.lean#L16-L29

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCreaDir
variable {m n : ℕ}

theorem GlobalTheory.FockCreaDir.eq_sum_unitMap {Bm : Matrix (Fin m) (Fin m) ℂ} {Am : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit Bm.det)
    (hA : IsUnit Am.det) (z : Matrix (Fin m) (Fin n) ℂ) :
    z = ∑ i, ∑ j, (Bm⁻¹ * z * Am) i j • Formalism.IndefR.Datum.unitMap Am Bm i j := by sorry
