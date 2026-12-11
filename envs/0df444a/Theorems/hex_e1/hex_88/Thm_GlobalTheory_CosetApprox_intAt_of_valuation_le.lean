-- Prove2me | Theorems.hex_e1.hex_88.Thm_GlobalTheory_CosetApprox_intAt_of_valuation_le
-- name    : GlobalTheory.CosetApprox.intAt_of_valuation_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:27:07.923503+00:00
-- url     : https://prove2.me/theorems/e1881c42-8d9e-5af7-b4b7-23d5e684e0bd
-- title:
--   Coset Approx: int At of valuation le
-- statement:
--   The Coset Approx construction uses the int At of valuation le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorPrescribedCosetsBadPrimesFrames.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorPrescribedCosetsBadPrimesFrames.lean#L17-L20

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_7b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderValuation_WeakApprox
import Definitions.hex_92.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorPrescribedCosetsBadPrimesFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CosetApprox
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CosetApprox.intAt_of_valuation_le (P : HeightOneSpectrum (𝓞 E)) (x : E) (h : P.valuation E x ≤ 1) :
    Formalism.L2.Col.IntAt P x := by sorry
