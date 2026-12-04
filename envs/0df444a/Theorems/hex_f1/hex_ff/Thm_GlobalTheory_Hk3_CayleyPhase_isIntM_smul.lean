-- Prove2me | Theorems.hex_f1.hex_ff.Thm_GlobalTheory_Hk3_CayleyPhase_isIntM_smul
-- name    : GlobalTheory.Hk3.CayleyPhase.isIntM_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:29.349189+00:00
-- url     : https://prove2.me/theorems/f1ffa0ec-baa0-545f-aa0f-310ea0033154
-- title:
--   Cayley Phase: is Int M smul
-- statement:
--   The Cayley Phase construction uses the is Int M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CayleyTransformTrivialPhaseSkewHermitian.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CayleyTransformTrivialPhaseSkewHermitian.lean#L30-L31

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexIntegralTranslationInvariance
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.CayleyPhase
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.CayleyPhase.isIntM_smul {a b : Type} {c : L} (hc : c ∈ Formalism.UG.intL L) {A : Matrix a b L} (hA : IsIntM A) : IsIntM (c • A) := by sorry
