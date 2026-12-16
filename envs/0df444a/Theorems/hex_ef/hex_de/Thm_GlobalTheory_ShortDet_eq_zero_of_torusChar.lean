-- Prove2me | Theorems.hex_ef.hex_de.Thm_GlobalTheory_ShortDet_eq_zero_of_torusChar
-- name    : GlobalTheory.ShortDet.eq_zero_of_torusChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:14:50.949419+00:00
-- url     : https://prove2.me/theorems/efde9349-9588-5463-ad97-9e26594a4069
-- title:
--   Short Det: eq zero of torus Char
-- statement:
--   The Short Det construction uses the eq zero of torus Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLeOfDetEqZero.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLeOfDetEqZero.lean#L72-L78

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponents
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OneMemSecAndSecInfEqBot
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_c5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeOfDetEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ShortDet

theorem GlobalTheory.ShortDet.eq_zero_of_torusChar {K V ι : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Fintype ι]
    (s : Finset (ι → ℤ)) (v : (ι → ℤ) → V) (h : ∀ t, ∑ e ∈ s, torusChar K e t • v e = 0) : ∀ e ∈ s, v e = 0 := by sorry
