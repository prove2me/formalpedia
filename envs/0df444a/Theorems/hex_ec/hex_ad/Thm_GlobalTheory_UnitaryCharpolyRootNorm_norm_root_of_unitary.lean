-- Prove2me | Theorems.hex_ec.hex_ad.Thm_GlobalTheory_UnitaryCharpolyRootNorm_norm_root_of_unitary
-- name    : GlobalTheory.UnitaryCharpolyRootNorm.norm_root_of_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:58.946372+00:00
-- url     : https://prove2.me/theorems/ecad8cc3-5be9-5abd-b942-f232122b3382
-- title:
--   Unitary Charpoly Root Norm: norm root of unitary
-- statement:
--   The Unitary Charpoly Root Norm construction uses the norm root of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootOfUnitary.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRootOfUnitary.lean#L7-L29

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitaryCharpolyRootNorm
open Matrix NumberField

theorem GlobalTheory.UnitaryCharpolyRootNorm.norm_root_of_unitary {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (hA : Aᴴ * A = 1) (z : ℂ)
    (hz : A.charpoly.IsRoot z) : ‖z‖ = 1 := by sorry
