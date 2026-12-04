-- Prove2me | Theorems.hex_ed.hex_95.Thm_GlobalTheory_IncrZero_exists_tring_inj
-- name    : GlobalTheory.IncrZero.exists_tring_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:58:51.154533+00:00
-- url     : https://prove2.me/theorems/ed95af87-3f9a-5412-8c10-736180730287
-- title:
--   Incr Zero: exists tring inj
-- statement:
--   The Incr Zero construction uses the exists tring inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionEqZeroOfIncreasingFlag.lean#L20-L44

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
variable {K : Type} [Field K]

theorem GlobalTheory.IncrZero.exists_tring_inj {S : Type} [CommRing S] [IsReduced S] [Algebra K S] (p : TRing K) (ψ : p.R →ₐ[K] S)
    {J : Type} [Fintype J] (g : J → S) :
    ∃ (r : TRing K) (χ : r.R →ₐ[K] S), Function.Injective χ ∧ (∀ a, ψ a ∈ χ.range) ∧ ∀ j, g j ∈ χ.range := by sorry
