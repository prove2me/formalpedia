-- Prove2me | Theorems.hex_e1.hex_01.Thm_GlobalTheory_KumDlog_der_dual_p_sq_int
-- name    : GlobalTheory.KumDlog.der_dual_p_sq_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:31.551802+00:00
-- url     : https://prove2.me/theorems/e101bb9f-12d5-4e51-a4bb-45dfa37ef883
-- title:
--   Kum Dlog: der dual p sq int
-- statement:
--   The Kum Dlog construction uses the der dual p sq int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationModIntegralAlmostDualPSqIsInt.lean#L9-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationModIntegralAlmostDualPSqIsInt.lean#L9-L57

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_17.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationModIntegralAlmostDualPSqIsInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
open GlobalTheory GlobalTheory.KumDlog

theorem GlobalTheory.KumDlog.der_dual_p_sq_int : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω],
    ∀ (B C : Subalgebra (O0 p) Ω) (ι : Type) [Fintype ι] (u v : ι → Ω) (tr : Ω → Ω),
    DualData B C u v tr →
  ∀ D : Ω → Ω, IsDer C D → ∀ x ∈ C, (∀ k l, IsInt p (D (tr (u l * (x * v k))))) →
    IsInt p ((p : Ω) ^ 2 * D x) := by sorry
