-- Prove2me | Theorems.hex_e0.hex_1d.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_maxIdem
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.maxIdem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:51.097628+00:00
-- url     : https://prove2.me/theorems/e01dfc6d-e06f-5496-8b01-0c53e78d812a
-- title:
--   Annihilator Quotient Finite: max Idem
-- statement:
--   The Annihilator Quotient Finite construction uses the max Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/MaxIdem.lean#L9-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/MaxIdem.lean#L9-L73

import Mathlib
import Definitions.hex_09.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FinMax
import Definitions.hex_4a.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FinCompl
import Definitions.hex_ef.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_CofinalCompl
import Definitions.hex_88.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IdemLift
import Definitions.hex_e3.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_MaxIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.maxIdem :
    ∀ (Λ T : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [CommRing T] [Algebra Λ T] [Module.Finite Λ T] (m : Ideal T), m.IsMaximal → ∃ e : T, IsIdempotentElem e ∧ e ∉ m ∧ ∀ m' : Ideal T, m'.IsMaximal → m' ≠ m → e ∈ m' := by sorry
