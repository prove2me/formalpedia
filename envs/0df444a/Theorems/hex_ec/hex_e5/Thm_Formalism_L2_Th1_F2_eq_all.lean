-- Prove2me | Theorems.hex_ec.hex_e5.Thm_Formalism_L2_Th1_F2_eq_all
-- name    : Formalism.L2.Th1.F2.eq_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:44:29.128152+00:00
-- url     : https://prove2.me/theorems/ece5e8d2-3e30-5cbc-a615-50f65d3aa8d9
-- title:
--   F2: eq all
-- statement:
--   The F2 construction uses the eq all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean#L112-L123

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.eq_all (L : PeriodPair) (ω₀ : ℂ) (G : ℂ → ℂ)
    (h1 : ∀ z, G (z + L.ω₁) = F.thetaZeroCharacter L ω₀ L.ω₁ * ee L z L.ω₁ * G z)
    (h2 : ∀ z, G (z + L.ω₂) = F.thetaZeroCharacter L ω₀ L.ω₂ * ee L z L.ω₂ * G z) :
    ∀ ω ∈ L.lattice, ∀ z, G (z + ω) = F.thetaZeroCharacter L ω₀ ω * ee L z ω * G z := by sorry
