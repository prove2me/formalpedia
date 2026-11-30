-- Prove2me | Theorems.hex_fd.hex_83.Thm_Formalism_GM_gaussR_attained_least
-- name    : Formalism.GM.gaussR_attained_least
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:23:40.179147+00:00
-- url     : https://prove2.me/theorems/fd83aec9-a8f0-4a3d-8d37-97d2c805c5d1
-- title:
--   GM: gauss R attained least
-- statement:
--   The GM construction uses the gauss R attained least property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GaussRad.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GaussRad.lean#L27-L32

import Definitions.hex_ba.hex_99.Def_Formalism_MahlerMeasure_StatementD
import Definitions.hex_0b.hex_04.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GaussRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM
open Finset Polynomial
variable {K : Type} [NormedField K]

theorem Formalism.GM.gaussR_attained_least (ρ : NNReal) (P : K[X]) (hP : P ≠ 0) :
    ∃ i₀, ‖P.coeff i₀‖₊ * ρ ^ i₀ = gaussR ρ P ∧
      ∀ i < i₀, ‖P.coeff i‖₊ * ρ ^ i < gaussR ρ P := by sorry
