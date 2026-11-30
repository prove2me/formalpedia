-- Prove2me | Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:07:42.009123+00:00
-- url     : https://prove2.me/theorems/ebf98fc3-2e47-4bd1-9508-edd4ecc1bd9a
-- title:
--   GN: key
-- statement:
--   The GN construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L55-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L55-L87

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.key {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (c c' : Fin (r + 1) → E)
    (h1 : Z *ᵥ c' = Pi.single (Fin.last r) (T * c (Fin.last r)))
    (h2 : Zᴴ *ᵥ c = Pi.single (Fin.last r) (T' * c' (Fin.last r)))
    (hG : det Z * star (det Z) - T * T' * (det (Z.submatrix Fin.castSucc Fin.castSucc) *
      star (det (Z.submatrix Fin.castSucc Fin.castSucc))) ≠ 0) : c = 0 ∧ c' = 0 := by sorry
