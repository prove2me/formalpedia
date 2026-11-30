-- Prove2me | Theorems.hex_fe.hex_50.Thm_PI_CntNotIntW_val_ell_lt
-- name    : PI.CntNotIntW.val_ell_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:32.262923+00:00
-- url     : https://prove2.me/theorems/fe50fdbc-a7f9-5cd0-97f4-bf56613924d2
-- title:
--   Cnt Not Int W: val ell lt
-- statement:
--   The Cnt Not Int W construction uses the val ell lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/DApprox.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/DApprox.lean#L28-L41

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_17.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TraceOfKer
import Definitions.hex_7c.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DSurjDef
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S
open Classical ValuativeRel
open scoped TensorProduct

theorem PI.CntNotIntW.val_ell_lt {K : Type} [Field K] [NumberField K] {p : HeightOneSpectrum (𝓞 K)}
    {Fp : Type} [Field Fp] [ValuativeRel Fp] (ι : K →+* Fp)
    (hval : ∀ x y : K, (ι x ≤ᵥ ι y) ↔ p.valuation K x ≤ p.valuation K y) :
    valuation Fp ((Loc.resChar p : ℕ) : Fp) < 1 := by sorry
