-- Prove2me | Theorems.hex_f5.hex_40.Thm_MassDataIdxRes_locDeg_one_below
-- name    : MassDataIdxRes.locDeg_one_below
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:56.187512+00:00
-- url     : https://prove2.me/theorems/f540719a-23df-5318-bb91-a8ec8a7dee28
-- title:
--   Mass Data Idx Res: loc Deg one below
-- statement:
--   The Mass Data Idx Res construction uses the loc Deg one below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LocDegOneBelow.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LocDegOneBelow.lean#L38-L59

import Mathlib
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
import Definitions.hex_a3.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocDegOneBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxRes
open NumberField IsDedekindDomain Ideal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem MassDataIdxRes.locDeg_one_below (l : ℕ) [hl : Fact l.Prime]
    (h : {w : HeightOneSpectrum (𝓞 E) | ((l : ℕ) : 𝓞 E) ∈ w.asIdeal}.ncard = Module.finrank ℚ E)
    (p : HeightOneSpectrum (𝓞 F)) (hp : ((l : ℕ) : 𝓞 F) ∈ p.asIdeal) :
    p.asIdeal.ramificationIdx ℤ = 1 ∧ p.asIdeal.inertiaDeg ℤ = 1 := by sorry
