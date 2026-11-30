-- Prove2me | Theorems.hex_e3.hex_48.Thm_GlobalTheory_LFun_LvTw_inert
-- name    : GlobalTheory.LFun.LvTw_inert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:49:30.881781+00:00
-- url     : https://prove2.me/theorems/e348e494-4475-5151-b947-414568764507
-- title:
--   LFun: Lv Tw inert
-- statement:
--   The LFun construction uses the Lv Tw inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L380-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L380-L389

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LFun.LvTw_inert (c : Fam E) (m : HeightOneSpectrum (𝓞 E) → ℂˣ) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 E)} (hv : ∀ u, u.under (𝓞 F) = v ↔ u = w)
    (hq : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ 2) (s : ℂ) :
    LvTw c m v s = eulerFac (c w) ((m w : ℂ)⁻¹ * npow v (-(2 * s))) := by sorry
