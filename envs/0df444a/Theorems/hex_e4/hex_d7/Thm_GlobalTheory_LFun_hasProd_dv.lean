-- Prove2me | Theorems.hex_e4.hex_d7.Thm_GlobalTheory_LFun_hasProd_dv
-- name    : GlobalTheory.LFun.hasProd_dv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:49:36.083793+00:00
-- url     : https://prove2.me/theorems/e4d765d7-b111-5f85-853a-d3fdf91b7e62
-- title:
--   LFun: has Prod dv
-- statement:
--   The LFun construction uses the has Prod dv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L458-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L458-L463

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
open Formalism.MainNotions.SchurIrreducible

theorem GlobalTheory.LFun.hasProd_dv (S : Set (HeightOneSpectrum (𝓞 F))) (a b : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasProd (fun v : {v // v ∉ S} => dv E a b v.1 s) (∏ i ∈ Finset.range a, etaL E S (b + i) (2 * s + a - i)) := by sorry
