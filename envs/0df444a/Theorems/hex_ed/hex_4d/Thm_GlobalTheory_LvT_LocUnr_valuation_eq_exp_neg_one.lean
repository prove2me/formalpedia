-- Prove2me | Theorems.hex_ed.hex_4d.Thm_GlobalTheory_LvT_LocUnr_valuation_eq_exp_neg_one
-- name    : GlobalTheory.LvT.LocUnr.valuation_eq_exp_neg_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:06:48.730649+00:00
-- url     : https://prove2.me/theorems/ed4d8810-8cb9-566a-b92a-af3254a66efe
-- title:
--   Loc Unr: valuation eq exp neg one
-- statement:
--   The Loc Unr construction uses the valuation eq exp neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValOUnramifiedDegreeOne.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValOUnramifiedDegreeOne.lean#L12-L23

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
open Formalism.L2.Col (conjPrime₂ PosStar hStd UF Sp)
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LocUnr
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LvT.LocUnr.valuation_eq_exp_neg_one (P : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) (h1 : r ∈ P.asIdeal)
    (h2 : r ∉ P.asIdeal ^ 2) : P.valuation K (algebraMap (𝓞 K) K r) = WithZero.exp (-1 : ℤ) := by sorry
