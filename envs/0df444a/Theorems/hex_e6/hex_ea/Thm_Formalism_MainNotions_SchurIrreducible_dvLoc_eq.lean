-- Prove2me | Theorems.hex_e6.hex_ea.Thm_Formalism_MainNotions_SchurIrreducible_dvLoc_eq
-- name    : Formalism.MainNotions.SchurIrreducible.dvLoc_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:12:47.629133+00:00
-- url     : https://prove2.me/theorems/e6eac1d4-453b-471a-bcd1-224335ba4c13
-- title:
--   Schur Irreducible: dv Loc eq
-- statement:
--   The Schur Irreducible construction uses the dv Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SchurIrreducible.lean#L403-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SchurIrreducible.lean#L403-L410

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurIrreducible
open Matrix MeasureTheory
open Formalism.BasicNotions.TH
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.MainNotions.SchurIrreducible.dvLoc_eq (n t : ℕ) (w : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    dvLoc (E := E) n (n + t) w s = ∏ i ∈ Finset.Icc 1 n,
      (1 - (etaV (E := E) w) ^ (t + i) * (qNorm w : ℂ) ^ (-(2 * s + i)))⁻¹ := by sorry
