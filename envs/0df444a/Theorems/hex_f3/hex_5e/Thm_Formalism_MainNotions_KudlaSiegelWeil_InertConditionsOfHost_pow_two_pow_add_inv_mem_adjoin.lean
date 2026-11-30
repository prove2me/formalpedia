-- Prove2me | Theorems.hex_f3.hex_5e.Thm_Formalism_MainNotions_KudlaSiegelWeil_InertConditionsOfHost_pow_two_pow_add_inv_mem_adjoin
-- name    : Formalism.MainNotions.KudlaSiegelWeil.InertConditionsOfHost.pow_two_pow_add_inv_mem_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:01:23.863046+00:00
-- url     : https://prove2.me/theorems/f35e3e0c-e453-50c7-b2d2-9010d4611c1b
-- title:
--   Inert Conditions Of Host: pow two pow add inv mem adjoin
-- statement:
--   The Inert Conditions Of Host construction uses the pow two pow add inv mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/KudlaSiegelWeil.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/KudlaSiegelWeil.lean#L66-L71

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_8a.hex_23.Def_Lemmata_GeneralBFactRightVariant_Imports
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KudlaSiegelWeil
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions (D7 ThetaX)
open Formalism.BasicNotions.TH (tauE)
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.KudlaSiegelWeil.InertConditionsOfHost
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
variable {L : Type} [Field L]

theorem Formalism.MainNotions.KudlaSiegelWeil.InertConditionsOfHost.pow_two_pow_add_inv_mem_adjoin [Algebra ℚ L] (ζ : L) (hζ : ζ ≠ 0) (m : ℕ) : thP ζ m ∈ F1 ζ := by sorry
