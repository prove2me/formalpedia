-- Prove2me | Theorems.hex_fd.hex_ac.Thm_GlobalTheory_WeilDeligne_TwistInj_N_eq_zero
-- name    : GlobalTheory.WeilDeligne.TwistInj.N_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:40.084988+00:00
-- url     : https://prove2.me/theorems/fdacce85-e182-47ef-ade5-400464a8df66
-- title:
--   Twist Inj: N eq zero
-- statement:
--   The Twist Inj construction uses the N eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterTensorOneDimInjective.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterTensorOneDimInjective.lean#L34-L44

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_aa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParameterTensorOneDimInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne TensorProduct
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TwistInj
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.WeilDeligne.TwistInj.N_eq_zero (c : WDRep h (Fin 1 → ℂ)) : c.N = 0 := by sorry
