-- Prove2me | Theorems.hex_e5.hex_ba.Thm_GlobalTheory_Proof_twistPrimeDatum_integral_support_and_invariant_intAt_entB
-- name    : GlobalTheory.Proof.twistPrimeDatum_integral_support_and_invariant.intAt_entB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:12.12345+00:00
-- url     : https://prove2.me/theorems/e5bac28f-2484-54fb-a48c-34f8dc63996b
-- title:
--   twist Prime Datum integral support and invariant: int At ent B
-- statement:
--   The twist Prime Datum integral support and invariant construction uses the int At ent B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistPrimeDatumIntegralSupportAndInvariant.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistPrimeDatumIntegralSupportAndInvariant.lean#L22-L34

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistPrimeDatumIntegralSupportAndInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.twistPrimeDatum_integral_support_and_invariant
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Proof.twistPrimeDatum_integral_support_and_invariant.intAt_entB {P : HeightOneSpectrum (𝓞 E)} (q : ℕ) {N' N : ℕ} (k₀ c' n' c n : ℕ)
    {y : (Fin N' → E) →ₗ[E] (Fin N → E)} (hy : IntHom P y) (p p' : ℕ) :
    IntAt P (LocE.entB q k₀ c' n' c n 0 0 y p p') := by sorry
