-- Prove2me | Theorems.hex_e6.hex_59.Thm_GlobalTheory_Proof_twistPrimeDatum_integral_support_and_invariant_phiQ_bdd
-- name    : GlobalTheory.Proof.twistPrimeDatum_integral_support_and_invariant.phiQ_bdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:47:57.224058+00:00
-- url     : https://prove2.me/theorems/e6590163-f2f3-5147-96a7-d9d7afe62122
-- title:
--   twist Prime Datum integral support and invariant: phi Q bdd
-- statement:
--   The twist Prime Datum integral support and invariant construction uses the phi Q bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistPrimeDatumIntegralSupportAndInvariant.lean#L59-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistPrimeDatumIntegralSupportAndInvariant.lean#L59-L100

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

theorem GlobalTheory.Proof.twistPrimeDatum_integral_support_and_invariant.phiQ_bdd : ∀ (E : Type) [Field E] [NumberField E] (K : Type) [Field K] (P : HeightOneSpectrum (𝓞 E)) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r c' n' c n : ℕ), k₀ ≤ n' → k₀ ≤ n → r ≤ n' + c' → r ≤ n + c → (∀ x, LocE.PhiQ (qOf P) ξ k₀ r c' n' c n x ≠ 0 → IntHom P x) ∧ ∀ x y : (Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E), IntHom P y → LocE.PhiQ (qOf P) ξ k₀ r c' n' c n (x + (qOf P : E) • y) = LocE.PhiQ (qOf P) ξ k₀ r c' n' c n x := by sorry
