-- Prove2me | Theorems.hex_f1.hex_94.Thm_GlobalTheory_CompHS_exists_common_extension
-- name    : GlobalTheory.CompHS.exists_common_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:47:47.881045+00:00
-- url     : https://prove2.me/theorems/f19469fd-78f7-5bca-b0d6-be2ccea60fe7
-- title:
--   Comp HS: exists common extension
-- statement:
--   The Comp HS construction uses the exists common extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonExtension.lean#L32-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonExtension.lean#L32-L70

import Mathlib
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_VVAlgebraMapNonneg
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan

theorem GlobalTheory.CompHS.exists_common_extension {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {T T' : CDVR}
    (hT' : T'.FinRes) {j : K →+* T.Fr} {j' : K →+* T'.Fr} {e e' : ℕ} (ho : OverLa la T.V j e)
    (ho' : OverLa la T'.V j' e') :
    ∃ (W : CDVR) (i : T.Fr →+* W.Fr) (i' : T'.Fr →+* W.Fr) (r r' : ℕ), 0 < r ∧ 0 < r' ∧ r * e = r' * e' ∧
      (∀ x, vV W.V (i x) = (r : ℤ) * vV T.V x) ∧ (∀ x, vV W.V (i' x) = (r' : ℤ) * vV T'.V x) ∧
      ∀ a, i' (j' a) = i (j a) := by sorry
