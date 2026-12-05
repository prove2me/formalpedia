-- Prove2me | Theorems.hex_f5.hex_b8.Thm_GlobalTheory_UnrEuler_ConjVal_count_conjI
-- name    : GlobalTheory.UnrEuler.ConjVal.count_conjI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:14:52.140368+00:00
-- url     : https://prove2.me/theorems/f5b8140b-324a-5409-b1b5-dc02a6cbea9c
-- title:
--   Conj Val: count conj I
-- statement:
--   The Conj Val construction uses the count conj I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateCurvePointAdditionCompat.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateCurvePointAdditionCompat.lean#L48-L61

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverse
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrEuler.ConjVal.count_conjI {σ : E →ₐ[F] E} {c : E ≃+* E} (hc : ∀ x, σ x = c x) {v v' : HeightOneSpectrum (𝓞 E)}
    (h : ConjPl c v v') {𝔠 : FractionalIdeal (𝓞 E)⁰ E} (h0 : 𝔠 ≠ 0) :
    FractionalIdeal.count E v' (conjI σ 𝔠) = FractionalIdeal.count E v 𝔠 := by sorry
