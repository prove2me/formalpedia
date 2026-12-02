-- Prove2me | Theorems.hex_f6.hex_cb.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_kk_mk
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.kk_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:35.70813+00:00
-- url     : https://prove2.me/theorems/f6cbfc32-eb60-4f9b-8467-04c07854345d
-- title:
--   Kernel Terms Invariant Lemmas: kk mk
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the kk mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L240-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L240-L246

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.kk_mk (hB : B1b) (k : I → ℕ) (a : ι → Gf) (hH : D.Hyp k a) (g : GL (Fin 2) F) (x : Gf) (z : D.Xs) :
    D.kk k a (g : PG F) (((x : Gf ⧸ D.H) : D.Om), z) = D.kt k a g z x := by sorry
