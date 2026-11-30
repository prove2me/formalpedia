-- Prove2me | Theorems.hex_e5.hex_c8.Thm_GlobalTheory_hermFam_gram_det_triangular
-- name    : GlobalTheory.hermFam_gram_det_triangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:22.213115+00:00
-- url     : https://prove2.me/theorems/e5c890cf-06dc-4679-91bc-dd11a488a47c
-- title:
--   Global Theory: herm Fam gram det triangular
-- statement:
--   The Global Theory construction uses the herm Fam gram det triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L69-L83

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.hermFam_gram_det_triangular (h : HermFam K V) (σ : K →+* ℂ) {i : ℕ} (e : Fin (i + 1) → V)
    (d : Fin i → K) (c : Fin (i + 1) → K) :
    (h.gram σ (Fin.snoc (fun j => d j • e j.castSucc) (∑ k, c k • e k))).det.re =
      (∏ j, ‖σ (d j)‖ ^ 2) * ‖σ (c (Fin.last i))‖ ^ 2 * (h.gram σ e).det.re := by sorry
