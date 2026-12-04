-- Prove2me | Theorems.hex_e0.hex_36.Thm_GlobalTheory_SchurNear_continuous_conj
-- name    : GlobalTheory.SchurNear.continuous_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:39:35.640972+00:00
-- url     : https://prove2.me/theorems/e036087c-b27a-5b21-8497-77e112a0741d
-- title:
--   Schur Near: continuous conj
-- statement:
--   The Schur Near construction uses the continuous conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall.lean#L140-L145

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_0f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt Filter
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SchurNear
variable {E : Type} [Field E] [NumberField E] {α : Type}
variable {R T : Type} [CommRing R] [CommRing T] {m r : ℕ}
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.SchurNear.continuous_conj {Z : Type} [TopologicalSpace Z] {f : Z → Matrix (Fin (r + 1)) (Fin (m + 1)) R}
    {g : Z → Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => conjLowUni (f z) (g z)) := by sorry
