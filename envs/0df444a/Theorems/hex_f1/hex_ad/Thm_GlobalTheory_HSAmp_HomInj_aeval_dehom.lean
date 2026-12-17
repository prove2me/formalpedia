-- Prove2me | Theorems.hex_f1.hex_ad.Thm_GlobalTheory_HSAmp_HomInj_aeval_dehom
-- name    : GlobalTheory.HSAmp.HomInj.aeval_dehom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:02:53.244351+00:00
-- url     : https://prove2.me/theorems/f1ad205b-5212-5008-bd63-4f0a4aa3ac42
-- title:
--   Hom Inj: aeval dehom
-- statement:
--   The Hom Inj construction uses the aeval dehom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormCombinationEqZeroIndependent.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormCombinationEqZeroIndependent.lean#L27-L32

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_04.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormCombinationEqZeroIndependent
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.HomInj

theorem GlobalTheory.HSAmp.HomInj.aeval_dehom {A : Type} [CommRing A] [Algebra ℤ A] {D : ℕ} (w : Fin D → A) (P : MvPolynomial (Fin (D + 1)) ℤ) :
    aeval w (dehom D P) = aeval (Fin.cons 1 w : Fin (D + 1) → A) P := by sorry
