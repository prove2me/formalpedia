-- Prove2me | Theorems.hex_f8.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_exists_slice_a10ef658a848
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_exists_slice_a10ef658a848
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:41.701964+00:00
-- url     : https://prove2.me/theorems/f803a586-5472-5b56-87b0-1a37f998fe2b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert exists slice a10ef658a848: P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert exists slice a10ef658a848
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert exists slice a10ef658a848 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert exists slice a10ef658a848 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L17-L51

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleHilbertSt
import Definitions.hex_36.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleSnapperSt
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleHilbert

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_exists_slice_a10ef658a848 (Q : MvPolynomial (Fin 2) ℚ) (e : ℕ) (hQ : Q.totalDegree ≤ e) (c : ℚ) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ e ∧ p.coeff e = Q.coeff (Finsupp.single 0 e) ∧
      ∀ a : ℚ, p.eval a = MvPolynomial.eval ![a, c] Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleHilbert».«exists_slice» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_exists_slice_a10ef658a848
