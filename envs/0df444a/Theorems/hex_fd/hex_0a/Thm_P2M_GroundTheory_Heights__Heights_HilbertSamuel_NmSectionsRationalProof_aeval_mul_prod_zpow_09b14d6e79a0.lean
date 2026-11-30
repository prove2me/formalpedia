-- Prove2me | Theorems.hex_fd.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_aeval_mul_prod_zpow_09b14d6e79a0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_aeval_mul_prod_zpow_09b14d6e79a0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:16:44.593639+00:00
-- url     : https://prove2.me/theorems/fd0a4745-547e-5b99-a51b-55d4bbce8cfa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof aeval mul prod zpow 09b14d6e79a0: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof aeval mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof aeval mul prod zpow 09b14d6e79a0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof aeval mul prod zpow 09b14d6e79a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L13-L29

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_aeval_mul_prod_zpow_09b14d6e79a0 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {d : K → ℕ} {g : MRing ι}
    (hg : IsMultiHomog g d) :
    aeval y g * ∏ k, y ⟨k, c k⟩ ^ (-(d k : ℤ)) = aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRationalProof».«aeval_mul_prod_zpow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_aeval_mul_prod_zpow_09b14d6e79a0
