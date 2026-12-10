-- Prove2me | Theorems.hex_f5.hex_2c.Thm_GlobalTheory_T_frobenius_pullback_basis
-- name    : GlobalTheory.T.frobenius_pullback_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:21:46.060734+00:00
-- url     : https://prove2.me/theorems/f52c8e06-9b0d-5b74-8ff6-f0ab64ec1f30
-- title:
--   T: frobenius pullback basis
-- statement:
--   The T construction uses the frobenius pullback basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPullbackBasisStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPullbackBasisStatement.lean#L9-L10

import Mathlib
import Definitions.hex_08.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasis
import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_pullback_basis : GlobalTheory.Published.BarsottiTateDieudonne.WittModule → ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (h : (p : R) = 0) (G : PDivGroup p R), (∀ (n : ℕ) (b : Module.Basis (Fin n) R G.RigExt), LinearIndependent R (fun j => (frobProj h G).rig (b j)) ∧ Submodule.span R (Set.range fun j => (frobProj h G).rig (b j)) = ⊤) ∧ LinearMap.range (frobTwist h G).rigOfOmega = Submodule.span R ((frobProj h G).rig '' (LinearMap.range G.rigOfOmega : Set G.RigExt)) := by sorry
