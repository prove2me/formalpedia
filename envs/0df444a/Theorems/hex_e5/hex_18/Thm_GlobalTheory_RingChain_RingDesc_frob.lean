-- Prove2me | Theorems.hex_e5.hex_18.Thm_GlobalTheory_RingChain_RingDesc_frob
-- name    : GlobalTheory.RingChain.RingDesc.frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:05:50.742559+00:00
-- url     : https://prove2.me/theorems/e518f0d3-7502-52e4-a967-f33b799c807d
-- title:
--   Ring Desc: frob
-- statement:
--   The Ring Desc construction uses the frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFp.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFp.lean#L35-L51

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Definitions.hex_e1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComapFiniteProjectiveSpan
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationDescends
import Definitions.hex_f0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationBaseChange
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Definitions.hex_b6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFp
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingDesc

theorem GlobalTheory.RingChain.RingDesc.frob (p : ℕ) [Fact p.Prime] (k : ℕ) {B : Type} [CommRing B] {m₁ r₁ m₂ r₂ : ℕ} {R₁ : Matrix (Fin m₁) (Fin r₁) B}
    {R₂ : Matrix (Fin m₂) (Fin r₂) B} {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (e₁ : Cok R₁ ≃ₗ[B] M) (e₂ : Cok R₂ ≃ₗ[B] N) (ψ : M →+ N) (hψ : IsFrobLin B p (p ^ k) ψ) :
    ∃ T : Set B, T.Finite ∧ ∀ (A' : Type) [CommRing A'] (g : A' →+* B), Function.Injective g → T ⊆ Set.range g →
      ∀ (R₁' : Matrix (Fin m₁) (Fin r₁) A') (R₂' : Matrix (Fin m₂) (Fin r₂) A'), R₁'.map g = R₁ → R₂'.map g = R₂ →
      ∀ (M' N' : Type) [AddCommGroup M'] [Module A' M'] [AddCommGroup N'] [Module A' N'] (e₁' : Cok R₁' ≃ₗ[A'] M')
        (e₂' : Cok R₂' ≃ₗ[A'] N'), ∃ ψ' : M' →+ N', IsFrobLin A' p (p ^ k) ψ' ∧ ∀ x y,
          ψ' (e₁' (Submodule.Quotient.mk x)) = e₂' (Submodule.Quotient.mk y) →
          ψ (e₁ (Submodule.Quotient.mk (piMap g _ x))) = e₂ (Submodule.Quotient.mk (piMap g _ y)) := by sorry
