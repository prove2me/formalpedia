-- Prove2me | Theorems.hex_e9.hex_4a.Thm_GlobalTheory_FinitePowerAnnihilation_exists_finset_pow_smul_mem
-- name    : GlobalTheory.FinitePowerAnnihilation.exists_finset_pow_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:40.790198+00:00
-- url     : https://prove2.me/theorems/e94a3d90-8964-5d10-bdeb-ee7c537a0c56
-- title:
--   Finite Power Annihilation: exists finset pow smul mem
-- statement:
--   The Finite Power Annihilation construction uses the exists finset pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetPowSmulMem.lean#L10-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetPowSmulMem.lean#L10-L67

import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSubRange
import Definitions.hex_28.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetPowSmulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.FinitePowerAnnihilation

theorem GlobalTheory.FinitePowerAnnihilation.exists_finset_pow_smul_mem {R A Rf Af : Type} [CommRing R] [CommRing A] [CommRing Rf] [CommRing Af]
    [IsNoetherianRing R] [Algebra R A] [Algebra R Rf] (f : R) [IsLocalization.Away f Rf]
    (ψ : Rf →+* Af) (ρ : A →+* Af) (hc : ∀ a, ρ (algebraMap R A a) = ψ (algebraMap R Rf a))
    (hk : ∀ x, ρ x = 0 → ∃ n : ℕ, f ^ n • x = 0) (T : Set Af) (hT : T.Finite)
    (hI : ∀ y ∈ T, ψ.IsIntegralElem y) (M : Set A)
    (hM : ∀ x ∈ M, ρ x ∈ Subring.closure (Set.range ψ ∪ T)) :
    ∃ s : Finset A, (s : Set A) ⊆ M ∧ ∀ x ∈ M, ∃ n : ℕ, f ^ n • x ∈ Submodule.span R (s : Set A) := by sorry
