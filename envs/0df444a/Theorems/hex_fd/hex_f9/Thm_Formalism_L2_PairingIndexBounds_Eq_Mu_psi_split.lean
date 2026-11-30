-- Prove2me | Theorems.hex_fd.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_psi_split
-- name    : Formalism.L2.PairingIndexBounds.Eq.Mu.psi_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:28:46.255375+00:00
-- url     : https://prove2.me/theorems/fdf9ed5f-b1e0-5fc5-acbb-47ae1d728b99
-- title:
--   Mu: psi split
-- statement:
--   The Mu construction uses the psi split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L156-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/TripleSumIndep.lean#L156-L176

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}

theorem Formalism.L2.PairingIndexBounds.Eq.Mu.psi_split (hT : TripleData H α Λ₁ Λ₂ Λ₃) (p : V →+ V) (hporth : ∀ x y, H (p x) (y - p y) = 0)
    {a₂ a₃ b₂ b₃ : V} (ha₂ : a₂ ∈ partP p Λ₂) (ha₃ : a₃ ∈ partP p Λ₃) (hb₂ : b₂ ∈ partQ p Λ₂)
    (hb₃ : b₃ ∈ partQ p Λ₃) (h1 : a₃ + a₂ ∈ Λ₁) (h1' : b₃ + b₂ ∈ Λ₁) :
    psiT H α (a₃ + b₃) (a₂ + b₂) = psiT H α a₃ a₂ * psiT H α b₃ b₂ := by sorry
