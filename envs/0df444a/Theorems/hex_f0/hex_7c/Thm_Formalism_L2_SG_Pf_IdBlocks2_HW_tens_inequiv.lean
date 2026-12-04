-- Prove2me | Theorems.hex_f0.hex_7c.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_tens_inequiv
-- name    : Formalism.L2.SG.Pf.IdBlocks2.HW.tens_inequiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:59:58.602542+00:00
-- url     : https://prove2.me/theorems/f07c54f3-a25c-5ec3-8f31-b9024090ce05
-- title:
--   HW: tens inequiv
-- statement:
--   The HW construction uses the tens inequiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L508-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/DistinctWordsDistinctParameters.lean#L508-L580

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.HW
open Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {V' : ι → Type*} [∀ i, NormedAddCommGroup (V' i)] [∀ i, InnerProductSpace ℂ (V' i)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

theorem Formalism.L2.SG.Pf.IdBlocks2.HW.tens_inequiv [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] [∀ i, FiniteDimensional ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V' i)]
    (tens : (∀ i, V i) → W) (hin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hspan : Submodule.span ℂ (Set.range tens) = ⊤)
    (tens' : (∀ i, V' i) → W') (hin' : ∀ x y, ⟪tens' x, tens' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hspan' : Submodule.span ℂ (Set.range tens') = ⊤)
    {G : Type*} (H : Set G) (π : G → (W →ₗ[ℂ] W)) (π' : G → (W' →ₗ[ℂ] W'))
    (hiso : ∀ s ∈ H, ∀ p q, ⟪π s p, π s q⟫_ℂ = ⟪p, q⟫_ℂ)
    (i₀ : ι) {u u' : Fin k → ℝ} (σ : Matrix (Fin k) (Fin k) ℂ → (V i₀ →L[ℂ] V i₀))
    (σ' : Matrix (Fin k) (Fin k) ℂ → (V' i₀ →L[ℂ] V' i₀)) (hσ : IsHCTypeU k u σ) (hσ' : IsHCTypeU k u' σ')
    (huu : u ≠ u') (A : Matrix (Fin k) (Fin k) ℂ) (hA : A ∈ Formalism.REAL.Kset (allPos k))
    (hlift : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∃ s ∈ H,
      (∀ x, π s (tens x) = tens (Function.update x i₀ (σ g (x i₀)))) ∧
      ∀ x, π' s (tens' x) = tens' (Function.update x i₀ (σ' (Aᴴ * g * A) (x i₀))))
    (T : W' →ₗ[ℂ] W) (hT : ∀ s ∈ H, ∀ w, T (π' s w) = π s (T w)) : T = 0 := by sorry
