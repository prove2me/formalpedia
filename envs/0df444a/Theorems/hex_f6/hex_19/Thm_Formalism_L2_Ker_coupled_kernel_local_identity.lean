-- Prove2me | Theorems.hex_f6.hex_19.Thm_Formalism_L2_Ker_coupled_kernel_local_identity
-- name    : Formalism.L2.Ker.coupled_kernel_local_identity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:01:37.902484+00:00
-- url     : https://prove2.me/theorems/f6192218-3eb6-5d60-a628-2041d6003e7d
-- title:
--   Ker: coupled kernel local identity
-- statement:
--   The Ker construction uses the coupled kernel local identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L767-L811
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L767-L811

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
variable {u m2}

theorem Formalism.L2.Ker.coupled_kernel_local_identity (w : rowSG Pr sel mu) (κ : ↥(GLint X.E (R.N (m2 + 1)) w.1)) (κr : ↥(GLint X.E (R.N R.m - 1) w.1)) (s c₀ : X.K)
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (d : RowPt Pr R sel mu)
    (γ : UF X.E (R.N (m2 + 1))) (γ₁ : UF X.E (R.N R.m - 1)) (x : HomE X.E (R.N (m2 + 1)) (R.N R.m)) (hne : Y.Nonempty)
    (key : ∀ y : HomE X.E (R.N (m2 + 1)) (R.N R.m - 1),
      s * PhiTop Ch mu cst.sharp m2 w.1 (κr.1.symm.toLinearMap ∘ₗ y ∘ₗ κ.1.toLinearMap ∘ₗ
          LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) =
        c₀ * PhiTop Ch mu cst.sharp m2 w.1 (y ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))))
    (hft : ∀ (η : Sp X.E (R.N (m2 + 1)) →ₗ[X.E] X.E), ∀ a ∈ Y,
      ftY sel mu cst w (η ∘ₗ κ.1.toLinearMap) (κ.1.symm ((frsF sel mu p w).symm a)) = ftY sel mu cst w η ((frsF sel mu p w).symm (repY Y))) :
    s * (PhiTop Ch mu cst.sharp m2 w.1
        ((γ₁.1 * d.1.liftFr w * κr.1).symm.toLinearMap ∘ₗ prXp X.E R ∘ₗ
          ((extUH (N_m_succ R) γ₁).1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) ∘ₗ
            (γ.1 * frsF sel mu p w * κ.1).toLinearMap ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) *
      ftY sel mu cst w ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ
          ((extUH (N_m_succ R) γ₁).1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) ∘ₗ (γ.1 * frsF sel mu p w * κ.1).toLinearMap)
        ((γ.1 * frsF sel mu p w * κ.1).symm (repY ((fun v => γ.1 v) '' Y)))) =
    c₀ * (PhiTop Ch mu cst.sharp m2 w.1 ((d.1.liftFr w).symm.toLinearMap ∘ₗ prXp X.E R ∘ₗ x ∘ₗ (frsF sel mu p w).toLinearMap ∘ₗ
          LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1)))) *
      ftY sel mu cst w ((((Pr.piT u : 𝓞 X.E) : X.E)⁻¹ • atNL X.E (R.N R.m) (R.N R.m - 1)) ∘ₗ x ∘ₗ (frsF sel mu p w).toLinearMap)
        ((frsF sel mu p w).symm (repY Y))) := by sorry
