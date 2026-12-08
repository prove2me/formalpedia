-- Prove2me | Theorems.hex_ff.hex_63.Thm_Formalism_L2_Col_unfTh_evD
-- name    : Formalism.L2.Col.unfTh_evD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:51:57.70054+00:00
-- url     : https://prove2.me/theorems/ff632fbc-345a-587d-929d-27194d15b6af
-- title:
--   Col: unf Th ev D
-- statement:
--   The Col construction uses the unf Th ev D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThHypDeg.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThHypDeg.lean#L76-L94

import Mathlib
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_21.hex_a5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThHypDeg
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker MvPolynomial Matrix Module
variable {X : Fields} {a b : ℕ}

theorem Formalism.L2.Col.unfTh_evD (σ₀ : X.K →+* ℂ) (cD : X.Tau → ℂ) (Θ : VCx X.Tau a b → ℂ) (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b)
    (n : X.Tau → ℕ) (s' s : X.Tau → ℤ) (hn : ∀ τ, s' τ + (lam τ).detShift = (n τ : ℤ)) (hs : ∀ τ, (lam' τ).detShift = -s τ)
    (hV : JetInVV X.K lam lam' n) (J : (DVar X.Tau a b →₀ ℕ) → X.K) (c : ℂ) (hJ : ∀ m, (∀ τ, degAt m τ = opDeg lam n τ) → σ₀ (J m) = c * jetC cD Θ m) (P : VV X.K lam) :
    evV X.emb 1 lam' σ₀ (jetOp lam lam' J n P) =
      c • mulFun (fun y' => (dePow σ₀ b s y')⁻¹) (unfTh σ₀ cD Θ (mulFun (dePow σ₀ a s') (evV X.emb 1 lam σ₀ P))) := by sorry
