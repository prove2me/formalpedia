-- Prove2me | Theorems.hex_f7.hex_ca.Thm_Formalism_L2_Ker_TE_eval_map_jetMap
-- name    : Formalism.L2.Ker.TE.eval_map_jetMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:41.105255+00:00
-- url     : https://prove2.me/theorems/f7ca7012-aaa3-56a7-b81b-7ae669b320ee
-- title:
--   TE: eval map jet Map
-- statement:
--   The TE construction uses the eval map jet Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L193-L198

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.eval_map_jetMap (σ : K →+* ℂ) (cD : ι → ℂ) (n : ι → ℕ) (J₀ : (DVar ι a b →₀ ℕ) → K) (κ₀ : ℂ) (G₀ : VCx ι a b → ℂ)
    (h₀ : ∀ m, σ (J₀ m) = κ₀ * jetC cD G₀ m) (Q : Pol K ι a) (y : ι × Fin b × Fin b → ℂ) :
    eval y (MvPolynomial.map σ (jetMap J₀ n Q)) =
      κ₀ * atZero G₀ (polDx cD y (MvPolynomial.map σ Q * ∏ τ, frDet ℂ a τ ^ n τ)) := by sorry
