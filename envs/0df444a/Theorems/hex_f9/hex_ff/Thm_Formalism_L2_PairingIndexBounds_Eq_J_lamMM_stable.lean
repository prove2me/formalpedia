-- Prove2me | Theorems.hex_f9.hex_ff.Thm_Formalism_L2_PairingIndexBounds_Eq_J_lamMM_stable
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.lamMM_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:10.858175+00:00
-- url     : https://prove2.me/theorems/f9ffd2ed-8eb3-5e78-a1d5-d3ae23269802
-- title:
--   J: lam MM stable
-- statement:
--   The J construction uses the lam MM stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MulIntegerMemBaseLattice.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MulIntegerMemBaseLattice.lean#L24-L46

import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CharSingle
import Definitions.hex_b6.hex_95.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_LineOfSpans
import Definitions.hex_27.hex_aa.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MulIntegerMemBaseLattice
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.PairingIndexBounds.Eq.J.lamMM_stable (Λ : AddSubgroup ℂ) (r : 𝓞 D.host.E) {v : D.what₂.Tau → ℂ} (hv : v ∈ Ker.lamMM D Λ) :
    (fun τ => TaylorLogMetric.embT D τ (r : D.host.E) * v τ) ∈ Ker.lamMM D Λ := by sorry
