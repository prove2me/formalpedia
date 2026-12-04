-- Prove2me | Theorems.hex_e0.hex_dc.Thm_PositivityTheory_RL_Up_mid
-- name    : PositivityTheory.RL.Up.mid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:50.263034+00:00
-- url     : https://prove2.me/theorems/e0dc153f-1dca-569f-b3b8-860d3e48acfa
-- title:
--   Up: mid
-- statement:
--   The Up construction uses the mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieF.lean#L94-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieF.lean#L94-L198

import Mathlib
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_e5.hex_61.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieC
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex Matrix Filter Topology
open scoped Real RealInnerProductSpace
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
open GlobalTheory.RealWeil
variable {l : Type} [Fintype l] [DecidableEq l]
variable {W β : Type} [Fintype W] [DecidableEq W] [Fintype β] [DecidableEq β]

theorem PositivityTheory.RL.Up.mid (M : Meta l) (K : W → Matrix β β ℂ) (hK : ∀ w, (K w)ᴴ = K w) (hu : ∀ w, IsUnit (K w).det)
    (ρ : (W → Matrix β β ℂ) →ₐ[ℝ] Matrix (l ⊕ l) (l ⊕ l) ℝ) (hρ : ∀ g : SG K, ρ g.1.1 ∈ Matrix.symplecticGroup l ℝ)
    (A : SG K →* (Sch l →L[ℂ] Sch l))
    (hA : ∀ (g : SG K) g', (M.pr g' : Matrix (l ⊕ l) (l ⊕ l) ℝ) = ρ g.1.1 → ∃ c : ℂ, A g = c • M.om g')
    (hw : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun g => T (A g f)) :
    ∃ c : W → ℂ, ∀ (Z : W → Matrix β β ℂ) (γ : ℝ → SG K), (∀ t w, (γ t).1.1 w = NormedSpace.exp (t • Z w)) →
      ∀ (T : Sch l →L[ℂ] ℂ) f, HasDerivAt (fun t => T (A (γ t) f))
        (T (quad (ρ Z) f + (∑ w, c w * (Z w).trace) • f)) 0 := by sorry
