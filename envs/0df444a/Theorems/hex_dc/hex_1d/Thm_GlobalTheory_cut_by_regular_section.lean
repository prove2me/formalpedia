-- Prove2me | Theorems.hex_dc.hex_1d.Thm_GlobalTheory_cut_by_regular_section
-- name    : GlobalTheory.cut_by_regular_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:38:43.308256+00:00
-- url     : https://prove2.me/theorems/dc1ddf28-fdb3-5f52-baae-3e317c495521
-- title:
--   Global Theory: cut by regular section
-- statement:
--   The Global Theory construction uses the cut by regular section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L580-L620
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L580-L620

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory

theorem GlobalTheory.cut_by_regular_section {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (F : X.Modules)
    [IsFiniteQC F] {L : LB X} (hL : L.IsLB) :
    (∀ s : L.Sec,
      (∀ (i : L.ι) (V : X.Opens) (h : V ≤ L.U i) (t : Γ(twistZ F L (-1), V)),
        (cutHom F hL s).app V t = resG X h (s.f i) • zchartEquiv hL (-1) i h t) ∧
      (Mono (cutHom F hL s) ↔ ∀ x ∈ assPoints F, x ∈ nonzeroLocus s) ∧
      IsFiniteQC (cokernel (cutHom F hL s)) ∧
      support (cokernel (cutHom F hL s)) = support F \ nonzeroLocus s ∧
      ((secIdeal hL s).support : Set X) = (nonzeroLocus s : Set X)ᶜ ∧
      (∀ (W : X.affineOpens) (i : L.ι) (h : W.1 ≤ L.U i),
        (secIdeal hL s).ideal W = Ideal.span {resG X h (s.f i)}) ∧
      (∀ W : X.affineOpens, Function.Surjective ((cokernel.π (cutHom F hL s)).app W.1) ∧
        LinearMap.ker (appLinear (cokernel.π (cutHom F hL s)) W.1) =
          (secIdeal hL s).ideal W • ⊤) ∧
      Nonempty (cokernel (cutHom F hL s) ≅
        (Scheme.Modules.pushforward (secIdeal hL s).subschemeι).obj
          ((Scheme.Modules.pullback (secIdeal hL s).subschemeι).obj F)) ∧
      (Mono (cutHom F hL s) →
        (∀ (k : Type v) [Field k] [Algebra k Γ(X, ⊤)], FiniteCohTwists k F →
          FiniteCohTwists k (cokernel (cutHom F hL s)) ∧
          ∀ (d : ℕ) (P : Fin d → LB X), (∀ i, (P i).IsLB) →
            interNum k F (Fin.cons L P : Fin (d + 1) → LB X) =
              interNum k (cokernel (cutHom F hL s)) P) ∧
        suppDim (cokernel (cutHom F hL s)) + 1 ≤ suppDim F ∧
        (∀ d : ℕ, suppDim F ≤ (d + 1 : ℕ) → suppDim (cokernel (cutHom F hL s)) ≤ d) ∧
        (suppDim F ≤ 0 → IsZero (cokernel (cutHom F hL s))))) ∧
    (∀ (k : Type v) [Field k] [Infinite k] [Algebra k Γ(X, ⊤)] [Module k L.Sec]
      [IsScalarTower k Γ(X, ⊤) L.Sec] (W : Submodule k L.Sec),
        (∀ x : X, ∃ s ∈ W, x ∈ nonzeroLocus s) → ∃ s ∈ W, Mono (cutHom F hL s)) ∧
    (IsAmpleLB L →
      (∃ n, 1 ≤ n ∧ ∃ s : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow hL n) s)) ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : (lbPow L n).Sec, Mono (cutHom F (isLB_lbPow hL n) s)) := by sorry
