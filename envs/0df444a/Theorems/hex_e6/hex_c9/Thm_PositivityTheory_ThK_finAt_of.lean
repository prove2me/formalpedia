-- Prove2me | Theorems.hex_e6.hex_c9.Thm_PositivityTheory_ThK_finAt_of
-- name    : PositivityTheory.ThK.finAt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:45.363853+00:00
-- url     : https://prove2.me/theorems/e6c9b7a0-72f3-59d5-95f6-468fe9808aae
-- title:
--   Th K: fin At of
-- statement:
--   The Th K construction uses the fin At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsEigenLift.lean#L148-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsEigenLift.lean#L148-L223

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {v : Pl F}

theorem PositivityTheory.ThK.finAt_of {ω ρ ω' ρ'} (L : IsLocRep G.M B.ψ om v ω ρ) (L' : IsLocRep G.M' B.ψ om' v ω' ρ') (hv : v ∉ X.T)
    (hs : G.M.vac v ∈ SB _) (hs' : G.M'.vac v ∈ SB _)
    (hirr : ∀ N : Submodule ℂ (_ → ℂ), augAt om' v ≤ N → N ≤ SB _ → (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ N, ∀ φ₁ ∈ SB _,
      Acts (evFin F v) (om' (1, h)) φ φ₁ → φ₁ ∈ N) → N = augAt om' v ∨ N = SB _)
    (p : Fn F a (a + a') v →ₗ[ℂ] (Fn F a' (a + a') v ⧸ augAt om' v))
    (h1 : (SB _).map p = (SB _).map (augAt om' v).mkQ) (h2 : augAt om v ≤ LinearMap.ker p)
    (h3 : ∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, p φ = (augAt om' v).mkQ φ' →
      p (ω (1, h) φ) = (augAt om' v).mkQ (ω' (1, h) φ'))
    (h4 : p (G.M.vac v) = (augAt om' v).mkQ (G.M'.vac v)) (h5 : G.M'.vac v ∉ augAt om' v) :
    ∃ R, IsFinAt B G X om om' R v := by sorry
