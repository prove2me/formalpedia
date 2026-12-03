-- Prove2me | Theorems.hex_ed.hex_c3.Thm_P2M_GlobalTheory_cechHEquivCoh___bc66f8b27b79
-- name    : P2M_GlobalTheory_cechHEquivCoh___bc66f8b27b79
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:32:00.703572+00:00
-- url     : https://prove2.me/theorems/edc3d76f-2b82-523c-bec7-08f13523f39d
-- title:
--   P2 M Global Theory cech HEquiv Coh   bc66f8b27b79: P2 M Global Theory cech HEquiv Coh   bc66f8b27b79
-- statement:
--   The P2 M Global Theory cech HEquiv Coh   bc66f8b27b79 construction uses the P2 M Global Theory cech HEquiv Coh   bc66f8b27b79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L84-L89

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [LinearOrder ι] [Finite ι]
  (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))

theorem P2M_GlobalTheory_cechHEquivCoh___bc66f8b27b79 {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsQuasicoherent]
    [S.X₃.IsQuasicoherent] (h : (S.map (cechModulesFunctor R ⊤ U)).ShortExact) (n : ℕ)
    (x : cechH R S.X₃ ⊤ U n) :
    cechHEquivCoh R hc hU S.X₁ (n + 1) ((h.δ n (n + 1) rfl).hom x) =
      cohOn.δ R hS ⊤ n (cechHEquivCoh R hc hU S.X₃ n x) := by sorry

alias «GlobalTheory».«cechHEquivCoh_δ» := P2M_GlobalTheory_cechHEquivCoh___bc66f8b27b79
