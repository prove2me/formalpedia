-- Prove2me | Theorems.hex_f0.hex_3a.Thm_Formalism_IndefR_Fock_IoExist_polySubst_diag_deltaAt
-- name    : Formalism.IndefR.Fock.IoExist.polySubst_diag_deltaAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:56:31.95215+00:00
-- url     : https://prove2.me/theorems/f03a3d60-8eb0-5c97-847d-954a9f2629c8
-- title:
--   Io Exist: poly Subst diag delta At
-- statement:
--   The Io Exist construction uses the poly Subst diag delta At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L587-L631
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L587-L631

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.IoExist.polySubst_diag_deltaAt (p : D.what₂.Tau → ℕ) (hpm : ∀ τ, p τ ≤ m) (t₁ : ∀ τ, Fin (p τ) → ℂ)
    (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (t : D.what₂.Tau → Fin n → ℂ) (ht : ∀ τ c, t τ c ≠ 0) (ap am : D.what₂.Tau → ℕ → ℕ)
    (hap : ∀ τ, Antitone (ap τ)) (ham : ∀ τ, Antitone (am τ)) (hap0 : ∀ τ i, p τ ≤ i → ap τ i = 0)
    (ham0 : ∀ τ b, m - p τ ≤ b → am τ b = 0)
    (hcard : ∀ τ, ((Finset.range (p τ)).filter (fun i => ap τ i ≠ 0)).card +
      ((Finset.range (m - p τ)).filter (fun b => am τ b ≠ 0)).card ≤ n) (τ : D.what₂.Tau) :
    polySubst p (fun τ => Matrix.diagonal (t₁ τ)) (fun τ => Matrix.diagonal (t₂ τ)) (fun τ => Matrix.diagonal (t τ))
        (deltaAt τ (p τ) (ap τ) (m - p τ) (am τ) : MvPolynomial (FVar D m n) ℂ) =
      MvPolynomial.C ((∏ α ∈ Finset.range (p τ), (rowP t τ α * colP p t₁ τ α) ^ ap τ α) *
        ∏ r ∈ Finset.range (m - p τ), (rowM t τ r * colM p t₂ τ r) ^ am τ r) *
        deltaAt τ (p τ) (ap τ) (m - p τ) (am τ) := by sorry
