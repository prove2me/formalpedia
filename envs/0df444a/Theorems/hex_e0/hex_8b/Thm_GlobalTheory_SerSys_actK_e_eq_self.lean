-- Prove2me | Theorems.hex_e0.hex_8b.Thm_GlobalTheory_SerSys_actK_e_eq_self
-- name    : GlobalTheory.SerSys.actK_e_eq_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:54:24.730168+00:00
-- url     : https://prove2.me/theorems/e08bdf79-4112-56e0-b0e7-6b7176493862
-- title:
--   Ser Sys: act K e eq self
-- statement:
--   The Ser Sys construction uses the act K e eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L71-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean#L71-L99

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NeZeroOfMemRoots
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
noncomputable section
open GlobalTheory.SerSys.LabLoc

theorem GlobalTheory.SerSys.actK_e_eq_self : ∀ (g : ℕ) [Fact g.Prime] (S : Sys g) (τ : Formalism.CyclotomicNorms.Fbar g →* ℂ) (ine : ∀ n, QRep g n → ℂ[X]), Set.InjOn τ {x | x ≠ 0} → SerParam S.e τ ine → ∀ (n : ℕ) (π : QRep g n), IrrSm π → ∀ f : (ZMod g)[X], f.Monic → f.coeff 0 ≠ 0 → ine n π = ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (τ x)).prod → ∀ v ∈ fixK1 π.ρ, actK π.ρ (S.e n f) v = v := by sorry
