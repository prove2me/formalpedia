-- Prove2me | Theorems.hex_e5.hex_19.Thm_GlobalTheory_LatVac_latRat_selfDual
-- name    : GlobalTheory.LatVac.latRat_selfDual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:26:54.776398+00:00
-- url     : https://prove2.me/theorems/e519eb0e-4226-56da-bcc6-3321b91bb6cc
-- title:
--   Lat Vac: lat Rat self Dual
-- statement:
--   The Lat Vac construction uses the lat Rat self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RationalHermitianRankOneLatticeSelfDual.lean#L134-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/RationalHermitianRankOneLatticeSelfDual.lean#L134-L179

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatVac
open RatDual Formalism.L2.Pj

theorem GlobalTheory.LatVac.latRat_selfDual : ∀ (D : D7) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S ΛS → IsSelfDualC T ΛT → (∃ (n : ℕ) (s s' : Fin n → Fin S.rank → D.host.E), (∀ i, s i ∈ ΛS ∧ s' i ∈ ΛS) ∧ ∀ a j, ∑ i, s i a * ∑ k, star (s' i k) * S.gram k j = if a = j then 1 else 0) → ∀ ρ : Matrix (Fin T.rank) (Fin S.rank) D.host.E, ρ ∈ latRat S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) ↔ ∀ ℓ ∈ latRat S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)), ∃ n : ℤ, Algebra.trace ℚ D.host.E (D.host.xi0 * hRat S T ρ ℓ) = n := by sorry
