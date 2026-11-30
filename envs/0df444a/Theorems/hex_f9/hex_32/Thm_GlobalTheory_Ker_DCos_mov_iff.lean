-- Prove2me | Theorems.hex_f9.hex_32.Thm_GlobalTheory_Ker_DCos_mov_iff
-- name    : GlobalTheory.Ker.DCos.mov_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:08.961909+00:00
-- url     : https://prove2.me/theorems/f9321651-bfe9-56a0-9c16-d57ccc73ca94
-- title:
--   DCos: mov iff
-- statement:
--   The DCos construction uses the mov iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L124-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L124-L158

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {R : Type} [CommRing R] {k : ℕ}

theorem GlobalTheory.Ker.DCos.mov_iff {H A B : AddSubgroup (Fin k → R)} {a a' b b' d : Matrix (Fin k) (Fin k) R}
    (ha : a * a' = 1) (hA : ∀ u, u ∈ A ↔ ∃ u₀ ∈ H, u = a *ᵥ u₀)
    (hB : ∀ u, u ∈ B ↔ ∃ u₀ ∈ H, u = b *ᵥ u₀) (hb : b * b' = 1) {d' : Matrix (Fin k) (Fin k) R}
    (hd : d' * d = 1) :
    (∀ u, u ∈ H ↔ ∃ u₀ ∈ H, u = (a' * d * b) *ᵥ u₀) ↔ ∀ u, u ∈ B ↔ d *ᵥ u ∈ A := by sorry
